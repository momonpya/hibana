//! Construction-only knowledge of resource-dependent reentry. Temporary and
//! permanent resource departures both require permission for another visit.
//! Independent par components stay independent.
//! The workspace below is compiler scratch, never resident protocol state.

use super::super::{
    Arm, At, Atom, Context, EndpointKey, EndpointKind, Evaluation, Message, Payload, Query, Scope,
    Scratch, Selection, Source,
};
use super::{ActorChoice, ActorImage, ActorPair, ActorRef};
use crate::g::{ProgramShape, source::SourceActors};

const ACTOR_COUNT: usize = u8::MAX as usize + 1;
const ACTOR_WORDS: usize = ACTOR_COUNT / u64::BITS as usize;
const ACTOR_ROOTS: [u8; ACTOR_COUNT] = {
    let mut roots = [0; ACTOR_COUNT];
    let mut actor = 0;
    while actor < ACTOR_COUNT {
        roots[actor] = actor as u8;
        actor += 1;
    }
    roots
};

#[path = "reentry/foreign_receiver.rs"]
mod foreign_receiver;

#[path = "reentry/nullable.rs"]
mod nullable;

#[cfg(kani)]
#[path = "reentry/kani.rs"]
mod kani;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/tests.rs"]
mod tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/entry_owners_tests.rs"]
mod entry_owners_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/origin_bounds_tests.rs"]
mod origin_bounds_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/permanent_guard_tests.rs"]
mod permanent_guard_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/key_partition_tests.rs"]
mod key_partition_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/before_ancestor_tests.rs"]
mod before_ancestor_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "reentry/receiver_start_tests.rs"]
mod receiver_start_tests;

#[cfg(hibana_profile)]
pub(super) const fn conflict<const S: usize, const E: usize, const D: usize>(
    source: &Source<'_>,
    image: &ActorImage<E, D>,
    facts: &Scratch<S, E>,
) -> Option<(usize, EndpointKey)> {
    with_source_capacity!(source.event_count(), |WORK| Checker::<WORK>::conflict(
        source, image, facts
    ))
}

// The same sixteen obligations partition original full-key symbol indices.
// Every roll keeps its source order and exact semantic callbacks. Diagnostics
// still traverse every symbol in the original order through conflict_in.
macro_rules! reentry_partitions {
    ($($part:ident => $index:literal),+ $(,)?) => {
        $(const $part: bool = Self::reentry_key_partition($index, Self::REENTRY_PARTITIONS);)+
        const REENTRY_PARTITIONS: usize = [$($index),+].len();

        pub(in crate::g::source) const REENTRY_KNOWLEDGE: bool =
            true $(&& Self::$part)+;
    };
}

impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    const REENTRY_CHECKER: Option<Checker<'static, CAPACITY>> = match &Self::OWNERSHIP {
        Ok(Some(ownership)) => Some(Checker::validated(
            &Steps::SOURCE_NODE,
            &ownership.actors,
            ownership.facts,
        )),
        Ok(None) => None,
        Err(error) => crate::g::diagnostic_message::panic_diagnostic(
            crate::g::ProjectionDiagnostic::from_ownership_error(*error),
        ),
    };

    const fn reentry_key_partition(index: usize, count: usize) -> bool {
        match &Self::REENTRY_CHECKER {
            Some(checker) => checker.conflict_by_key(index, count).is_none(),
            None => true,
        }
    }

    #[cfg(hibana_profile)]
    const fn reentry_interval(index: usize, count: usize) -> bool {
        match &Self::REENTRY_CHECKER {
            Some(checker) => {
                let width = checker.root.event_count().div_ceil(count);
                checker
                    .conflict_in((index * width, (index + 1) * width))
                    .is_none()
            }
            None => true,
        }
    }

    reentry_partitions!(
        REENTRY_0 => 0, REENTRY_1 => 1, REENTRY_2 => 2, REENTRY_3 => 3,
        REENTRY_4 => 4, REENTRY_5 => 5, REENTRY_6 => 6, REENTRY_7 => 7,
        REENTRY_8 => 8, REENTRY_9 => 9, REENTRY_10 => 10, REENTRY_11 => 11,
        REENTRY_12 => 12, REENTRY_13 => 13, REENTRY_14 => 14, REENTRY_15 => 15,
    );
}

struct Checker<'a, const E: usize> {
    root: &'a Source<'a>,
    events: &'a [ActorPair],
    decisions: &'a [ActorChoice],
    query: Query<'a>,
    messages: &'a [Option<Message>],
    // Nearest route and nearest forward-order exclusion, respectively.
    event_scopes: [(u16, u16); E],
    scopes: [(Scope, u16, u16); E],
    // True exactly for original rows outside every positive or nullable Roll.
    // NonrepeatingIndex proves this source-walk column equals the old query.
    nonrepeating: [bool; E],
    // Nearest nullable Roll interval; zero stop means no nullable ancestor.
    // NullableIntervalIndex proves exact root and bounded Body-local queries.
    nullable_context: [(u16, u16); E],
    // Source-order Endpoint transfers only. Branch presence and actor binding
    // are still checked at each candidate; this index never selects a path.
    next_transfer: [u16; E],
    first_transfer: u16,
    // Stable source-order candidates for an exact concrete receiver. Any
    // conditional actor image retains the original dense candidate walk.
    first_receiver: [u16; ACTOR_COUNT],
    next_receiver: [u16; E],
    transfer_events: [u16; E],
    transfer_offsets: [usize; ACTOR_COUNT + 1],
    // Source ordinals sorted within each role's range. Candidates still
    // compare full endpoint keys, including their components.
    use_events: [[u16; 3]; E],
    use_offsets: [usize; ACTOR_COUNT + 1],
    actor_bound: usize,
    // Ascending physical event operands when all references are concrete.
    // Any conditional reference retains the original dense comparison.
    actor_domain: [u8; ACTOR_COUNT],
    constant_actor_count: Option<u16>,
}

struct Body<'a> {
    source: &'a Source<'a>,
    start: usize,
    key: EndpointKey,
    entry_owners: &'a EntryOwners,
}

#[derive(Clone, Copy)]
struct EntryOwner {
    component: u16,
    actor: u8,
}

// Scratch for one roll under its selected ancestors. A slot is only a cache:
// full component/role equality is required, and a collision is a cache miss.
// This does not add ownership facts or retain any protocol state.
struct EntryOwners {
    roles: [Option<EntryOwner>; ACTOR_COUNT],
    // Full-key use membership is separate from owner facts. It is valid only
    // for this exact original interval and includes every raw source arm.
    use_interval: Option<(usize, usize)>,
    uses: [BodyRoleUse; ACTOR_COUNT],
}

#[derive(Clone, Copy)]
enum BodyRoleUse {
    Absent,
    Unique(u16),
    Multiple,
}

impl EntryOwners {
    const EMPTY: Self = Self {
        roles: [None; ACTOR_COUNT],
        use_interval: None,
        uses: [BodyRoleUse::Absent; ACTOR_COUNT],
    };

    const fn insert_use(&mut self, key: EndpointKey) {
        let slot = &mut self.uses[key.role as usize];
        *slot = match *slot {
            BodyRoleUse::Absent => BodyRoleUse::Unique(key.component),
            BodyRoleUse::Unique(component) if component == key.component => {
                BodyRoleUse::Unique(component)
            }
            _ => BodyRoleUse::Multiple,
        };
    }

    const fn body_use(&self, key: EndpointKey, interval: (usize, usize)) -> Option<bool> {
        match self.use_interval {
            Some((begin, end)) if begin == interval.0 && end == interval.1 => (),
            _ => return None,
        }
        match self.uses[key.role as usize] {
            BodyRoleUse::Absent => Some(false),
            BodyRoleUse::Unique(component) => Some(component == key.component),
            BodyRoleUse::Multiple => None,
        }
    }

    const fn insert(&mut self, key: EndpointKey, actor: u8) {
        self.roles[key.role as usize] = Some(EntryOwner {
            component: key.component,
            actor,
        });
    }

    const fn get(&self, key: EndpointKey) -> Option<u8> {
        match self.roles[key.role as usize] {
            Some(entry) if entry.component == key.component => Some(entry.actor),
            _ => None,
        }
    }
}

enum Transfer {
    Selected { sender: u8, receiver: u8 },
    ExcludedUntil(usize),
}

#[cfg(any(kani, all(test, hibana_repo_tests)))]
const fn wire_events<const E: usize>(source: &Source<'_>) -> [Option<Message>; E] {
    assert!(!source.has_delegation() && source.event_count() <= E);
    let mut messages = [None; E];
    let mut event = 0;
    while event < source.event_count() {
        messages[event] = Some(source.message_at(event));
        event += 1;
    }
    messages
}

impl<const E: usize> Checker<'_, E> {
    #[cfg(hibana_profile)]
    #[inline(never)]
    const fn conflict<const S: usize, const ROWS: usize, const D: usize>(
        source: &Source<'_>,
        image: &ActorImage<ROWS, D>,
        facts: &Scratch<S, ROWS>,
    ) -> Option<(usize, EndpointKey)> {
        Self::validated(source, image, facts).conflict_in((0, source.event_count()))
    }

    const fn validated<'a, const S: usize, const ROWS: usize, const D: usize>(
        source: &'a Source<'a>,
        image: &'a ActorImage<ROWS, D>,
        facts: &'a Scratch<S, ROWS>,
    ) -> Checker<'a, E> {
        if source.event_count() != image.event_len || facts.event_len != image.event_len {
            panic!("reentry source, ownership facts and actor image disagree");
        }
        let decisions = image.choices.split_at(image.choice_len).0;
        let events = image.event_actors();
        let query = Query::from_facts(source, facts, facts.event_len + 1)
            .with_projected_actors((events, decisions));
        let messages = facts.events.split_at(facts.event_len).0;
        Self::new(source, (events, decisions), (query, messages))
    }

    #[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
    const fn conflict_in(&self, interval: (usize, usize)) -> Option<(usize, EndpointKey)> {
        self.nested(self.root, 0, &mut [None; E], interval, (0, 1))
    }

    const fn conflict_by_key(&self, index: usize, count: usize) -> Option<(usize, EndpointKey)> {
        assert!(count != 0 && index < count);
        self.nested(
            self.root,
            0,
            &mut [None; E],
            (0, self.root.event_count()),
            (index, count),
        )
    }

    const fn new<'a>(
        source: &'a Source<'a>,
        (events, decisions): (&'a [ActorPair], &'a [ActorChoice]),
        (query, messages): (Query<'a>, &'a [Option<Message>]),
    ) -> Checker<'a, E> {
        assert!(events.len() <= E);
        let mut checker = Checker {
            root: source,
            events,
            decisions,
            query,
            messages,
            event_scopes: [(0, 0); E],
            scopes: [(
                Scope {
                    start: 0,
                    split: 0,
                    stop: 0,
                },
                0,
                0,
            ); E],
            nonrepeating: [false; E],
            nullable_context: [(0, 0); E],
            next_transfer: [u16::MAX; E],
            first_transfer: u16::MAX,
            first_receiver: [u16::MAX; ACTOR_COUNT],
            next_receiver: [u16::MAX; E],
            transfer_events: [0; E],
            transfer_offsets: [0; ACTOR_COUNT + 1],
            use_events: [[0; 3]; E],
            use_offsets: [0; ACTOR_COUNT + 1],
            actor_bound: 1,
            actor_domain: [0; ACTOR_COUNT],
            constant_actor_count: None,
        };
        let mut choice = 0;
        while choice < decisions.len() {
            let row = decisions[choice];
            checker.include_actor_bound(row.left);
            checker.include_actor_bound(row.right);
            choice += 1;
        }
        checker.index_scopes(source, 0, (0, 0), true, (0, 0));
        let mut used_actors = [false; ACTOR_COUNT];
        let mut all_concrete = true;
        let mut event = events.len();
        while event > 0 {
            event -= 1;
            let pair = events[event];
            checker.include_actor_bound(pair.sender);
            checker.include_actor_bound(pair.receiver);
            if pair.sender.0 < 256 && pair.receiver.0 < 256 {
                used_actors[pair.sender.0 as usize] = true;
                used_actors[pair.receiver.0 as usize] = true;
                let receiver = pair.receiver.0 as usize;
                checker.next_receiver[event] = checker.first_receiver[receiver];
                checker.first_receiver[receiver] = event as u16;
            } else {
                all_concrete = false;
            }
            checker.next_transfer[event] = checker.first_transfer;
            if let Payload::Endpoint(key) = checker.message_at(event).payload {
                checker.first_transfer = event as u16;
                checker.transfer_offsets[key.role as usize] += 1;
            }
        }
        if all_concrete {
            let mut count = 0;
            let mut actor = 0;
            while actor < checker.actor_bound {
                if used_actors[actor] {
                    checker.actor_domain[count] = actor as u8;
                    count += 1;
                }
                actor += 1;
            }
            checker.constant_actor_count = Some(count as u16);
        }
        if checker.first_transfer != u16::MAX {
            checker.index_uses();
        }
        checker
    }

    // ReceiverIndex proves this reverse-built chain is exactly the original
    // ascending receiver filter, including each bounded source window.
    const fn first_receiver_candidate(&self, receiver: u8, begin: usize) -> usize {
        if self.constant_actor_count.is_none() {
            return begin;
        }
        let mut event = self.first_receiver[receiver as usize] as usize;
        // ReceiverStart: the complete ascending chain cannot have a different
        // first eligible row when the real begin row itself is a match.
        if event < begin
            && begin < self.events.len()
            && self.events[begin].receiver.0 == receiver as u16
        {
            return begin;
        }
        while event < begin {
            event = self.next_receiver[event] as usize;
        }
        event
    }

    const fn next_receiver_candidate(&self, event: usize) -> usize {
        if self.constant_actor_count.is_none() {
            event + 1
        } else {
            self.next_receiver[event] as usize
        }
    }

    const fn use_roles(message: Message) -> [Option<u8>; 3] {
        [
            Some(message.from.role),
            Some(message.to.role),
            match message.payload {
                Payload::Endpoint(key) => Some(key.role),
                Payload::Wire { .. } => None,
            },
        ]
    }

    const fn index_uses(&mut self) {
        let mut event = 0;
        while event < self.events.len() {
            let roles = Self::use_roles(self.message_at(event));
            let mut side = 0;
            while side < roles.len() {
                if let Some(role) = roles[side] {
                    self.use_offsets[role as usize] += 1;
                }
                side += 1;
            }
            event += 1;
        }
        let mut role = 0;
        let mut total = 0;
        let mut transfers = 0;
        while role < ACTOR_COUNT {
            total += self.use_offsets[role];
            self.use_offsets[role] = total;
            transfers += self.transfer_offsets[role];
            self.transfer_offsets[role] = transfers;
            role += 1;
        }
        self.use_offsets[ACTOR_COUNT] = total;
        self.transfer_offsets[ACTOR_COUNT] = transfers;
        // Filling from the end leaves each bucket's lower bound in its offset.
        while event > 0 {
            event -= 1;
            let roles = Self::use_roles(self.message_at(event));
            if let Some(role) = roles[2] {
                let slot = &mut self.transfer_offsets[role as usize];
                *slot -= 1;
                self.transfer_events[*slot] = event as u16;
            }
            let mut side = 0;
            while side < roles.len() {
                if let Some(role) = roles[side] {
                    let slot = &mut self.use_offsets[role as usize];
                    *slot -= 1;
                    self.use_events[*slot / 3][*slot % 3] = event as u16;
                }
                side += 1;
            }
        }
    }

    const fn first_role_use(&self, role: usize, begin: usize) -> usize {
        let mut first = self.use_offsets[role];
        let mut last = self.use_offsets[role + 1];
        while first < last {
            let at = first + (last - first) / 2;
            if (self.use_events[at / 3][at % 3] as usize) < begin {
                first = at + 1;
            } else {
                last = at;
            }
        }
        first
    }

    // A subtree occupies one interval of the flattened message ordinals.
    const fn uses_in(&self, key: EndpointKey, (begin, end): (usize, usize)) -> bool {
        let role = key.role as usize;
        let mut first = self.first_role_use(role, begin);
        while first < self.use_offsets[role + 1] {
            let event = self.use_events[first / 3][first % 3] as usize;
            if event >= end {
                break;
            }
            if self.message_at(event).uses(key) {
                return true;
            }
            first += 1;
        }
        false
    }

    // BodyUseSummary proves exact membership, including absent roles and
    // component collisions. Uninitialized or mismatched scratch and multiple
    // components retain the original query without granting any owner fact.
    const fn uses_in_body(&self, body: &Body<'_>, key: EndpointKey) -> bool {
        let interval = (body.start, body.start + body.source.event_count());
        match body.entry_owners.body_use(key, interval) {
            Some(used) => used,
            None => self.uses_in(key, interval),
        }
    }

    const fn uses_before_return(
        &self,
        key: EndpointKey,
        (begin, end): (usize, usize),
        path: &Context<'_>,
    ) -> bool {
        let role = key.role as usize;
        let mut first = self.first_role_use(role, begin);
        while first < self.use_offsets[role + 1] {
            let event = self.use_events[first / 3][first % 3] as usize;
            if event > end {
                break;
            }
            if self.message_at(event).uses(key)
                && (event == end || self.before(event, end))
                && !matches!(self.present_at(event, path), Ok(false))
            {
                return true;
            }
            first += 1;
        }
        false
    }

    const fn include_actor_bound(&mut self, reference: ActorRef) {
        if reference.0 < 256 && reference.0 as usize >= self.actor_bound {
            self.actor_bound = reference.0 as usize + 1;
        }
    }

    const fn transfers_from(&self, cut: usize) -> usize {
        if cut == 0 {
            self.first_transfer as usize
        } else {
            self.next_transfer[cut - 1] as usize
        }
    }

    // Each bucket is in source order. Candidates still compare the full key.
    const fn first_role_transfer(&self, role: usize, cut: usize) -> usize {
        let mut first = self.transfer_offsets[role];
        let mut last = self.transfer_offsets[role + 1];
        while first < last {
            let at = first + (last - first) / 2;
            if (self.transfer_events[at] as usize) < cut {
                first = at + 1;
            } else {
                last = at;
            }
        }
        first
    }

    // Binary splits are unique and nonzero. Route membership needs only route
    // ancestors. Forward order needs only right arms of par/route ancestors
    // whose left arm contains the earlier event. Neither walk needs seq/roll.
    const fn index_scopes(
        &mut self,
        source: &Source<'_>,
        start: usize,
        (route, exclusion): (u16, u16),
        nonrepeating: bool,
        nullable: (u16, u16),
    ) {
        match source {
            Source::Send(_) => {
                self.event_scopes[start] = (route, exclusion);
                self.nonrepeating[start] = nonrepeating;
                self.nullable_context[start] = nullable;
            }
            Source::Seq(left, right, _) => {
                self.index_scopes(left, start, (route, exclusion), nonrepeating, nullable);
                self.index_scopes(
                    right,
                    start + left.event_count(),
                    (route, exclusion),
                    nonrepeating,
                    nullable,
                );
            }
            Source::Par(left, right, _) | Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let scope = Scope {
                    start: start as u16,
                    split: split as u16,
                    stop: (split + right.event_count()) as u16,
                };
                self.scopes[split] = (scope, route, exclusion);
                let route = if matches!(source, Source::Route { .. }) {
                    split as u16
                } else {
                    route
                };
                self.index_scopes(left, start, (route, split as u16), nonrepeating, nullable);
                self.index_scopes(right, split, (route, exclusion), nonrepeating, nullable);
            }
            Source::Roll(body, _) => {
                let nullable = if source.roll_allows_empty() {
                    (start as u16, (start + body.event_count()) as u16)
                } else {
                    nullable
                };
                self.index_scopes(body, start, (route, exclusion), false, nullable);
            }
        }
    }

    const fn before(&self, first: usize, second: usize) -> bool {
        if first >= second {
            return false;
        }
        let mut split = self.event_scopes[first].1;
        while split != 0 {
            // Every forward-exclusion parent has a strictly larger split.
            // BeforeAncestor derives this from the original source walk.
            if second < split as usize {
                return true;
            }
            let (scope, _, parent) = self.scopes[split as usize];
            if second < scope.stop as usize {
                return false;
            }
            split = parent;
        }
        true
    }

    const fn present_at(&self, event: usize, path: &Context<'_>) -> Result<bool, Scope> {
        match self.excluded_until(self.event_scopes[event].0, event, path) {
            Ok(excluded) => Ok(excluded.is_none()),
            Err(scope) => Err(scope),
        }
    }

    // An outer unknown or exclusion masks every inner answer. Inspect the
    // same finite indexed parent chain outside first and stop at that mask.
    // OuterObstacle proves equality of the full Result, Scope and end bound.
    const fn excluded_until(
        &self,
        route: u16,
        event: usize,
        path: &Context<'_>,
    ) -> Result<Option<usize>, Scope> {
        if route == 0 {
            return Ok(None);
        }
        let (scope, parent, _) = self.scopes[route as usize];
        match self.excluded_until(parent, event, path) {
            Ok(None) => (),
            obstacle => return obstacle,
        }
        match path.get(scope) {
            None => Err(scope),
            Some(Arm::Left) if event >= scope.split as usize => Ok(Some(scope.stop as usize)),
            Some(Arm::Right) if event < scope.split as usize => Ok(Some(scope.split as usize)),
            Some(_) => Ok(None),
        }
    }

    #[cfg(any(kani, all(test, hibana_repo_tests)))]
    const fn wire_fixture<'a, const D: usize>(
        source: &'a Source<'a>,
        image: &'a ActorImage<E, D>,
        messages: &'a [Option<Message>],
    ) -> Checker<'a, E> {
        assert!(!source.has_delegation());
        Checker::new(
            source,
            (
                image.event_actors(),
                image.choices.split_at(image.choice_len).0,
            ),
            (Query::wire(source), messages),
        )
    }

    const fn message_at(&self, event: usize) -> Message {
        match self.messages[event] {
            Some(message) => message,
            None => panic!("checked source message is missing"),
        }
    }

    const fn may_use_actor(
        &self,
        mut reference: ActorRef,
        actors: &[u64; ACTOR_WORDS],
        path: &Context<'_>,
    ) -> bool {
        while reference.0 >= 256 {
            let choice = self.decisions[reference.0 as usize - 256];
            reference = match path.get(choice.scope) {
                Some(Arm::Left) => choice.left,
                Some(Arm::Right) => choice.right,
                None => {
                    if self.may_use_actor(choice.left, actors, path) {
                        return true;
                    }
                    choice.right
                }
            };
        }
        let actor = reference.0 as usize;
        actors[actor / 64] & (1 << (actor % 64)) != 0
    }

    const fn owner(&self, key: EndpointKey, cut: usize, path: &Context<'_>) -> Result<u8, Scope> {
        // Both the repeated resource and a proposed guard are known payloads
        // of Endpoint transfers in the original source.
        match self.query.delegated_owner(At { key, cut }, path) {
            Evaluation::Atom(Atom::Actor(actor)) => Ok(actor),
            Evaluation::Choice(scope) => Err(scope),
            Evaluation::Atom(Atom::Initial(_)) => panic!("unresolved checked initial owner"),
        }
    }

    const fn entry_owner(
        &self,
        body: &Body<'_>,
        key: EndpointKey,
        path: &Context<'_>,
    ) -> Result<u8, Scope> {
        match body.entry_owners.get(key) {
            Some(actor) => Ok(actor),
            None => self.owner(key, body.start, path),
        }
    }

    const fn reentry_key(
        &self,
        symbol: super::super::Symbol,
        (start, end): (usize, usize),
    ) -> bool {
        let role = symbol.key.role as usize;
        let first = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        matches!(symbol.kind, EndpointKind::Delegated)
            && first < stop
            && self.transfer_events[stop - 1] as usize >= end
            && self.uses_in(symbol.key, (start, end))
    }

    const fn collect_entry_owners(
        &self,
        interval: (usize, usize),
        ancestors: &Context<'_>,
    ) -> EntryOwners {
        let mut owners = EntryOwners::EMPTY;
        let mut event = interval.0;
        while event < interval.1 {
            let message = self.message_at(event);
            owners.insert_use(message.from);
            owners.insert_use(message.to);
            if let Payload::Endpoint(key) = message.payload {
                owners.insert_use(key);
            }
            event += 1;
        }
        owners.use_interval = Some(interval);
        let mut index = 0;
        while index < self.query.symbols.len() {
            let Some(symbol) = self.query.symbols[index] else {
                panic!("collected reentry resource");
            };
            if self.reentry_key(symbol, interval) {
                // Production Checkers exist only after complete ownership
                // validation. Every queried full key is collected, all initial
                // owners are rooted, and the query returns an actor or a choice.
                // A choice (or an unresolved fixture atom) is not a diagnostic
                // here: leave it to the original demand-driven owner lookup.
                if let Evaluation::Atom(Atom::Actor(actor)) = self.query.delegated_owner(
                    At {
                        key: symbol.key,
                        cut: interval.0,
                    },
                    ancestors,
                ) {
                    owners.insert(symbol.key, actor);
                }
            }
            index += 1;
        }
        owners
    }

    #[cfg(any(kani, all(test, hibana_repo_tests)))]
    const fn present(
        source: &Source<'_>,
        start: usize,
        event: usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        match source {
            Source::Send(_) => Ok(true),
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                let split = start + left.event_count();
                if event < split {
                    Self::present(left, start, event, path)
                } else {
                    Self::present(right, split, event, path)
                }
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let scope = Scope {
                    start: start as u16,
                    split: split as u16,
                    stop: (split + right.event_count()) as u16,
                };
                match path.get(scope) {
                    None => Err(scope),
                    Some(Arm::Left) if event < split => Self::present(left, start, event, path),
                    Some(Arm::Right) if event >= split => Self::present(right, split, event, path),
                    Some(_) => Ok(false),
                }
            }
            Source::Roll(body, _) => Self::present(body, start, event, path),
        }
    }

    const fn side(&self, event: usize, side: usize, path: &Context<'_>) -> Result<u8, Scope> {
        let pair = self.events[event];
        let reference = if side == 0 {
            pair.sender
        } else {
            pair.receiver
        };
        reference.resolve(self.decisions, path)
    }

    const fn run(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        owners: &mut (Option<u8>, Option<u8>),
        (departure_floor, limit): (&mut usize, usize),
    ) -> Result<bool, Scope> {
        let owner = match owners.0 {
            Some(actor) => actor,
            None => match self.entry_owner(body, body.key, path) {
                Ok(actor) => {
                    owners.0 = Some(actor);
                    actor
                }
                Err(choice) => return Err(choice),
            },
        };
        let final_owner = match owners.1 {
            Some(actor) => actor,
            None => match self.owner(body.key, self.events.len(), path) {
                Ok(actor) => {
                    owners.1 = Some(actor);
                    actor
                }
                Err(choice) => return Err(choice),
            },
        };
        if owner == final_owner {
            return self.temporary_departures(body, (owner, limit), departure_floor, path);
        }
        self.origins(body, owner, path)
    }

    // An outgoing transfer occurs in its role's use bucket, which also
    // includes every use of that resource after the transfer.
    const fn departure_limit(&self, body: &Body<'_>) -> usize {
        let end = body.start + body.source.event_count();
        let mut limit = end;
        let mut outgoing = self.transfers_from(body.start);
        while outgoing < end {
            if let Payload::Endpoint(key) = self.message_at(outgoing).payload
                && !key.same(body.key)
            {
                let last = self.use_offsets[key.role as usize + 1] - 1;
                let boundary = self.use_events[last / 3][last % 3] as usize + 1;
                if boundary > limit {
                    limit = boundary;
                }
            }
            outgoing = self.next_transfer[outgoing] as usize;
        }
        limit
    }

    const fn transfer(
        &self,
        event: usize,
        key: EndpointKey,
        path: &Context<'_>,
    ) -> Result<Transfer, Scope> {
        if !matches!(self.message_at(event).payload,
            Payload::Endpoint(payload) if payload.same(key))
        {
            return Ok(Transfer::ExcludedUntil(event + 1));
        }
        match self.excluded_until(self.event_scopes[event].0, event, path) {
            Ok(Some(end)) => return Ok(Transfer::ExcludedUntil(end)),
            Ok(None) => (),
            Err(scope) => return Err(scope),
        }
        let sender = match self.side(event, 0, path) {
            Ok(actor) => actor,
            Err(scope) => return Err(scope),
        };
        match self.side(event, 1, path) {
            Ok(receiver) => Ok(Transfer::Selected { sender, receiver }),
            Err(scope) => Err(scope),
        }
    }

    /// A temporary absence is harmless when its return can proceed without
    /// resources moved by a fresh visit. Only irreversible sends that can
    /// obstruct that return need fresh permission; ordinary queued messages
    /// may wait for a return through an independent logical view.
    const fn temporary_departures(
        &self,
        body: &Body<'_>,
        (owner, limit): (u8, usize),
        floor: &mut usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let end = body.start + body.source.event_count();
        if limit <= end {
            return Ok(true);
        }
        let mut needed = [0; E];
        let mut first_seed = limit;
        let begin = if *floor > end { *floor } else { end };
        let role = body.key.role as usize;
        let mut candidate = self.first_role_transfer(role, begin);
        let stop = self.transfer_offsets[role + 1];
        while candidate < stop {
            let event = self.transfer_events[candidate] as usize;
            candidate += 1;
            if event >= limit {
                break;
            }
            // Every earlier candidate before the first seed is settled.
            *floor = if event < first_seed {
                event
            } else {
                first_seed
            };
            let pair = self.events[event];
            if (pair.sender.0 < 256 && pair.sender.0 != owner as u16)
                || pair.receiver.0 == owner as u16
            {
                continue;
            }
            match self.transfer(event, body.key, path) {
                Ok(Transfer::Selected { sender, receiver })
                    if sender == owner && receiver != owner =>
                {
                    let returned = match self.return_from(body.key, candidate, owner, path) {
                        Ok(Some(returned)) => returned,
                        Ok(None) => return Ok(false),
                        Err(scope) => return Err(scope),
                    };
                    // An already required transfer cannot add another seed.
                    // Unchosen arms remain possible for each unmarked transfer.
                    if !body.source.has_delegation()
                        || !self.outgoing_resource_used_between(
                            body,
                            (event, returned),
                            &needed,
                            path,
                        )
                    {
                        continue;
                    }
                    let mut returning = [0; E];
                    returning[returned] = 2;
                    let (source, start) = self.return_window(event, returned);
                    match self.dependency_prefix(
                        (source, [start, start + source.event_count()]),
                        (event, returned + 1, returned),
                        &mut returning,
                        &mut [0; ACTOR_WORDS],
                        path,
                    ) {
                        Ok(()) => (),
                        Err(scope) => return Err(scope),
                    }
                    let mut outgoing = self.transfers_from(body.start);
                    while outgoing < end {
                        if needed[outgoing] == 0
                            && let Payload::Endpoint(key) = self.message_at(outgoing).payload
                            && !key.same(body.key)
                        {
                            // The body walk filters seed occurrences by
                            // route. Resolving each outgoing occurrence here
                            // would split unrelated choices before that walk.
                            let role = key.role as usize;
                            let mut candidate = self.first_role_use(role, event);
                            while candidate < self.use_offsets[role + 1] {
                                let prior = self.use_events[candidate / 3][candidate % 3] as usize;
                                if prior > returned {
                                    break;
                                }
                                let required = returning[prior];
                                if required != 0 {
                                    let message = self.message_at(prior);
                                    if (required & 1 != 0 && message.from.same(key))
                                        || (required & 2 != 0 && message.to.same(key))
                                        || matches!(message.payload, Payload::Endpoint(payload) if payload.same(key))
                                    {
                                        needed[outgoing] = 1;
                                        // Candidates run in increasing order, so a
                                        // later duplicate could not move this bound.
                                        if event < first_seed {
                                            first_seed = event;
                                        }
                                        break;
                                    }
                                }
                                candidate += 1;
                            }
                        }
                        outgoing = self.next_transfer[outgoing] as usize;
                    }
                }
                Ok(Transfer::ExcludedUntil(next)) => {
                    if next > event + 1 {
                        candidate = self.first_role_transfer(role, next);
                    }
                }
                Ok(Transfer::Selected { .. }) => (),
                Err(scope) => return Err(scope),
            }
        }
        // An empty result stays empty when the path is refined. A merged
        // dependency result with seeds may shrink, so recompute those seeds.
        *floor = first_seed;
        if first_seed == limit {
            return Ok(true);
        }
        self.permitted_origins(body, owner, &mut needed, path)
    }

    // The return search has resolved every route that encloses `last`.
    // When the entire interval is in that arm, the enclosing route and its
    // inactive sibling have no effect on the backward dependency traversal.
    const fn return_window(&self, first: usize, last: usize) -> (&Source<'_>, usize) {
        let mut source = self.root;
        let mut start = 0;
        loop {
            let (left, right) = match source {
                Source::Seq(left, right, _)
                | Source::Par(left, right, _)
                | Source::Route { left, right, .. } => (left, right),
                Source::Roll(body, _) => {
                    source = body;
                    continue;
                }
                Source::Send(_) => return (source, start),
            };
            let split = start + left.event_count();
            if last < split {
                source = left;
            } else if first >= split {
                source = right;
                start = split;
            } else {
                return (source, start);
            }
        }
    }

    const fn outgoing_resource_used_between(
        &self,
        body: &Body<'_>,
        (begin, end): (usize, usize),
        needed: &[u8; E],
        path: &Context<'_>,
    ) -> bool {
        let stop = body.start + body.source.event_count();
        let mut outgoing = self.transfers_from(body.start);
        while outgoing < stop {
            if needed[outgoing] == 0
                && let Payload::Endpoint(key) = self.message_at(outgoing).payload
                && !key.same(body.key)
                && !matches!(self.present_at(outgoing, path), Ok(false))
                && self.uses_before_return(key, (begin, end), path)
            {
                return true;
            }
            outgoing = self.next_transfer[outgoing] as usize;
        }
        false
    }

    const fn return_after(
        &self,
        departure: usize,
        owner: u8,
        path: &Context<'_>,
    ) -> Result<Option<usize>, Scope> {
        let Payload::Endpoint(key) = self.message_at(departure).payload else {
            panic!("resource departure is not an Endpoint transfer");
        };
        let first = self.first_role_transfer(key.role as usize, departure + 1);
        self.return_from(key, first, owner, path)
    }

    const fn return_from(
        &self,
        key: EndpointKey,
        mut candidate: usize,
        owner: u8,
        path: &Context<'_>,
    ) -> Result<Option<usize>, Scope> {
        let role = key.role as usize;
        let stop = self.transfer_offsets[role + 1];
        while candidate < stop {
            let event = self.transfer_events[candidate] as usize;
            candidate += 1;
            let receiver = self.events[event].receiver;
            if (receiver.0 < 256 && receiver.0 != owner as u16)
                || !matches!(self.message_at(event).payload,
                    Payload::Endpoint(payload) if payload.same(key))
            {
                continue;
            }
            match self.excluded_until(self.event_scopes[event].0, event, path) {
                Ok(Some(next)) => candidate = self.first_role_transfer(role, next),
                Ok(None) => match receiver.resolve(self.decisions, path) {
                    Ok(actor) if actor == owner => return Ok(Some(event)),
                    Ok(_) => (),
                    Err(scope) => return Err(scope),
                },
                Err(scope) => return Err(scope),
            }
        }
        Ok(None)
    }

    const fn causally_before(
        &self,
        first: (usize, usize),
        second: (usize, usize),
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        if first.0 > second.0 || (first.0 == second.0 && first.1 >= second.1) {
            return Ok(false);
        }
        let strictly_ordered = self.before(first.0, second.0);
        if first.0 != second.0 && !strictly_ordered {
            // Actor-local edges follow source order. Transitive paths and
            // same-message send/receive edges cannot cross an unordered pair.
            return Ok(false);
        }
        let target_present = self.present_at(second.0, path);
        // An already selected path through the source can prove the edge
        // without building the target's full predecessor set.
        if strictly_ordered
            && matches!(target_present, Ok(true))
            && matches!(self.present_at(first.0, path), Ok(true))
            && let (Ok(origin), Ok(target)) = (
                self.side(first.0, first.1, path),
                self.side(second.0, second.1, path),
            )
        {
            let receiver = if first.1 == 0 {
                match self.side(first.0, 1, path) {
                    Ok(actor) => Some(actor),
                    Err(_) => None,
                }
            } else {
                None
            };
            let sender = if second.1 == 1 {
                match self.side(second.0, 0, path) {
                    Ok(actor) => Some(actor),
                    Err(_) => None,
                }
            } else {
                None
            };
            if origin == target
                || matches!(receiver, Some(actor) if actor == target)
                || matches!(sender, Some(actor) if actor == origin)
                || matches!((receiver, sender), (Some(left), Some(right)) if left == right)
                || self.known_causal_path(
                    (first.0, second.0),
                    (origin, receiver),
                    (target, sender),
                    path,
                )
            {
                return Ok(true);
            }
        }
        let mut needed = [0; E];
        needed[second.0] = 1 << second.1;
        let (source, start) = if matches!(target_present, Ok(true)) {
            // All enclosing routes of the target have been selected. Neither
            // sibling outside this window can contribute to its predecessors.
            self.return_window(first.0, second.0)
        } else {
            (self.root, 0)
        };
        match self.dependency_prefix(
            (source, [start, start + source.event_count()]),
            (first.0, second.0 + 1, second.0),
            &mut needed,
            &mut [0; ACTOR_WORDS],
            path,
        ) {
            Ok(()) => Ok(needed[first.0] & (1 << first.1) != 0),
            Err(scope) => Err(scope),
        }
    }

    // Every retained point witnesses a path from the origin. Extend it
    // only across structural source order, including between two intervening
    // messages. A preorder scan alone would wrongly connect parallel arms.
    const fn known_causal_path(
        &self,
        (first, last): (usize, usize),
        (origin, receiver): (u8, Option<u8>),
        (target, sender): (u8, Option<u8>),
        path: &Context<'_>,
    ) -> bool {
        let mut witnesses = [u16::MAX; ACTOR_COUNT];
        witnesses[origin as usize] = first as u16;
        if let Some(receiver) = receiver {
            witnesses[receiver as usize] = first as u16;
        }
        let mut event = first + 1;
        // Every witness is first or structurally after first. A right arm
        // excluded by first's source-order ancestors cannot extend any witness.
        // These ancestor ranges are increasing and disjoint; skip each once.
        let mut excluded = self.event_scopes[first].1;
        while event < last {
            while excluded != 0 && event >= excluded as usize {
                let (scope, _, parent) = self.scopes[excluded as usize];
                if event < scope.stop as usize {
                    event = scope.stop as usize;
                }
                excluded = parent;
            }
            if event >= last {
                break;
            }
            let pair = self.events[event];
            if let Ok(sender_actor) = pair.sender.resolve(self.decisions, path) {
                let prior = witnesses[sender_actor as usize];
                if prior != u16::MAX && self.before(prior as usize, event) {
                    match self.excluded_until(self.event_scopes[event].0, event, path) {
                        Ok(Some(end)) => {
                            event = end;
                            continue;
                        }
                        Err(scope) => {
                            event = scope.stop as usize;
                            continue;
                        }
                        Ok(None) => (),
                    }
                    if let Ok(receiver) = pair.receiver.resolve(self.decisions, path) {
                        if (receiver == target
                            || matches!(sender, Some(actor) if actor == receiver))
                            && self.before(event, last)
                        {
                            return true;
                        }
                        // An already witnessed point remains valid. Keeping one
                        // per actor is sufficient for this positive search.
                        if witnesses[receiver as usize] == u16::MAX {
                            witnesses[receiver as usize] = event as u16;
                        }
                    }
                }
            }
            event += 1;
        }
        false
    }

    /// A local entry resource can guard a remote resource's entire absence.
    /// Its send precedes the remote departure; restoring it follows acceptance
    /// of the remote return. That accepted return can then be received without
    /// another visit. Preorder alone supplies neither causal edge.
    const fn guarded_excursion(
        &self,
        body: &Body<'_>,
        (actor, owner): (u8, u8),
        departure: usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let floor = body.start + body.source.event_count();
        let mut guard = self.transfers_from(floor);
        let mut unresolved = None;
        let mut returned = None;
        while guard < departure {
            let pair = self.events[guard];
            // A definite different sender or a return to this actor cannot
            // take its entry resource away. Conditional actors still resolve
            // below, under the same path as the entry owner.
            if (pair.sender.0 < 256 && pair.sender.0 != actor as u16)
                || pair.receiver.0 == actor as u16
            {
                guard = self.next_transfer[guard] as usize;
                continue;
            }
            if let Payload::Endpoint(key) = self.message_at(guard).payload
                && !key.same(body.key)
                && self.uses_in_body(body, key)
            {
                let result = self.guard_covers_departure(
                    (body, key),
                    (actor, owner),
                    (guard, departure),
                    &mut returned,
                    path,
                );
                match result {
                    Ok(true) => return Ok(true),
                    Ok(false) => (),
                    Err(scope) if unresolved.is_none() => unresolved = Some(scope),
                    Err(_) => (),
                }
            }
            guard = self.next_transfer[guard] as usize;
        }
        match unresolved {
            Some(scope) => Err(scope),
            None => Ok(false),
        }
    }

    const fn guard_covers_departure(
        &self,
        (body, key): (&Body<'_>, EndpointKey),
        (actor, owner): (u8, u8),
        (guard, departure): (usize, usize),
        returned: &mut Option<Result<Option<usize>, Scope>>,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        if !self.before(guard, departure) {
            return Ok(false);
        }
        let (sender, receiver) = match self.transfer(guard, key, path) {
            Ok(Transfer::Selected { sender, receiver }) => (sender, receiver),
            Ok(Transfer::ExcludedUntil(_)) => return Ok(false),
            Err(scope) => return Err(scope),
        };
        if sender != actor || receiver == actor {
            return Ok(false);
        }
        match self.entry_owner(body, key, path) {
            Ok(holder) if holder == actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        match self.causally_before((guard, 0), (departure, 0), path) {
            Ok(true) => (),
            other => return other,
        }
        // A permanent guard never needs the restoration edge. A temporary
        // one shares the queried return with any other guard for this departure.
        let guard_return = match self.return_after(guard, actor, path) {
            Ok(Some(event)) => event,
            Ok(None) => return Ok(true),
            Err(scope) => return Err(scope),
        };
        let resource_return = match *returned {
            Some(result) => result,
            None => {
                let result = self.return_after(departure, owner, path);
                *returned = Some(result);
                result
            }
        };
        match resource_return {
            Ok(Some(event)) => self.causally_before((event, 0), (guard_return, 1), path),
            Ok(None) => Ok(false),
            Err(scope) => Err(scope),
        }
    }

    const fn guarded_departures(
        &self,
        body: &Body<'_>,
        owner: u8,
        actor: u8,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let mut found = false;
        let role = body.key.role as usize;
        let end = body.start + body.source.event_count();
        let mut candidate = self.first_role_transfer(role, end);
        let stop = self.transfer_offsets[role + 1];
        while candidate < stop {
            let event = self.transfer_events[candidate] as usize;
            candidate += 1;
            let pair = self.events[event];
            if (pair.sender.0 < 256 && pair.sender.0 != owner as u16)
                || pair.receiver.0 == owner as u16
            {
                continue;
            }
            match self.transfer(event, body.key, path) {
                Ok(Transfer::Selected { sender, receiver })
                    if sender == owner && receiver != owner =>
                {
                    found = true;
                    match self.guarded_excursion(body, (actor, owner), event, path) {
                        Ok(true) => (),
                        other => return other,
                    }
                }
                Ok(Transfer::ExcludedUntil(next)) => {
                    if next > event + 1 {
                        candidate = self.first_role_transfer(role, next);
                    }
                }
                Ok(Transfer::Selected { .. }) => (),
                Err(scope) => return Err(scope),
            }
        }
        Ok(found)
    }

    // A latest raw full-key prefix transfer which is known present stays
    // latest on every completion of this path. Do not resolve an unknown
    // prefix or borrow a different component's entry owner.
    const fn known_prefix_owner(
        &self,
        key: EndpointKey,
        cut: usize,
        actor: u8,
        path: &Context<'_>,
    ) -> bool {
        let role = key.role as usize;
        let first = self.transfer_offsets[role];
        let mut candidate = self.first_role_transfer(role, cut);
        while candidate > first {
            candidate -= 1;
            let event = self.transfer_events[candidate] as usize;
            if matches!(self.message_at(event).payload,
                Payload::Endpoint(payload) if payload.same(key))
            {
                return self.events[event].receiver.0 == actor as u16
                    && matches!(self.present_at(event, path), Ok(true));
            }
        }
        false
    }

    // Scan every source arm, including currently unselected arms. A possible
    // return is enough to refuse this positive certificate. The exact checker
    // still handles temporary guards and conditional actor images.
    const fn possible_guard_return(&self, key: EndpointKey, after: usize, actor: u8) -> bool {
        let role = key.role as usize;
        let mut candidate = self.first_role_transfer(role, after + 1);
        let stop = self.transfer_offsets[role + 1];
        while candidate < stop {
            let event = self.transfer_events[candidate] as usize;
            candidate += 1;
            let receiver = self.events[event].receiver.0;
            if (receiver == actor as u16 || receiver >= ACTOR_COUNT as u16)
                && matches!(self.message_at(event).payload,
                    Payload::Endpoint(payload) if payload.same(key))
            {
                return true;
            }
        }
        false
    }

    // Either the guard's receive already reaches the resource owner, or one
    // known-present transfer relays from an initial guard actor to that owner.
    // Both source-order edges are required: preorder cannot cross a par arm.
    // The existing causal scan retains these initial witnesses, regardless of
    // extra selected rows. Unknown presence and longer paths keep the fallback.
    const fn known_guard_relay(
        &self,
        guard: usize,
        departure: usize,
        owner: u8,
        path: &Context<'_>,
    ) -> bool {
        let initial = self.events[guard];
        if initial.receiver.0 == owner as u16 {
            return true;
        }
        let mut relay = self.next_transfer[guard] as usize;
        while relay < departure {
            let pair = self.events[relay];
            if (pair.sender.0 == initial.sender.0 || pair.sender.0 == initial.receiver.0)
                && pair.receiver.0 == owner as u16
                && self.before(guard, relay)
                && self.before(relay, departure)
                && matches!(self.present_at(relay, path), Ok(true))
            {
                return true;
            }
            relay = self.next_transfer[relay] as usize;
        }
        false
    }

    // This is a narrow permanent branch of guard_covers_departure. A selected
    // direct or single-relay guard supplies the existing causal edge, and the
    // complete raw transfer table rules out every possible guard restoration.
    const fn permanent_causal_guard(
        &self,
        body: &Body<'_>,
        owner: u8,
        actor: u8,
        departure: usize,
        path: &Context<'_>,
    ) -> bool {
        let end = body.start + body.source.event_count();
        let mut guard = self.transfers_from(end);
        while guard < departure {
            let pair = self.events[guard];
            if pair.sender.0 == actor as u16
                && pair.receiver.0 < ACTOR_COUNT as u16
                && pair.receiver.0 != actor as u16
                && let Payload::Endpoint(key) = self.message_at(guard).payload
                && !key.same(body.key)
                && self.uses_in_body(body, key)
                && self.before(guard, departure)
                && matches!(self.present_at(guard, path), Ok(true))
                && self.known_prefix_owner(key, body.start, actor, path)
                && !self.possible_guard_return(key, guard, actor)
                && self.known_guard_relay(guard, departure, owner, path)
            {
                return true;
            }
            guard = self.next_transfer[guard] as usize;
        }
        false
    }

    // Quantify over all possible source departures, not just a chosen arm.
    // At least one known-present departure is required, matching the exact
    // guard search's `found` condition. Positive ancestor presence, fixed
    // prefix ownership and raw no-return were proved before this Rust edit.
    const fn structural_guarded_departures(
        &self,
        body: &Body<'_>,
        owner: u8,
        actor: u8,
        path: &Context<'_>,
    ) -> bool {
        if actor == owner || self.constant_actor_count.is_none() {
            return false;
        }
        let mut found = false;
        let role = body.key.role as usize;
        let end = body.start + body.source.event_count();
        let mut candidate = self.first_role_transfer(role, end);
        let stop = self.transfer_offsets[role + 1];
        while candidate < stop {
            let event = self.transfer_events[candidate] as usize;
            candidate += 1;
            let pair = self.events[event];
            if pair.sender.0 == owner as u16
                && pair.receiver.0 != owner as u16
                && matches!(self.message_at(event).payload,
                    Payload::Endpoint(key) if key.same(body.key))
            {
                if !self.permanent_causal_guard(body, owner, actor, event, path) {
                    return false;
                }
                found = found || matches!(self.present_at(event, path), Ok(true));
            }
        }
        found
    }

    // A positive check uses the actual owner, prior receives and the proved
    // structural permanent-guard certificate above. Unknown routes retain
    // only receive credit common to both arms. All guard lookups use the same
    // immutable partial path; their scratch bits only memoize that predicate.
    // Every nonpositive result keeps the original exact graph/guard search.
    const fn common_permission_prefix(
        &self,
        (source, start): (&Source<'_>, usize),
        (body, owner): (&Body<'_>, u8),
        (incoming, guards): (&mut [u64; ACTOR_WORDS], &mut [u64; ACTOR_WORDS]),
        path: &Context<'_>,
    ) -> bool {
        match source {
            Source::Send(_) => {
                let sender = match self.side(start, 0, path) {
                    Ok(actor) => actor,
                    Err(_) => return false,
                };
                if sender != owner
                    && incoming[sender as usize / 64] & (1 << (sender % 64)) == 0
                    && guards[sender as usize / 64] & (1 << (sender % 64)) == 0
                {
                    if !self.structural_guarded_departures(body, owner, sender, path) {
                        return false;
                    }
                    guards[sender as usize / 64] |= 1 << (sender % 64);
                }
                let receiver = match self.side(start, 1, path) {
                    Ok(actor) => actor,
                    Err(_) => return false,
                };
                incoming[receiver as usize / 64] |= 1 << (receiver % 64);
                true
            }
            Source::Seq(left, right, _) => {
                if !self.common_permission_prefix(
                    (left, start),
                    (body, owner),
                    (incoming, guards),
                    path,
                ) {
                    return false;
                }
                self.common_permission_prefix(
                    (right, start + left.event_count()),
                    (body, owner),
                    (incoming, guards),
                    path,
                )
            }
            Source::Par(left, right, _) => {
                let mut left_after = *incoming;
                if !self.common_permission_prefix(
                    (left, start),
                    (body, owner),
                    (&mut left_after, guards),
                    path,
                ) || !self.common_permission_prefix(
                    (right, start + left.event_count()),
                    (body, owner),
                    (incoming, guards),
                    path,
                ) {
                    return false;
                }
                let mut word = 0;
                while word < ACTOR_WORDS {
                    incoming[word] |= left_after[word];
                    word += 1;
                }
                true
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let scope = Scope {
                    start: start as u16,
                    split: split as u16,
                    stop: (split + right.event_count()) as u16,
                };
                match path.get(scope) {
                    Some(Arm::Left) => self.common_permission_prefix(
                        (left, start),
                        (body, owner),
                        (incoming, guards),
                        path,
                    ),
                    Some(Arm::Right) => self.common_permission_prefix(
                        (right, split),
                        (body, owner),
                        (incoming, guards),
                        path,
                    ),
                    None => {
                        let mut left_after = *incoming;
                        if !self.common_permission_prefix(
                            (left, start),
                            (body, owner),
                            (&mut left_after, guards),
                            path,
                        ) || !self.common_permission_prefix(
                            (right, split),
                            (body, owner),
                            (incoming, guards),
                            path,
                        ) {
                            return false;
                        }
                        let mut word = 0;
                        while word < ACTOR_WORDS {
                            incoming[word] &= left_after[word];
                            word += 1;
                        }
                        true
                    }
                }
            }
            Source::Roll(inner, _) => self.common_permission_prefix(
                (inner, start),
                (body, owner),
                (incoming, guards),
                path,
            ),
        }
    }

    const fn origins(&self, body: &Body<'_>, owner: u8, path: &Context<'_>) -> Result<bool, Scope> {
        if self.constant_actor_count.is_some()
            && self.common_permission_prefix(
                (body.source, body.start),
                (body, owner),
                (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
                path,
            )
        {
            return Ok(true);
        }
        // A nonpositive common-credit attempt grants or rejects nothing.
        // Start the original exact graph and guarded permission calculation.
        let mut needed = [0u8; E];
        let mut actors = [0u16; E];
        let mut parents = ACTOR_ROOTS;
        let mut connected = [false; ACTOR_COUNT];
        match self.origins_graph(
            (body.source, body.start),
            body.key,
            (&mut parents, &mut connected),
            (&mut needed, &mut actors),
            path,
        ) {
            Ok(()) => (),
            Err(scope) => return Err(scope),
        }
        let mut event = body.start;
        let end = body.start + body.source.event_count();
        while event < end {
            if needed[event] != 0 {
                let root = Self::component_root(&mut parents, (actors[event] >> 8) as u8);
                needed[event] = if connected[root as usize] { 3 } else { 0 };
            }
            event += 1;
        }
        // Every action in an included actor component is already marked on
        // both sides. Actor-ordered predecessors cannot add another component,
        // so repeating the general dependency closure changes no needed bit.
        self.permission_prefix(
            (body.source, body.start),
            &needed,
            (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
            (body, owner),
            path,
        )
    }

    const fn component_root(parents: &mut [u8; ACTOR_COUNT], mut actor: u8) -> u8 {
        let mut root = actor;
        while parents[root as usize] != root {
            root = parents[root as usize];
        }
        while actor != root {
            let next = parents[actor as usize];
            parents[actor as usize] = root;
            actor = next;
        }
        root
    }

    const fn join_component(
        (parents, connected): (&mut [u8; ACTOR_COUNT], &mut [bool; ACTOR_COUNT]),
        (sender, receiver): (u8, u8),
        seed: bool,
    ) {
        let left = Self::component_root(parents, sender);
        let right = Self::component_root(parents, receiver);
        let marked = seed || connected[left as usize] || connected[right as usize];
        let root = if left < right {
            parents[right as usize] = left;
            left
        } else {
            parents[left as usize] = right;
            right
        };
        connected[root as usize] = marked;
    }

    // The identical event effect for the recursive and contiguous traversals.
    // Keep sender/receiver resolution before every scratch mutation so a Scope
    // returns the same complete state as the original recursive Send branch.
    const fn origins_graph_event(
        &self,
        event: usize,
        key: EndpointKey,
        (parents, connected): (&mut [u8; ACTOR_COUNT], &mut [bool; ACTOR_COUNT]),
        (needed, actors): (&mut [u8; E], &mut [u16; E]),
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        let sender = match self.side(event, 0, path) {
            Ok(actor) => actor,
            Err(scope) => return Err(scope),
        };
        let receiver = match self.side(event, 1, path) {
            Ok(actor) => actor,
            Err(scope) => return Err(scope),
        };
        let message = self.message_at(event);
        let seed = message.from.same(key)
            || message.to.same(key)
            || matches!(message.payload, Payload::Endpoint(payload) if payload.same(key));
        actors[event] = (sender as u16) << 8 | receiver as u16;
        needed[event] = 1;
        Self::join_component((parents, connected), (sender, receiver), seed);
        Ok(())
    }

    /// Merge an unresolved choice only when both arms yield the same partition
    /// and seeded components. Actor bindings are resolved under their actual
    /// arm; unequal states request the existing path split rather than joining
    /// possible holders. Cached event pairs belong only to compiler scratch.
    const fn origins_graph(
        &self,
        (source, start): (&Source<'_>, usize),
        key: EndpointKey,
        (parents, connected): (&mut [u8; ACTOR_COUNT], &mut [bool; ACTOR_COUNT]),
        (needed, actors): (&mut [u8; E], &mut [u16; E]),
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        match source {
            Source::Send(_) => {
                self.origins_graph_event(start, key, (parents, connected), (needed, actors), path)
            }
            Source::Seq(..) | Source::Roll(..) if source.is_sequential() => {
                // SequentialOrigins preserves the complete callback state and
                // first Scope over exactly the original ascending leaf offsets.
                let mut event = start;
                let end = start + source.event_count();
                while event < end {
                    match self.origins_graph_event(
                        event,
                        key,
                        (parents, connected),
                        (needed, actors),
                        path,
                    ) {
                        Ok(()) => (),
                        Err(scope) => return Err(scope),
                    }
                    event += 1;
                }
                Ok(())
            }
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                match self.origins_graph(
                    (left, start),
                    key,
                    (parents, connected),
                    (needed, actors),
                    path,
                ) {
                    Ok(()) => (),
                    Err(scope) => return Err(scope),
                }
                self.origins_graph(
                    (right, start + left.event_count()),
                    key,
                    (parents, connected),
                    (needed, actors),
                    path,
                )
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let scope = Scope {
                    start: start as u16,
                    split: split as u16,
                    stop: (split + right.event_count()) as u16,
                };
                match path.get(scope) {
                    Some(Arm::Left) => self.origins_graph(
                        (left, start),
                        key,
                        (parents, connected),
                        (needed, actors),
                        path,
                    ),
                    Some(Arm::Right) => self.origins_graph(
                        (right, split),
                        key,
                        (parents, connected),
                        (needed, actors),
                        path,
                    ),
                    None => {
                        let mut left_parents = *parents;
                        let mut left_connected = *connected;
                        match self.origins_graph(
                            (left, start),
                            key,
                            (&mut left_parents, &mut left_connected),
                            (needed, actors),
                            &path.select(Selection {
                                scope,
                                arm: Arm::Left,
                            }),
                        ) {
                            Ok(()) => (),
                            Err(scope) => return Err(scope),
                        }
                        match self.origins_graph(
                            (right, split),
                            key,
                            (parents, connected),
                            (needed, actors),
                            &path.select(Selection {
                                scope,
                                arm: Arm::Right,
                            }),
                        ) {
                            Ok(()) => (),
                            Err(scope) => return Err(scope),
                        }
                        let count = match self.constant_actor_count {
                            Some(count) => count as usize,
                            None => self.actor_bound,
                        };
                        let mut actor = 0;
                        while actor < count {
                            let actor_id = match self.constant_actor_count {
                                Some(_) => self.actor_domain[actor],
                                None => actor as u8,
                            };
                            // Outside the complete event-actor domain, roots
                            // stay self-rooted and unseeded under every union
                            // and compression. Their comparisons are inert.
                            // At a self-root both find/compress loops are exact
                            // no-ops, including every other parent-array entry.
                            let (a, b) = if left_parents[actor_id as usize] == actor_id
                                && parents[actor_id as usize] == actor_id
                            {
                                (actor_id, actor_id)
                            } else {
                                (
                                    Self::component_root(&mut left_parents, actor_id),
                                    Self::component_root(parents, actor_id),
                                )
                            };
                            if a != b || left_connected[a as usize] != connected[b as usize] {
                                return Err(scope);
                            }
                            actor += 1;
                        }
                        Ok(())
                    }
                }
            }
            Source::Roll(inner, _) => self.origins_graph(
                (inner, start),
                key,
                (parents, connected),
                (needed, actors),
                path,
            ),
        }
    }

    const fn permitted_origins(
        &self,
        body: &Body<'_>,
        owner: u8,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        match self.close_dependencies(body.source, body.start, needed, path) {
            Ok(()) => (),
            Err(scope) => return Err(scope),
        }

        self.permission_prefix(
            (body.source, body.start),
            needed,
            (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
            (body, owner),
            path,
        )
    }

    // Every needed send must own its entry authority, observe an earlier
    // needed receive, or hold a causal guard over the resource's absence.
    // Seq carries receive facts forward; par never lends a sibling's facts
    // before the join. Checking a send precedes recording its own receive.
    const fn permission_event(
        &self,
        event: usize,
        needed: u8,
        (incoming, guards): (&mut [u64; ACTOR_WORDS], &mut [u64; ACTOR_WORDS]),
        (body, owner): (&Body<'_>, u8),
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        if needed & 1 != 0 {
            let actor = match self.side(event, 0, path) {
                Ok(actor) => actor,
                Err(scope) => return Err(scope),
            };
            if actor != owner
                && incoming[actor as usize / 64] & (1 << (actor % 64)) == 0
                && guards[actor as usize / 64] & (1 << (actor % 64)) == 0
            {
                match self.guarded_departures(body, owner, actor, path) {
                    Ok(true) => guards[actor as usize / 64] |= 1 << (actor % 64),
                    Ok(false) => {
                        // This certificate protects this exact foreign wire
                        // origin only. It never grants actor-wide permission.
                        match self.custody_guarded_origin(body, owner, event, path) {
                            Ok(true) => (),
                            other => return other,
                        }
                    }
                    other => return other,
                }
            }
        }
        if needed & 2 != 0 {
            let actor = match self.side(event, 1, path) {
                Ok(actor) => actor,
                Err(scope) => return Err(scope),
            };
            incoming[actor as usize / 64] |= 1 << (actor % 64);
        }
        Ok(true)
    }

    const fn permission_prefix(
        &self,
        (source, start): (&Source<'_>, usize),
        needed: &[u8; E],
        (incoming, guards): (&mut [u64; ACTOR_WORDS], &mut [u64; ACTOR_WORDS]),
        (body, owner): (&Body<'_>, u8),
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let stop = start + source.event_count();
        let mut marked = stop;
        while marked > start && needed[marked - 1] == 0 {
            marked -= 1;
        }
        if marked == start {
            return Ok(true);
        }
        if source.is_sequential() {
            let mut event = start;
            while event < marked {
                if needed[event] != 0 {
                    match self.permission_event(
                        event,
                        needed[event],
                        (incoming, guards),
                        (body, owner),
                        path,
                    ) {
                        Ok(true) => (),
                        other => return other,
                    }
                }
                event += 1;
            }
            return Ok(true);
        }
        match source {
            Source::Send(_) => unreachable!(),
            Source::Seq(left, right, _) => {
                match self.permission_prefix(
                    (left, start),
                    needed,
                    (incoming, guards),
                    (body, owner),
                    path,
                ) {
                    Ok(true) => (),
                    other => return other,
                }
                self.permission_prefix(
                    (right, start + left.event_count()),
                    needed,
                    (incoming, guards),
                    (body, owner),
                    path,
                )
            }
            Source::Par(left, right, _) => {
                let mut left_after = *incoming;
                match self.permission_prefix(
                    (left, start),
                    needed,
                    (&mut left_after, guards),
                    (body, owner),
                    path,
                ) {
                    Ok(true) => (),
                    other => return other,
                }
                match self.permission_prefix(
                    (right, start + left.event_count()),
                    needed,
                    (incoming, guards),
                    (body, owner),
                    path,
                ) {
                    Ok(true) => (),
                    other => return other,
                }
                let mut word = 0;
                while word < ACTOR_WORDS {
                    incoming[word] |= left_after[word];
                    word += 1;
                }
                Ok(true)
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let scope = Scope {
                    start: start as u16,
                    split: split as u16,
                    stop: (split + right.event_count()) as u16,
                };
                match path.get(scope) {
                    Some(Arm::Left) => self.permission_prefix(
                        (left, start),
                        needed,
                        (incoming, guards),
                        (body, owner),
                        path,
                    ),
                    Some(Arm::Right) => self.permission_prefix(
                        (right, split),
                        needed,
                        (incoming, guards),
                        (body, owner),
                        path,
                    ),
                    None => {
                        let mut left_incoming = *incoming;
                        let mut left_guards = *guards;
                        match self.permission_prefix(
                            (left, start),
                            needed,
                            (&mut left_incoming, &mut left_guards),
                            (body, owner),
                            &path.select(Selection {
                                scope,
                                arm: Arm::Left,
                            }),
                        ) {
                            Ok(true) => (),
                            other => return other,
                        }
                        match self.permission_prefix(
                            (right, split),
                            needed,
                            (incoming, guards),
                            (body, owner),
                            &path.select(Selection {
                                scope,
                                arm: Arm::Right,
                            }),
                        ) {
                            Ok(true) => (),
                            other => return other,
                        }
                        let mut word = 0;
                        while word < ACTOR_WORDS {
                            if incoming[word] != left_incoming[word]
                                || guards[word] != left_guards[word]
                            {
                                return Err(scope);
                            }
                            word += 1;
                        }
                        Ok(true)
                    }
                }
            }
            Source::Roll(inner, _) => self.permission_prefix(
                (inner, start),
                needed,
                (incoming, guards),
                (body, owner),
                path,
            ),
        }
    }

    /// Close this visit's action dependencies with the original source order.
    const fn close_dependencies(
        &self,
        source: &Source<'_>,
        start: usize,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        self.close_dependencies_after(source, start, start, needed, path)
    }

    /// Propagate dependencies backwards through source structure. Sequence
    /// carries actor needs into its prefix; parallel arms receive the same
    /// suffix needs and merge only after both independent arms are processed.
    const fn close_dependencies_after(
        &self,
        source: &Source<'_>,
        start: usize,
        floor: usize,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        let begin = if floor > start { floor } else { start };
        let stop = start + source.event_count();
        let mut limit = stop;
        while limit > begin && needed[limit - 1] == 0 {
            limit -= 1;
        }
        let mut first_seed = begin;
        while first_seed < limit && needed[first_seed] == 0 {
            first_seed += 1;
        }
        self.dependency_prefix(
            (source, [start, stop]),
            (begin, limit, first_seed),
            needed,
            &mut [0; ACTOR_WORDS],
            path,
        )
    }

    // A u8 actor domain occupies four u64 words. This is compiler workspace,
    // not protocol progress or resident image storage.
    const fn dependency_event(
        &self,
        event: usize,
        needed: &mut [u8; E],
        incoming: &mut [u64; ACTOR_WORDS],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        let pair = self.events[event];
        // A conditional owner outside the demand cannot seed this event in
        // any completion of the current path. Do not split that unrelated
        // choice and rerun the complete dependency closure. Concrete pairs
        // keep the direct bitset path below.
        if needed[event] == 0
            && (pair.sender.0 >= 256 || pair.receiver.0 >= 256)
            && !self.may_use_actor(pair.sender, incoming, path)
            && !self.may_use_actor(pair.receiver, incoming, path)
        {
            return Ok(());
        }
        let sender = if (pair.sender.0 as usize) < ACTOR_COUNT {
            pair.sender.0 as usize
        } else {
            match pair.sender.resolve(self.decisions, path) {
                Ok(actor) => actor as usize,
                Err(scope) => return Err(scope),
            }
        };
        let mut bits = needed[event];
        let mut receiver = pair.receiver.0 as usize;
        if receiver >= ACTOR_COUNT
            && (bits & 2 != 0 || incoming[0] | incoming[1] | incoming[2] | incoming[3] != 0)
        {
            receiver = match pair.receiver.resolve(self.decisions, path) {
                Ok(actor) => actor as usize,
                Err(scope) => return Err(scope),
            };
        }
        let sender_word = sender / 64;
        let sender_bit = 1 << (sender % 64);
        if incoming[sender_word] & sender_bit != 0 {
            bits |= 1;
        }
        if receiver < ACTOR_COUNT {
            let receiver_word = receiver / 64;
            let receiver_bit = 1 << (receiver % 64);
            if bits & 2 != 0 || incoming[receiver_word] & receiver_bit != 0 {
                incoming[receiver_word] |= receiver_bit;
                bits |= 3;
            }
        }
        if bits & 1 != 0 {
            incoming[sender_word] |= sender_bit;
        }
        needed[event] = bits;
        Ok(())
    }

    const fn dependency_prefix(
        &self,
        (mut source, [mut start, mut stop]): (&Source<'_>, [usize; 2]),
        (floor, mut limit, first_seed): (usize, usize, usize),
        needed: &mut [u8; E],
        incoming: &mut [u64; ACTOR_WORDS],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        loop {
            if floor >= limit || stop <= floor || start >= limit {
                return Ok(());
            }
            let end = if stop < limit { stop } else { limit };
            let active = incoming[0] | incoming[1] | incoming[2] | incoming[3] != 0;
            // An unvisited subtree can only start from an original seed or
            // from demand propagated across its boundary. The latter still
            // visits predecessors that precede the earliest possible seed.
            if !active && end <= first_seed {
                return Ok(());
            }
            if stop - start > 1 && source.is_sequential() {
                let begin = if start > floor { start } else { floor };
                let mut event = end;
                let mut active = active;
                while event > begin {
                    event -= 1;
                    if active || needed[event] != 0 {
                        match self.dependency_event(event, needed, incoming, path) {
                            Ok(()) => active = true,
                            Err(scope) => return Err(scope),
                        }
                    }
                }
                return Ok(());
            }
            limit = if !active && first_seed + 1 < end {
                let begin = if start > floor { start } else { floor };
                // A backward walk with no incoming demand can start at its
                // last seed. A query seeded at one operation already has that bound.
                let mut event = end;
                while event > begin && needed[event - 1] == 0 {
                    event -= 1;
                }
                if event == begin {
                    return Ok(());
                }
                event
            } else {
                end
            };
            match source {
                Source::Send(_) => return self.dependency_event(start, needed, incoming, path),
                Source::Seq(left, right, _) => {
                    let split = start + left.event_count();
                    if split <= floor {
                        source = right;
                        start = split;
                        continue;
                    }
                    if split < limit {
                        match self.dependency_prefix(
                            (right, [split, stop]),
                            (floor, limit, first_seed),
                            needed,
                            incoming,
                            path,
                        ) {
                            Ok(()) => (),
                            Err(scope) => return Err(scope),
                        }
                    }
                    source = left;
                    stop = split;
                }
                Source::Par(left, right, _) => {
                    let split = start + left.event_count();
                    if split <= floor || !active && split <= first_seed {
                        source = right;
                        start = split;
                        continue;
                    }
                    if split >= limit {
                        source = left;
                        stop = split;
                        continue;
                    }
                    let mut left_after = *incoming;
                    match self.dependency_prefix(
                        (left, [start, split]),
                        (floor, limit, first_seed),
                        needed,
                        &mut left_after,
                        path,
                    ) {
                        Ok(()) => (),
                        Err(scope) => return Err(scope),
                    }
                    match self.dependency_prefix(
                        (right, [split, stop]),
                        (floor, limit, first_seed),
                        needed,
                        incoming,
                        path,
                    ) {
                        Ok(()) => (),
                        Err(scope) => return Err(scope),
                    }
                    let mut word = 0;
                    while word < ACTOR_WORDS {
                        incoming[word] |= left_after[word];
                        word += 1;
                    }
                    return Ok(());
                }
                Source::Route { left, right, .. } => {
                    let split = start + left.event_count();
                    let scope = Scope {
                        start: start as u16,
                        split: split as u16,
                        stop: stop as u16,
                    };
                    match path.get(scope) {
                        Some(Arm::Left) => {
                            source = left;
                            stop = split;
                        }
                        Some(Arm::Right) => {
                            source = right;
                            start = split;
                        }
                        None => {
                            let mut left_incoming = *incoming;
                            match self.dependency_prefix(
                                (left, [start, split]),
                                (floor, limit, first_seed),
                                needed,
                                &mut left_incoming,
                                &path.select(Selection {
                                    scope,
                                    arm: Arm::Left,
                                }),
                            ) {
                                Ok(()) => (),
                                Err(scope) => return Err(scope),
                            }
                            match self.dependency_prefix(
                                (right, [split, stop]),
                                (floor, limit, first_seed),
                                needed,
                                incoming,
                                &path.select(Selection {
                                    scope,
                                    arm: Arm::Right,
                                }),
                            ) {
                                Ok(()) => (),
                                Err(scope) => return Err(scope),
                            }
                            // Each arm writes only its own rows. Outside the
                            // route, backward demand is observed only by the
                            // physical actors of the earlier source positions.
                            let differing = [
                                incoming[0] ^ left_incoming[0],
                                incoming[1] ^ left_incoming[1],
                                incoming[2] ^ left_incoming[2],
                                incoming[3] ^ left_incoming[3],
                            ];
                            if differing[0] | differing[1] | differing[2] | differing[3] != 0 {
                                let mut before = start;
                                while before > floor {
                                    before -= 1;
                                    let pair = self.events[before];
                                    if self.may_use_actor(pair.sender, &differing, path)
                                        || self.may_use_actor(pair.receiver, &differing, path)
                                    {
                                        return Err(scope);
                                    }
                                }
                            }
                            return Ok(());
                        }
                    }
                }
                Source::Roll(body, _) => source = body,
            }
        }
    }

    #[cfg(any(kani, all(test, hibana_repo_tests)))]
    const fn reference_close_dependencies(
        &self,
        source: &Source<'_>,
        start: usize,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        let mut event = start + source.event_count();
        while event > start {
            event -= 1;
            if needed[event] & 2 != 0 {
                needed[event] |= 1;
            }
            let mut side = 0;
            while side < 2 {
                if needed[event] & (1 << side) != 0 {
                    let actor = match self.side(event, side, path) {
                        Ok(actor) => actor,
                        Err(choice) => return Err(choice),
                    };
                    let mut prior = start;
                    while prior < event {
                        if source.before(prior - start, event - start) {
                            let mut previous_side = 0;
                            while previous_side < 2 {
                                let previous = match self.side(prior, previous_side, path) {
                                    Ok(actor) => actor,
                                    Err(choice) => return Err(choice),
                                };
                                if previous == actor {
                                    match Self::present(source, start, prior, path) {
                                        Ok(true) => needed[prior] |= 1 << previous_side,
                                        Ok(false) => (),
                                        Err(choice) => return Err(choice),
                                    }
                                }
                                previous_side += 1;
                            }
                        }
                        prior += 1;
                    }
                }
                side += 1;
            }
        }

        Ok(())
    }

    const fn selected_body(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
        mut owners: (Option<u8>, Option<u8>),
        (mut departure_floor, limit): (usize, usize),
    ) -> bool {
        // Once a partial path resolves a boundary owner to an actor, further
        // choices cannot change it. Do not rerun its whole-source query when
        // exploring an unrelated conditional departure or return.
        let scope = match self.run(
            body,
            &Context::from_source_slots(selections),
            &mut owners,
            (&mut departure_floor, limit),
        ) {
            Ok(result) => return result,
            Err(scope) => scope,
        };
        let slot = scope.split as usize;
        assert!(selections[slot].is_none());
        selections[slot] = Some(Arm::Left);
        let mut valid = self.selected_body(body, selections, owners, (departure_floor, limit));
        if valid {
            selections[slot] = Some(Arm::Right);
            valid = self.selected_body(body, selections, owners, (departure_floor, limit));
        }
        selections[slot] = None;
        valid
    }

    // The selected ancestors stay indexed throughout the source walk. Each
    // check can temporarily extend those selections and restores them on exit.
    const fn nested(
        &self,
        source: &Source<'_>,
        start: usize,
        selections: &mut [Option<Arm>; E],
        interval: (usize, usize),
        key_band: (usize, usize),
    ) -> Option<(usize, EndpointKey)> {
        if start >= interval.1 || start + source.event_count() <= interval.0 {
            return None;
        }
        match source {
            Source::Send(_) => None,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                match self.nested(left, start, selections, interval, key_band) {
                    None => self.nested(
                        right,
                        start + left.event_count(),
                        selections,
                        interval,
                        key_band,
                    ),
                    conflict => conflict,
                }
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                selections[split] = Some(Arm::Left);
                let mut conflict = self.nested(left, start, selections, interval, key_band);
                if conflict.is_none() {
                    selections[split] = Some(Arm::Right);
                    conflict = self.nested(right, split, selections, interval, key_band);
                }
                selections[split] = None;
                conflict
            }
            Source::Roll(inner, _) => {
                if start >= interval.0 {
                    let end = start + inner.event_count();
                    // Every later path used for this roll only refines these
                    // ancestors. A resolved owner remains the same under that
                    // refinement; unknowns still use the original query. The
                    // borrowed table is shared by all resources and guards in
                    // this roll, not copied during selected_body recursion.
                    // Most Roll/key-band pairs have no eligible resource.
                    // Eligibility is independent of this pure summary, so
                    // create the same value only at its first actual use.
                    let mut entry_owners = None;
                    // Collection already contains each complete resource key once.
                    // Reentry checks quantify over those keys, not every ordinary
                    // message followed by another search for its first transfer.
                    let mut index = key_band.0;
                    while index < self.query.symbols.len() {
                        let Some(symbol) = self.query.symbols[index] else {
                            panic!("collected reentry resource");
                        };
                        // Ownership validation equates both sides of this roll.
                        // A resource with no later transfer keeps that owner and
                        // has no departure for this reentry check to inspect.
                        if self.reentry_key(symbol, (start, end)) {
                            if entry_owners.is_none() {
                                entry_owners = Some(self.collect_entry_owners(
                                    (start, end),
                                    &Context::from_source_slots(selections),
                                ));
                            }
                            let body = Body {
                                source: inner,
                                start,
                                key: symbol.key,
                                entry_owners: match &entry_owners {
                                    Some(owners) => owners,
                                    None => unreachable!(),
                                },
                            };
                            if !self.selected_body(
                                &body,
                                selections,
                                (None, None),
                                (start, self.departure_limit(&body)),
                            ) {
                                return Some((start, symbol.key));
                            }
                            if source.roll_allows_empty()
                                && !self.nullable_selected_origins(&body, selections)
                            {
                                return Some((start, symbol.key));
                            }
                        }
                        // A next symbol outside the table terminates the band;
                        // the addition is bounded by the original table length.
                        index = if self.query.symbols.len() - index <= key_band.1 {
                            self.query.symbols.len()
                        } else {
                            index + key_band.1
                        };
                    }
                }
                self.nested(inner, start, selections, interval, key_band)
            }
        }
    }

    #[cfg(all(test, hibana_repo_tests))]
    const fn known_causal_path_unpruned(
        &self,
        (first, last): (usize, usize),
        (origin, receiver): (u8, Option<u8>),
        (target, sender): (u8, Option<u8>),
        path: &Context<'_>,
    ) -> bool {
        let mut witnesses = [u16::MAX; ACTOR_COUNT];
        witnesses[origin as usize] = first as u16;
        if let Some(receiver) = receiver {
            witnesses[receiver as usize] = first as u16;
        }
        let mut event = first + 1;
        while event < last {
            let pair = self.events[event];
            if let Ok(sender_actor) = pair.sender.resolve(self.decisions, path) {
                let prior = witnesses[sender_actor as usize];
                if prior != u16::MAX && self.before(prior as usize, event) {
                    match self.excluded_until(self.event_scopes[event].0, event, path) {
                        Ok(Some(end)) => {
                            event = end;
                            continue;
                        }
                        Err(scope) => {
                            event = scope.stop as usize;
                            continue;
                        }
                        Ok(None) => (),
                    }
                    if let Ok(receiver) = pair.receiver.resolve(self.decisions, path) {
                        if (receiver == target
                            || matches!(sender, Some(actor) if actor == receiver))
                            && self.before(event, last)
                        {
                            return true;
                        }
                        // An already witnessed point remains valid. Keeping one
                        // per actor is sufficient for this positive search.
                        if witnesses[receiver as usize] == u16::MAX {
                            witnesses[receiver as usize] = event as u16;
                        }
                    }
                }
            }
            event += 1;
        }
        false
    }
}

// cfg(hibana_profile)-only diagnostic. Append to ownership/actors/reentry.rs.
// The original conflict walk and both acceptance predicates stay unchanged.
#[cfg(hibana_profile)]
pub(super) fn inspect<const S: usize, const E: usize, const D: usize>(
    source: &Source<'_>,
    image: &ActorImage<E, D>,
    facts: &Scratch<S, E>,
) -> Option<crate::g::profiling::ReentryInspection> {
    with_source_capacity!(source.event_count(), |WORK| {
        let checker = Checker::<WORK>::validated(source, image, facts);
        let (start, key) = checker.conflict_in((0, source.event_count()))?;
        checker.inspect_rejected_body(source, 0, (start, key), &mut [None; WORK])
    })
}

#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn inspect_rejected_body(
        &self,
        source: &Source<'_>,
        start: usize,
        rejected: (usize, EndpointKey),
        selections: &mut [Option<Arm>; E],
    ) -> Option<crate::g::profiling::ReentryInspection> {
        if rejected.0 < start || rejected.0 >= start + source.event_count() {
            return None;
        }
        match source {
            Source::Send(_) => None,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => self
                .inspect_rejected_body(left, start, rejected, selections)
                .or_else(|| {
                    self.inspect_rejected_body(
                        right,
                        start + left.event_count(),
                        rejected,
                        selections,
                    )
                }),
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                selections[split] = Some(Arm::Left);
                let mut found = self.inspect_rejected_body(left, start, rejected, selections);
                if found.is_none() {
                    selections[split] = Some(Arm::Right);
                    found = self.inspect_rejected_body(right, split, rejected, selections);
                }
                selections[split] = None;
                found
            }
            Source::Roll(inner, _) => {
                if start != rejected.0 {
                    return self.inspect_rejected_body(inner, start, rejected, selections);
                }
                let is_queried_key = self.query.symbols.iter().flatten().any(|symbol| {
                    symbol.key.same(rejected.1)
                        && self.reentry_key(*symbol, (start, start + inner.event_count()))
                });
                if !is_queried_key {
                    return self.inspect_rejected_body(inner, start, rejected, selections);
                }
                let entry_owners = self.collect_entry_owners(
                    (start, start + inner.event_count()),
                    &Context::from_source_slots(selections),
                );
                let body = Body {
                    source: inner,
                    start,
                    key: rejected.1,
                    entry_owners: &entry_owners,
                };
                let owner = self
                    .entry_owner(&body, rejected.1, &Context::from_source_slots(selections))
                    .ok();
                let ordinary_reentry = self.selected_body(
                    &body,
                    selections,
                    (None, None),
                    (start, self.departure_limit(&body)),
                );
                let nullable_origins = !source.roll_allows_empty()
                    || self.nullable_selected_origins(&body, selections);
                if ordinary_reentry && nullable_origins {
                    return self.inspect_rejected_body(inner, start, rejected, selections);
                }
                Some(crate::g::profiling::ReentryInspection {
                    start,
                    end: start + inner.event_count(),
                    component: rejected.1.component,
                    resource: rejected.1.role,
                    entry_owner: owner,
                    nullable: source.roll_allows_empty(),
                    ordinary_reentry,
                    nullable_origins,
                    controlled: self
                        .inspect_controlled(&body, &Context::from_source_slots(selections)),
                })
            }
        }
    }
}

// Read-only cfg measurement; delegates to the original interval function.
#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_one_reentry_interval(index: usize, count: usize) -> bool {
        assert!(count != 0 && index < count);
        Self::reentry_interval(index, count)
    }
}

// Measurement-only traversal mirrors nested's source walk. Every per-key
// predicate below is the original selected_body/nullable_selected_origins.
// Compare the resulting bool against the original interval before recording.
#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_key_cost(
        index: usize,
        count: usize,
        observe: &mut dyn FnMut(crate::g::profiling::ReentryKeyCost),
    ) -> bool {
        assert!(count != 0 && index < count);
        let measured = match &Self::REENTRY_CHECKER {
            Some(checker) => {
                let width = checker.root.event_count().div_ceil(count);
                checker
                    .profile_nested_key_cost(
                        checker.root,
                        0,
                        &mut [None; CAPACITY],
                        (index * width, (index + 1) * width),
                        observe,
                    )
                    .is_none()
            }
            None => true,
        };
        assert_eq!(measured, Self::reentry_interval(index, count));
        measured
    }
}

#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn profile_nested_key_cost(
        &self,
        source: &Source<'_>,
        start: usize,
        selections: &mut [Option<Arm>; E],
        interval: (usize, usize),
        observe: &mut dyn FnMut(crate::g::profiling::ReentryKeyCost),
    ) -> Option<(usize, EndpointKey)> {
        use crate::g::profiling::{ReentryKeyCost, ReentryKeyPhase};
        if start >= interval.1 || start + source.event_count() <= interval.0 {
            return None;
        }
        match source {
            Source::Send(_) => None,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                match self.profile_nested_key_cost(left, start, selections, interval, observe) {
                    None => self.profile_nested_key_cost(
                        right,
                        start + left.event_count(),
                        selections,
                        interval,
                        observe,
                    ),
                    conflict => conflict,
                }
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                selections[split] = Some(Arm::Left);
                let mut conflict =
                    self.profile_nested_key_cost(left, start, selections, interval, observe);
                if conflict.is_none() {
                    selections[split] = Some(Arm::Right);
                    conflict =
                        self.profile_nested_key_cost(right, split, selections, interval, observe);
                }
                selections[split] = None;
                conflict
            }
            Source::Roll(inner, _) => {
                if start >= interval.0 {
                    let end = start + inner.event_count();
                    let entry_owners = self.collect_entry_owners(
                        (start, end),
                        &Context::from_source_slots(selections),
                    );
                    let mut index = 0;
                    while index < self.query.symbols.len() {
                        let Some(symbol) = self.query.symbols[index] else {
                            panic!("collected reentry resource");
                        };
                        if self.reentry_key(symbol, (start, end)) {
                            let body = Body {
                                source: inner,
                                start,
                                key: symbol.key,
                                entry_owners: &entry_owners,
                            };
                            let mut record = ReentryKeyCost {
                                start,
                                end,
                                component: symbol.key.component,
                                role: symbol.key.role,
                                phase: ReentryKeyPhase::OrdinaryBegin,
                                accepted: None,
                            };
                            observe(record);
                            let ordinary = self.selected_body(
                                &body,
                                selections,
                                (None, None),
                                (start, self.departure_limit(&body)),
                            );
                            record.phase = ReentryKeyPhase::OrdinaryEnd;
                            record.accepted = Some(ordinary);
                            observe(record);
                            if !ordinary {
                                return Some((start, symbol.key));
                            }
                            if source.roll_allows_empty() {
                                let nullable = self.nullable_selected_origins(&body, selections);
                                record.phase = ReentryKeyPhase::NullableEnd;
                                record.accepted = Some(nullable);
                                observe(record);
                                if !nullable {
                                    return Some((start, symbol.key));
                                }
                            }
                        }
                        index += 1;
                    }
                }
                self.profile_nested_key_cost(inner, start, selections, interval, observe)
            }
        }
    }
}

// Read-only traversal; original predicates and interval outcome stay checked.
#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_nullable_origin_cost(
        index: usize,
        count: usize,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
        assert!(count != 0 && index < count);
        let measured = match &Self::REENTRY_CHECKER {
            Some(checker) => {
                let width = checker.root.event_count().div_ceil(count);
                checker
                    .profile_nested_origins(
                        checker.root,
                        0,
                        &mut [None; CAPACITY],
                        (index * width, (index + 1) * width),
                        observe,
                    )
                    .is_none()
            }
            None => true,
        };
        assert_eq!(measured, Self::reentry_interval(index, count));
        measured
    }
}

#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn profile_nested_origins(
        &self,
        source: &Source<'_>,
        start: usize,
        selections: &mut [Option<Arm>; E],
        interval: (usize, usize),
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Option<(usize, EndpointKey)> {
        if start >= interval.1 || start + source.event_count() <= interval.0 {
            return None;
        }
        match source {
            Source::Send(_) => None,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                match self.profile_nested_origins(left, start, selections, interval, observe) {
                    None => self.profile_nested_origins(
                        right,
                        start + left.event_count(),
                        selections,
                        interval,
                        observe,
                    ),
                    conflict => conflict,
                }
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                selections[split] = Some(Arm::Left);
                let mut conflict =
                    self.profile_nested_origins(left, start, selections, interval, observe);
                if conflict.is_none() {
                    selections[split] = Some(Arm::Right);
                    conflict =
                        self.profile_nested_origins(right, split, selections, interval, observe);
                }
                selections[split] = None;
                conflict
            }
            Source::Roll(inner, _) => {
                if start >= interval.0 {
                    let end = start + inner.event_count();
                    let entry_owners = self.collect_entry_owners(
                        (start, end),
                        &Context::from_source_slots(selections),
                    );
                    let mut index = 0;
                    while index < self.query.symbols.len() {
                        let Some(symbol) = self.query.symbols[index] else {
                            panic!("collected reentry resource");
                        };
                        if self.reentry_key(symbol, (start, end)) {
                            let body = Body {
                                source: inner,
                                start,
                                key: symbol.key,
                                entry_owners: &entry_owners,
                            };
                            if !self.selected_body(
                                &body,
                                selections,
                                (None, None),
                                (start, self.departure_limit(&body)),
                            ) {
                                return Some((start, symbol.key));
                            }
                            if source.roll_allows_empty()
                                && !self.profile_nullable_origins(&body, selections, observe)
                            {
                                return Some((start, symbol.key));
                            }
                        }
                        index += 1;
                    }
                }
                self.profile_nested_origins(inner, start, selections, interval, observe)
            }
        }
    }
}

// Original traversal retained only for exact compiler comparisons.
#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
impl<const E: usize> Checker<'_, E> {
    fn original_nested(
        &self,
        source: &Source<'_>,
        start: usize,
        selections: &mut [Option<Arm>; E],
        interval: (usize, usize),
    ) -> Option<(usize, EndpointKey)> {
        if start >= interval.1 || start + source.event_count() <= interval.0 {
            return None;
        }
        match source {
            Source::Send(_) => None,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                match self.original_nested(left, start, selections, interval) {
                    None => self.original_nested(
                        right,
                        start + left.event_count(),
                        selections,
                        interval,
                    ),
                    conflict => conflict,
                }
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                selections[split] = Some(Arm::Left);
                let mut conflict = self.original_nested(left, start, selections, interval);
                if conflict.is_none() {
                    selections[split] = Some(Arm::Right);
                    conflict = self.original_nested(right, split, selections, interval);
                }
                selections[split] = None;
                conflict
            }
            Source::Roll(inner, _) => {
                if start >= interval.0 {
                    let end = start + inner.event_count();
                    // Every later path used for this roll only refines these
                    // ancestors. A resolved owner remains the same under that
                    // refinement; unknowns still use the original query. The
                    // borrowed table is shared by all resources and guards in
                    // this roll, not copied during selected_body recursion.
                    let entry_owners = self.collect_entry_owners(
                        (start, end),
                        &Context::from_source_slots(selections),
                    );
                    // Collection already contains each complete resource key once.
                    // Reentry checks quantify over those keys, not every ordinary
                    // message followed by another search for its first transfer.
                    let mut index = 0;
                    while index < self.query.symbols.len() {
                        let Some(symbol) = self.query.symbols[index] else {
                            panic!("collected reentry resource");
                        };
                        // Ownership validation equates both sides of this roll.
                        // A resource with no later transfer keeps that owner and
                        // has no departure for this reentry check to inspect.
                        if self.reentry_key(symbol, (start, end)) {
                            let body = Body {
                                source: inner,
                                start,
                                key: symbol.key,
                                entry_owners: &entry_owners,
                            };
                            if !self.selected_body(
                                &body,
                                selections,
                                (None, None),
                                (start, self.departure_limit(&body)),
                            ) {
                                return Some((start, symbol.key));
                            }
                            if source.roll_allows_empty()
                                && !self.nullable_selected_origins(&body, selections)
                            {
                                return Some((start, symbol.key));
                            }
                        }
                        index += 1;
                    }
                }
                self.original_nested(inner, start, selections, interval)
            }
        }
    }
}
// Read-only exact comparison, absent from ordinary compilation.
#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
#[derive(Debug)]
struct PartitionComparison {
    symbols: usize,
    original: Option<(usize, EndpointKey)>,
    #[cfg(hibana_profile)]
    intervals: [bool; 16],
    partitions: [Option<(usize, EndpointKey)>; 16],
}

#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
impl<const E: usize> Checker<'_, E> {
    fn compare_key_partitions(&self) -> PartitionComparison {
        let all = (0, self.root.event_count());
        let mut path = [None; E];
        let original = self.original_nested(self.root, 0, &mut path, all);
        assert_eq!(path, [None; E], "original diagnostic path not restored");
        assert_eq!(
            self.conflict_in(all),
            original,
            "first original diagnostic changed"
        );
        let diagnostic = self.nested(self.root, 0, &mut path, all, (0, 1));
        assert_eq!(diagnostic, original);
        assert_eq!(path, [None; E], "new diagnostic path not restored");

        let mut intervals = [false; 16];
        let mut partitions = [None; 16];
        let width = all.1.div_ceil(16);
        for part in 0..16 {
            let interval = (part * width, (part + 1) * width);
            let old = self.original_nested(self.root, 0, &mut path, interval);
            assert_eq!(path, [None; E], "original interval path not restored");
            assert_eq!(self.conflict_in(interval), old);
            intervals[part] = old.is_none();
            partitions[part] = self.nested(self.root, 0, &mut path, all, (part, 16));
            assert_eq!(path, [None; E], "partition path not restored");
            assert_eq!(self.conflict_by_key(part, 16), partitions[part]);
            if let Some((_, key)) = partitions[part] {
                let index = self
                    .query
                    .symbols
                    .iter()
                    .position(|symbol| matches!(symbol, Some(symbol) if symbol.key == key))
                    .expect("partition returned an uncollected full key");
                assert_eq!(index % 16, part);
            }
        }
        assert_eq!(
            intervals.iter().all(|accepted| *accepted),
            original.is_none()
        );
        assert_eq!(partitions.iter().all(Option::is_none), original.is_none());
        PartitionComparison {
            symbols: self.query.symbols.len(),
            original,
            #[cfg(hibana_profile)]
            intervals,
            partitions,
        }
    }
}

#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_key_partitions() -> crate::g::profiling::ReentryKeyPartitions
    {
        assert_eq!(Self::REENTRY_PARTITIONS, 16);
        let comparison = match &Self::REENTRY_CHECKER {
            Some(checker) => checker.compare_key_partitions(),
            None => PartitionComparison {
                symbols: 0,
                original: None,
                intervals: [true; 16],
                partitions: [None; 16],
            },
        };
        let display = |(start, key): (usize, EndpointKey)| (start, key.component, key.role);
        crate::g::profiling::ReentryKeyPartitions {
            symbols: comparison.symbols,
            original: comparison.original.map(display),
            original_intervals: comparison.intervals,
            partitions: comparison.partitions.map(|part| part.map(display)),
        }
    }
}
#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_nonrepeating_index()
    -> crate::g::profiling::NonrepeatingIndex {
        match &Self::REENTRY_CHECKER {
            Some(checker) => checker.compare_nonrepeating_index(),
            None => crate::g::profiling::NonrepeatingIndex::default(),
        }
    }
}
// Exact original loop, kept independent of the new early exit.
#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
impl<const E: usize> Checker<'_, E> {
    const fn original_before(&self, first: usize, second: usize) -> bool {
        if first >= second {
            return false;
        }
        let mut split = self.event_scopes[first].1;
        while split != 0 {
            let (scope, _, parent) = self.scopes[split as usize];
            if split as usize <= second && second < scope.stop as usize {
                return false;
            }
            split = parent;
        }
        true
    }
}
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn counted_before(&self, first: usize, second: usize, early: bool) -> (bool, usize, bool) {
        if first >= second {
            return (false, 0, false);
        }
        let mut reads = 0;
        let mut split = self.event_scopes[first].1;
        while split != 0 {
            if early && second < split as usize {
                return (true, reads, true);
            }
            let (scope, _, parent) = self.scopes[split as usize];
            reads += 1;
            assert!(reads <= E, "source exclusion chain did not terminate");
            if split as usize <= second && second < scope.stop as usize {
                return (false, reads, false);
            }
            split = parent;
        }
        (true, reads, false)
    }

    fn compare_before_pair(
        &self,
        first: usize,
        second: usize,
        totals: &mut crate::g::profiling::BeforeAncestors,
    ) {
        let original = self.original_before(first, second);
        let (old, old_reads, _) = self.counted_before(first, second, false);
        let (new, new_reads, early) = self.counted_before(first, second, true);
        assert_eq!(old, original, "counted original at ({first},{second})");
        assert_eq!(new, original, "counted early at ({first},{second})");
        assert_eq!(
            self.before(first, second),
            original,
            "production at ({first},{second})"
        );
        assert!(new_reads <= old_reads);
        totals.queried_pairs += 1;
        totals.original_scope_reads += old_reads;
        totals.early_scope_reads += new_reads;
        totals.early_successes += usize::from(early);
        totals.bound_rejections += usize::from(first >= second);
        totals.longest_chain = totals.longest_chain.max(old_reads);
    }

    fn compare_before_ancestors(&self) -> crate::g::profiling::BeforeAncestors {
        let mut totals = crate::g::profiling::BeforeAncestors {
            source_rows: self.events.len(),
            ..Default::default()
        };
        for split in 1..E {
            let (scope, _, parent) = self.scopes[split];
            if scope.stop != 0 {
                assert_eq!(scope.split as usize, split);
                assert!(split < scope.stop as usize);
                assert!(scope.stop as usize <= self.events.len());
            }
            if parent != 0 {
                assert!(split < parent as usize);
                assert!((parent as usize) < self.events.len());
                totals.nonzero_parent_links += 1;
            }
        }
        // Every real ordinal pair, plus invalid targets that the old loop
        // accepts as pure order queries without indexing the target.
        for first in 0..self.events.len() {
            for second in (0..self.events.len()).chain([self.events.len(), E, usize::MAX]) {
                self.compare_before_pair(first, second, &mut totals);
            }
        }
        // First/second guard refusal never dereferences an invalid first row.
        for (first, second) in [
            (self.events.len(), self.events.len()),
            (E, E),
            (usize::MAX, usize::MAX),
            (usize::MAX, 0),
        ] {
            self.compare_before_pair(first, second, &mut totals);
        }
        // Capacity padding keeps the original zero-link behavior too.
        for first in [self.events.len(), E.saturating_sub(1)] {
            if first < E {
                self.compare_before_pair(first, usize::MAX, &mut totals);
            }
        }
        totals
    }
}

#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_before_ancestors() -> crate::g::profiling::BeforeAncestors {
        match &Self::REENTRY_CHECKER {
            Some(checker) => checker.compare_before_ancestors(),
            None => crate::g::profiling::BeforeAncestors::default(),
        }
    }
}

// Literal old loop, retained independently for exact query/boundary comparison.
#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
impl<const E: usize> Checker<'_, E> {
    const fn original_first_receiver_candidate(&self, receiver: u8, begin: usize) -> usize {
        if self.constant_actor_count.is_none() {
            return begin;
        }
        let mut event = self.first_receiver[receiver as usize] as usize;
        while event < begin {
            event = self.next_receiver[event] as usize;
        }
        event
    }
}

#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn compare_receiver_candidates(&self) -> crate::g::profiling::ReceiverCandidates {
        let mut totals = crate::g::profiling::ReceiverCandidates {
            source_rows: self.events.len(),
            conditional: self.constant_actor_count.is_none(),
            ..Default::default()
        };
        assert!(self.events.len() <= u16::MAX as usize);
        for receiver in 0..=u8::MAX {
            for begin in (0..=self.events.len()).chain(
                [self.events.len() + 1, E, u16::MAX as usize]
                    .into_iter()
                    .filter(|begin| *begin <= u16::MAX as usize),
            ) {
                let old = self.original_first_receiver_candidate(receiver, begin);
                let actual = self.first_receiver_candidate(receiver, begin);
                assert_eq!(actual, old, "receiver={receiver} begin={begin}");
                totals.queries += 1;
                totals.exact_begin += usize::from(actual == begin);
                totals.absent += usize::from(actual == u16::MAX as usize);
                if begin > self.events.len() {
                    totals.supplemental_bounds += 1;
                }
            }
            if self.constant_actor_count.is_none() {
                assert_eq!(
                    self.first_receiver_candidate(receiver, usize::MAX),
                    usize::MAX
                );
                assert_eq!(
                    self.original_first_receiver_candidate(receiver, usize::MAX),
                    usize::MAX
                );
                totals.queries += 1;
                totals.supplemental_bounds += 1;
            }
        }
        totals
    }
}

#[cfg(hibana_profile)]
impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_receiver_candidates()
    -> crate::g::profiling::ReceiverCandidates {
        match &Self::REENTRY_CHECKER {
            Some(checker) => checker.compare_receiver_candidates(),
            None => crate::g::profiling::ReceiverCandidates::default(),
        }
    }
}

// cfg-only comprehensive count replay; normal code is byte-preserved.
#[cfg(hibana_profile)]
#[path = "reentry/full_cost141.rs"]
mod full_cost141;
