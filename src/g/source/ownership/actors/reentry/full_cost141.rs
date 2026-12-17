// Generated counted copies are appended to this cfg-only module. They borrow
// the one original immutable Checker and own only observation counters.
use super::*;
use crate::g::profiling::{ReentryCostDomain as Domain, ReentryFullCostEvent as Event};
use core::cell::{Cell, RefCell};

const G_RECEIPT: u8 = 1;
const G_RETURN: u8 = 2;
const R_RECEIPT: u8 = 4;
const R_RETURN: u8 = 8;

fn outcome(result: Result<bool, Scope>) -> Result<bool, (u16, u16, u16)> {
    result.map_err(|scope| (scope.start, scope.split, scope.stop))
}
fn conflict(result: Option<(usize, EndpointKey)>) -> Option<(usize, u16, u8)> {
    result.map(|(at, key)| (at, key.component, key.role))
}
fn owners_equal(left: &EntryOwners, right: &EntryOwners) {
    for (left, right) in left.roles.iter().zip(&right.roles) {
        assert_eq!(
            left.map(|v| (v.component, v.actor)),
            right.map(|v| (v.component, v.actor))
        );
    }
}

struct Counted<'c, 'a, 'o, const E: usize> {
    original: &'c Checker<'a, E>,
    domain: Domain,
    phase: &'static str,
    counters: [Cell<u64>; METRIC_COUNT],
    observer: RefCell<&'o mut dyn FnMut(Event)>,
    next_path: Cell<usize>,
    active_path: Cell<usize>,
}

impl<'a, const E: usize> core::ops::Deref for Counted<'_, 'a, '_, E> {
    type Target = Checker<'a, E>;
    fn deref(&self) -> &Self::Target {
        self.original
    }
}

impl<const E: usize> Counted<'_, '_, '_, E> {
    fn bump(&self, index: usize) {
        self.counters[index].set(self.counters[index].get() + 1);
    }
    fn open_path(&self, kind: &'static str, selections: &[Option<Arm>; E]) {
        let path = self.next_path.get();
        self.next_path.set(path + 1);
        self.active_path.set(path);
        let mut emit = self.observer.borrow_mut();
        emit(Event::Path {
            domain: self.domain,
            path,
            kind,
        });
        for (slot, arm) in selections.iter().enumerate() {
            if let Some(arm) = arm {
                emit(Event::Selection {
                    domain: self.domain,
                    path,
                    slot,
                    left: matches!(arm, Arm::Left),
                });
            }
        }
    }
    fn report_result(&self, kind: &'static str, result: Result<bool, Scope>) {
        (self.observer.borrow_mut())(Event::Outcome {
            domain: self.domain,
            path: self.active_path.get(),
            kind,
            result: outcome(result),
        });
    }
    fn finish(&self) {
        let mut emit = self.observer.borrow_mut();
        for (name, count) in METRIC_NAMES.iter().zip(&self.counters) {
            let value = count.get();
            if value != 0 {
                emit(Event::Count {
                    domain: self.domain,
                    phase: self.phase,
                    name,
                    value,
                });
            }
        }
    }
}

impl<const E: usize> Checker<'_, E> {
    fn full_cost_nested(
        &self,
        source: &Source<'_>,
        start: usize,
        selections: &mut [Option<Arm>; E],
        band: usize,
        nodes: &mut usize,
        emit: &mut dyn FnMut(Event),
    ) -> Option<(usize, EndpointKey)> {
        *nodes += 1;
        match source {
            Source::Send(_) => None,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                match self.full_cost_nested(left, start, selections, band, nodes, emit) {
                    None => self.full_cost_nested(
                        right,
                        start + left.event_count(),
                        selections,
                        band,
                        nodes,
                        emit,
                    ),
                    conflict => conflict,
                }
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                selections[split] = Some(Arm::Left);
                let mut result = self.full_cost_nested(left, start, selections, band, nodes, emit);
                if result.is_none() {
                    selections[split] = Some(Arm::Right);
                    result = self.full_cost_nested(right, split, selections, band, nodes, emit);
                }
                selections[split] = None;
                result
            }
            Source::Roll(inner, _) => {
                let end = start + inner.event_count();
                let mut domain = Domain {
                    band,
                    range: (start, end),
                    key: None,
                    symbol: usize::MAX,
                };
                let before = *selections;
                emit(Event::Begin {
                    domain,
                    phase: "owners_direct",
                });
                let owners = self
                    .collect_entry_owners((start, end), &Context::from_source_slots(selections));
                emit(Event::End {
                    domain,
                    phase: "owners_direct",
                    result: None,
                });
                {
                    let counted = Counted {
                        original: self,
                        domain,
                        phase: "owners_counted",
                        counters: [const { Cell::new(0) }; METRIC_COUNT],
                        observer: RefCell::new(&mut *emit),
                        next_path: Cell::new(0),
                        active_path: Cell::new(0),
                    };
                    let shadow = counted.collect_entry_owners(
                        (start, end),
                        &Context::from_source_slots(selections),
                    );
                    owners_equal(&owners, &shadow);
                    counted.finish();
                }
                assert_eq!(*selections, before);
                let mut index = band;
                while index < self.query.symbols.len() {
                    let symbol = self.query.symbols[index].expect("original collected symbol");
                    domain.key = Some((symbol.key.component, symbol.key.role));
                    domain.symbol = index;
                    emit(Event::Begin {
                        domain,
                        phase: "eligibility_direct",
                    });
                    let eligible = self.reentry_key(symbol, (start, end));
                    emit(Event::End {
                        domain,
                        phase: "eligibility_direct",
                        result: None,
                    });
                    emit(Event::Count {
                        domain,
                        phase: "eligibility",
                        name: if eligible { "eligible" } else { "ineligible" },
                        value: 1,
                    });
                    if eligible {
                        let body = Body {
                            source: inner,
                            start,
                            key: symbol.key,
                            entry_owners: &owners,
                        };
                        emit(Event::Begin {
                            domain,
                            phase: "ordinary_direct",
                        });
                        let ordinary = self.selected_body(
                            &body,
                            selections,
                            (None, None),
                            (start, self.departure_limit(&body)),
                        );
                        emit(Event::End {
                            domain,
                            phase: "ordinary_direct",
                            result: if ordinary {
                                None
                            } else {
                                Some((start, symbol.key.component, symbol.key.role))
                            },
                        });
                        assert_eq!(*selections, before);
                        {
                            let counted = Counted {
                                original: self,
                                domain,
                                phase: "ordinary_counted",
                                counters: [const { Cell::new(0) }; METRIC_COUNT],
                                observer: RefCell::new(&mut *emit),
                                next_path: Cell::new(0),
                                active_path: Cell::new(0),
                            };
                            let shadow = counted.selected_body(
                                &body,
                                selections,
                                (None, None),
                                (start, counted.departure_limit(&body)),
                            );
                            assert_eq!(shadow, ordinary);
                            assert_eq!(*selections, before);
                            counted.finish();
                        }
                        if !ordinary {
                            return Some((start, symbol.key));
                        }
                        if source.roll_allows_empty() {
                            emit(Event::Begin {
                                domain,
                                phase: "nullable_direct",
                            });
                            let nullable = self.nullable_selected_origins(&body, selections);
                            emit(Event::End {
                                domain,
                                phase: "nullable_direct",
                                result: if nullable {
                                    None
                                } else {
                                    Some((start, symbol.key.component, symbol.key.role))
                                },
                            });
                            assert_eq!(*selections, before);
                            {
                                let counted = Counted {
                                    original: self,
                                    domain,
                                    phase: "nullable_counted",
                                    counters: [const { Cell::new(0) }; METRIC_COUNT],
                                    observer: RefCell::new(&mut *emit),
                                    next_path: Cell::new(0),
                                    active_path: Cell::new(0),
                                };
                                let shadow = counted.nullable_selected_origins(&body, selections);
                                assert_eq!(shadow, nullable);
                                assert_eq!(*selections, before);
                                counted.finish();
                            }
                            if !nullable {
                                return Some((start, symbol.key));
                            }
                        }
                    }
                    index = if self.query.symbols.len() - index <= 16 {
                        self.query.symbols.len()
                    } else {
                        index + 16
                    };
                }
                self.full_cost_nested(inner, start, selections, band, nodes, emit)
            }
        }
    }
}

impl<Steps: ProgramShape, const CAPACITY: usize> SourceActors<Steps, CAPACITY> {
    pub(in crate::g::source) fn profile_full_cost(emit: &mut dyn FnMut(Event)) -> bool {
        let Some(checker) = &Self::REENTRY_CHECKER else {
            return true;
        };
        emit(Event::Metadata {
            capacity: CAPACITY,
            events: checker.root.event_count(),
            symbols: checker.query.symbols.len(),
        });
        assert_eq!(Self::REENTRY_PARTITIONS, 16);
        let mut outcomes = [None; 16];
        for band in 0..16 {
            for index in (band..checker.query.symbols.len()).step_by(16) {
                let symbol = checker.query.symbols[index].expect("original symbol");
                emit(Event::Symbol {
                    band,
                    index,
                    key: (symbol.key.component, symbol.key.role),
                    delegated: matches!(symbol.kind, EndpointKind::Delegated),
                });
            }
            let domain = Domain {
                band,
                range: (0, checker.root.event_count()),
                key: None,
                symbol: usize::MAX,
            };
            emit(Event::Begin {
                domain,
                phase: "band_direct",
            });
            outcomes[band] = checker.conflict_by_key(band, 16);
            emit(Event::End {
                domain,
                phase: "band_direct",
                result: conflict(outcomes[band]),
            });
        }
        for band in 0..16 {
            let domain = Domain {
                band,
                range: (0, checker.root.event_count()),
                key: None,
                symbol: usize::MAX,
            };
            let mut selections = [None; CAPACITY];
            let mut nodes = 0;
            emit(Event::Begin {
                domain,
                phase: "band_observation",
            });
            let observed =
                checker.full_cost_nested(checker.root, 0, &mut selections, band, &mut nodes, emit);
            emit(Event::End {
                domain,
                phase: "band_observation",
                result: conflict(observed),
            });
            assert_eq!(
                observed, outcomes[band],
                "whole band result or first tuple changed"
            );
            assert_eq!(selections, [None; CAPACITY], "band path not restored");
            emit(Event::Count {
                domain,
                phase: "traversal",
                name: "nodes",
                value: nodes as u64,
            });
            emit(Event::Count {
                domain,
                phase: "traversal",
                name: "production_selection_array_initializations",
                value: 1,
            });
        }
        let original = checker.conflict_in((0, checker.root.event_count()));
        assert_eq!(original.is_none(), outcomes.iter().all(Option::is_none));
        original.is_none()
    }
}

const METRIC_COUNT: usize = 113;
const METRIC_NAMES: [&str; METRIC_COUNT] = [
    "calls.first_receiver_candidate",
    "calls.next_receiver_candidate",
    "calls.first_role_use",
    "calls.uses_in",
    "calls.uses_before_return",
    "calls.transfers_from",
    "calls.first_role_transfer",
    "calls.before",
    "calls.present_at",
    "calls.excluded_until",
    "calls.message_at",
    "calls.may_use_actor",
    "calls.owner",
    "calls.entry_owner",
    "entry_owner.cache_hit",
    "entry_owner.cache_miss",
    "calls.reentry_key",
    "scratch.collect_entry_owners.owners=EntryOwners::EMPTY",
    "calls.collect_entry_owners",
    "prefetch.delegated_owner",
    "calls.side",
    "calls.run",
    "calls.departure_limit",
    "calls.transfer",
    "scratch.temporary_departures.needed=[0; E]",
    "scratch.temporary_departures.returning=[0; E]",
    "scratch.temporary_departures.temporary=[0; ACTOR_WORDS]",
    "calls.temporary_departures",
    "calls.return_window",
    "calls.outgoing_resource_used_between",
    "calls.return_after",
    "calls.return_from",
    "scratch.causally_before.needed=[0; E]",
    "scratch.causally_before.temporary=[0; ACTOR_WORDS]",
    "calls.causally_before",
    "scratch.known_causal_path.witnesses=[u16::MAX; ACTOR_COUNT]",
    "calls.known_causal_path",
    "calls.guarded_excursion",
    "calls.guard_covers_departure",
    "calls.guarded_departures",
    "calls.known_prefix_owner",
    "calls.possible_guard_return",
    "calls.known_guard_relay",
    "calls.permanent_causal_guard",
    "calls.structural_guarded_departures",
    "calls.common_permission_prefix",
    "scratch.origins.temporary=[0; ACTOR_WORDS]",
    "scratch.origins.needed=[0u8; E]",
    "scratch.origins.actors=[0u16; E]",
    "scratch.origins.parents=ACTOR_ROOTS",
    "scratch.origins.connected=[false; ACTOR_COUNT]",
    "calls.origins",
    "calls.origins_graph",
    "scratch.permitted_origins.temporary=[0; ACTOR_WORDS]",
    "calls.permitted_origins",
    "calls.permission_event",
    "calls.permission_prefix",
    "calls.close_dependencies",
    "scratch.close_dependencies_after.temporary=[0; ACTOR_WORDS]",
    "calls.close_dependencies_after",
    "calls.dependency_event",
    "calls.dependency_prefix",
    "calls.selected_body",
    "calls.raw_transfer",
    "calls.restoration_actors_fixed",
    "calls.restoration_group",
    "calls.restoration_opposite_arms",
    "calls.restoration_return",
    "calls.dose_return_precedes_departures",
    "calls.nested_resource_receipt",
    "scratch.complete_restoration_catalogue.catalogue=[0u8; E]",
    "calls.complete_restoration_catalogue",
    "calls.carrier_moves_in_body",
    "calls.custody_guarded_origin",
    "calls.nullable_owner_chain",
    "scratch.nullable_origins_on_path.parents=[u16::MAX; E]",
    "calls.nullable_origins_on_path",
    "scratch.nullable_selected_origins.temporary=[None; E]",
    "calls.nullable_selected_origins",
    "calls.nullable_origins_with_queries",
    "calls.controlled_actors",
    "calls.controlled_event_nonrepeating",
    "calls.controlled_required",
    "calls.controlled_head",
    "calls.controlled_cached_head",
    "memo.heads.hit",
    "memo.heads.miss",
    "calls.controlled_prefix",
    "calls.controlled_cached_prefix",
    "memo.prefixes.hit",
    "memo.prefixes.miss",
    "memo.prefixes.outside_capacity",
    "calls.controlled_hard_edge",
    "calls.controlled_coordinator",
    "scratch.controlled_origin.known=[usize::MAX; 256]",
    "calls.controlled_origin",
    "calls.controlled_cached_origin",
    "memo.origins.hit",
    "memo.origins.miss",
    "calls.controlled_present",
    "memo.presence.hit",
    "memo.presence.miss",
    "scratch.controlled_sink.known=[usize::MAX; 256]",
    "calls.controlled_sink",
    "scratch.controlled_catalogue.presence=[None; E]",
    "scratch.controlled_catalogue.sinks=[false; E]",
    "calls.controlled_catalogue",
    "calls.controlled_no_restore",
    "calls.controlled_head_retirement",
    "calls.controlled_heads_before",
    "calls.controlled_seal_for",
    "calls.nullable_controlled_receipts",
    "observation_only.three_memo_array_copies",
];
const fn same_nullable_context(
    source: &Source<'_>,
    start: usize,
    before: usize,
    after: usize,
) -> bool {
    let stop = start + source.event_count();
    if before < start || before >= stop {
        return true;
    }
    match source {
        Source::Send(_) => true,
        Source::Roll(inner, _) => {
            if source.roll_allows_empty() && (after < start || after >= stop) {
                return false;
            }
            same_nullable_context(inner, start, before, after)
        }
        Source::Seq(left, right, _)
        | Source::Par(left, right, _)
        | Source::Route { left, right, .. } => {
            same_nullable_context(left, start, before, after)
                && same_nullable_context(right, start + left.event_count(), before, after)
        }
    }
}

impl<const E: usize> Counted<'_, '_, '_, E> {
    fn first_receiver_candidate(&self, receiver: u8, begin: usize) -> usize {
        self.bump(0);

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
    fn next_receiver_candidate(&self, event: usize) -> usize {
        self.bump(1);

        if self.constant_actor_count.is_none() {
            event + 1
        } else {
            self.next_receiver[event] as usize
        }
    }
    fn first_role_use(&self, role: usize, begin: usize) -> usize {
        self.bump(2);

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
    fn uses_in(&self, key: EndpointKey, (begin, end): (usize, usize)) -> bool {
        self.bump(3);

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
    fn uses_before_return(
        &self,
        key: EndpointKey,
        (begin, end): (usize, usize),
        path: &Context<'_>,
    ) -> bool {
        self.bump(4);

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
    fn transfers_from(&self, cut: usize) -> usize {
        self.bump(5);

        if cut == 0 {
            self.first_transfer as usize
        } else {
            self.next_transfer[cut - 1] as usize
        }
    }
    fn first_role_transfer(&self, role: usize, cut: usize) -> usize {
        self.bump(6);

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
    fn before(&self, first: usize, second: usize) -> bool {
        self.bump(7);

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
    fn present_at(&self, event: usize, path: &Context<'_>) -> Result<bool, Scope> {
        self.bump(8);

        match self.excluded_until(self.event_scopes[event].0, event, path) {
            Ok(excluded) => Ok(excluded.is_none()),
            Err(scope) => Err(scope),
        }
    }
    fn excluded_until(
        &self,
        mut route: u16,
        event: usize,
        path: &Context<'_>,
    ) -> Result<Option<usize>, Scope> {
        self.bump(9);

        let mut obstacle = Ok(None);
        while route != 0 {
            let (scope, parent, _) = self.scopes[route as usize];
            // An enclosing route takes precedence over anything in its arm,
            // including an inner exclusion when the outer choice is unknown.
            match path.get(scope) {
                None => obstacle = Err(scope),
                Some(Arm::Left) if event >= scope.split as usize => {
                    obstacle = Ok(Some(scope.stop as usize));
                }
                Some(Arm::Right) if event < scope.split as usize => {
                    obstacle = Ok(Some(scope.split as usize));
                }
                Some(_) => (),
            }
            route = parent;
        }
        obstacle
    }
    fn message_at(&self, event: usize) -> Message {
        self.bump(10);

        match self.messages[event] {
            Some(message) => message,
            None => panic!("checked source message is missing"),
        }
    }
    fn may_use_actor(
        &self,
        mut reference: ActorRef,
        actors: &[u64; ACTOR_WORDS],
        path: &Context<'_>,
    ) -> bool {
        self.bump(11);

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
    fn owner(&self, key: EndpointKey, cut: usize, path: &Context<'_>) -> Result<u8, Scope> {
        self.bump(12);

        // Both the repeated resource and a proposed guard are known payloads
        // of Endpoint transfers in the original source.
        match self.query.delegated_owner(At { key, cut }, path) {
            Evaluation::Atom(Atom::Actor(actor)) => Ok(actor),
            Evaluation::Choice(scope) => Err(scope),
            Evaluation::Atom(Atom::Initial(_)) => panic!("unresolved checked initial owner"),
        }
    }
    fn entry_owner(
        &self,
        body: &Body<'_>,
        key: EndpointKey,
        path: &Context<'_>,
    ) -> Result<u8, Scope> {
        self.bump(13);
        self.bump(if body.entry_owners.get(key).is_some() {
            14
        } else {
            15
        });

        match body.entry_owners.get(key) {
            Some(actor) => Ok(actor),
            None => self.owner(key, body.start, path),
        }
    }
    fn reentry_key(
        &self,
        symbol: crate::g::source::ownership::Symbol,
        (start, end): (usize, usize),
    ) -> bool {
        self.bump(16);

        let role = symbol.key.role as usize;
        let first = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        matches!(symbol.kind, EndpointKind::Delegated)
            && first < stop
            && self.transfer_events[stop - 1] as usize >= end
            && self.uses_in(symbol.key, (start, end))
    }
    fn collect_entry_owners(
        &self,
        interval: (usize, usize),
        ancestors: &Context<'_>,
    ) -> EntryOwners {
        self.bump(18);

        self.bump(17);
        let mut owners = EntryOwners::EMPTY;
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
                self.bump(19);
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
    fn side(&self, event: usize, side: usize, path: &Context<'_>) -> Result<u8, Scope> {
        self.bump(20);

        let pair = self.events[event];
        let reference = if side == 0 {
            pair.sender
        } else {
            pair.receiver
        };
        reference.resolve(self.decisions, path)
    }
    fn run(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        owners: &mut (Option<u8>, Option<u8>),
        (departure_floor, limit): (&mut usize, usize),
    ) -> Result<bool, Scope> {
        self.bump(21);
        let mut reference_owners = *owners;
        let mut reference_floor = *departure_floor;
        let observed = (|| {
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
        })();
        let reference = self.original.run(
            body,
            path,
            &mut reference_owners,
            (&mut reference_floor, limit),
        );
        assert_eq!(observed, reference);
        assert_eq!(*owners, reference_owners);
        assert_eq!(*departure_floor, reference_floor);
        self.report_result("ordinary_run", observed);
        observed
    }
    fn departure_limit(&self, body: &Body<'_>) -> usize {
        self.bump(22);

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
    fn transfer(
        &self,
        event: usize,
        key: EndpointKey,
        path: &Context<'_>,
    ) -> Result<Transfer, Scope> {
        self.bump(23);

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
    fn temporary_departures(
        &self,
        body: &Body<'_>,
        (owner, limit): (u8, usize),
        floor: &mut usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(27);

        let end = body.start + body.source.event_count();
        if limit <= end {
            return Ok(true);
        }
        self.bump(24);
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
                    self.bump(25);
                    let mut returning = [0; E];
                    returning[returned] = 2;
                    let (source, start) = self.return_window(event, returned);
                    match self.dependency_prefix(
                        (source, [start, start + source.event_count()]),
                        (event, returned + 1, returned),
                        &mut returning,
                        &mut {
                            self.bump(26);
                            [0; ACTOR_WORDS]
                        },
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
    fn return_window(&self, first: usize, last: usize) -> (&Source<'_>, usize) {
        self.bump(28);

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
    fn outgoing_resource_used_between(
        &self,
        body: &Body<'_>,
        (begin, end): (usize, usize),
        needed: &[u8; E],
        path: &Context<'_>,
    ) -> bool {
        self.bump(29);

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
    fn return_after(
        &self,
        departure: usize,
        owner: u8,
        path: &Context<'_>,
    ) -> Result<Option<usize>, Scope> {
        self.bump(30);

        let Payload::Endpoint(key) = self.message_at(departure).payload else {
            panic!("resource departure is not an Endpoint transfer");
        };
        let first = self.first_role_transfer(key.role as usize, departure + 1);
        self.return_from(key, first, owner, path)
    }
    fn return_from(
        &self,
        key: EndpointKey,
        mut candidate: usize,
        owner: u8,
        path: &Context<'_>,
    ) -> Result<Option<usize>, Scope> {
        self.bump(31);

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
    fn causally_before(
        &self,
        first: (usize, usize),
        second: (usize, usize),
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(34);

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
        self.bump(32);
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
            &mut {
                self.bump(33);
                [0; ACTOR_WORDS]
            },
            path,
        ) {
            Ok(()) => Ok(needed[first.0] & (1 << first.1) != 0),
            Err(scope) => Err(scope),
        }
    }
    fn known_causal_path(
        &self,
        (first, last): (usize, usize),
        (origin, receiver): (u8, Option<u8>),
        (target, sender): (u8, Option<u8>),
        path: &Context<'_>,
    ) -> bool {
        self.bump(36);

        self.bump(35);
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
    fn guarded_excursion(
        &self,
        body: &Body<'_>,
        (actor, owner): (u8, u8),
        departure: usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(37);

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
                && self.uses_in(key, (body.start, floor))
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
    fn guard_covers_departure(
        &self,
        (body, key): (&Body<'_>, EndpointKey),
        (actor, owner): (u8, u8),
        (guard, departure): (usize, usize),
        returned: &mut Option<Result<Option<usize>, Scope>>,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(38);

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
    fn guarded_departures(
        &self,
        body: &Body<'_>,
        owner: u8,
        actor: u8,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(39);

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
    fn known_prefix_owner(
        &self,
        key: EndpointKey,
        cut: usize,
        actor: u8,
        path: &Context<'_>,
    ) -> bool {
        self.bump(40);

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
    fn possible_guard_return(&self, key: EndpointKey, after: usize, actor: u8) -> bool {
        self.bump(41);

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
    fn known_guard_relay(
        &self,
        guard: usize,
        departure: usize,
        owner: u8,
        path: &Context<'_>,
    ) -> bool {
        self.bump(42);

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
    fn permanent_causal_guard(
        &self,
        body: &Body<'_>,
        owner: u8,
        actor: u8,
        departure: usize,
        path: &Context<'_>,
    ) -> bool {
        self.bump(43);

        let end = body.start + body.source.event_count();
        let mut guard = self.transfers_from(end);
        while guard < departure {
            let pair = self.events[guard];
            if pair.sender.0 == actor as u16
                && pair.receiver.0 < ACTOR_COUNT as u16
                && pair.receiver.0 != actor as u16
                && let Payload::Endpoint(key) = self.message_at(guard).payload
                && !key.same(body.key)
                && self.uses_in(key, (body.start, end))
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
    fn structural_guarded_departures(
        &self,
        body: &Body<'_>,
        owner: u8,
        actor: u8,
        path: &Context<'_>,
    ) -> bool {
        self.bump(44);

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
    fn common_permission_prefix(
        &self,
        (source, start): (&Source<'_>, usize),
        (body, owner): (&Body<'_>, u8),
        (incoming, guards): (&mut [u64; ACTOR_WORDS], &mut [u64; ACTOR_WORDS]),
        path: &Context<'_>,
    ) -> bool {
        self.bump(45);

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
    fn origins(&self, body: &Body<'_>, owner: u8, path: &Context<'_>) -> Result<bool, Scope> {
        self.bump(51);

        if self.constant_actor_count.is_some()
            && self.common_permission_prefix(
                (body.source, body.start),
                (body, owner),
                (
                    &mut {
                        self.bump(46);
                        [0; ACTOR_WORDS]
                    },
                    &mut {
                        self.bump(46);
                        [0; ACTOR_WORDS]
                    },
                ),
                path,
            )
        {
            return Ok(true);
        }
        // A nonpositive common-credit attempt grants or rejects nothing.
        // Start the original exact graph and guarded permission calculation.
        self.bump(47);
        let mut needed = [0u8; E];
        self.bump(48);
        let mut actors = [0u16; E];
        self.bump(49);
        let mut parents = ACTOR_ROOTS;
        self.bump(50);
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
            (
                &mut {
                    self.bump(46);
                    [0; ACTOR_WORDS]
                },
                &mut {
                    self.bump(46);
                    [0; ACTOR_WORDS]
                },
            ),
            (body, owner),
            path,
        )
    }
    fn component_root(parents: &mut [u8; ACTOR_COUNT], mut actor: u8) -> u8 {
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
    fn join_component(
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
    fn origins_graph(
        &self,
        (source, start): (&Source<'_>, usize),
        key: EndpointKey,
        (parents, connected): (&mut [u8; ACTOR_COUNT], &mut [bool; ACTOR_COUNT]),
        (needed, actors): (&mut [u8; E], &mut [u16; E]),
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        self.bump(52);

        match source {
            Source::Send(_) => {
                let sender = match self.side(start, 0, path) {
                    Ok(actor) => actor,
                    Err(scope) => return Err(scope),
                };
                let receiver = match self.side(start, 1, path) {
                    Ok(actor) => actor,
                    Err(scope) => return Err(scope),
                };
                let message = self.message_at(start);
                let seed = message.from.same(key)
                    || message.to.same(key)
                    || matches!(message.payload, Payload::Endpoint(payload) if payload.same(key));
                actors[start] = (sender as u16) << 8 | receiver as u16;
                needed[start] = 1;
                Self::join_component((parents, connected), (sender, receiver), seed);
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
    fn permitted_origins(
        &self,
        body: &Body<'_>,
        owner: u8,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(54);

        match self.close_dependencies(body.source, body.start, needed, path) {
            Ok(()) => (),
            Err(scope) => return Err(scope),
        }

        self.permission_prefix(
            (body.source, body.start),
            needed,
            (
                &mut {
                    self.bump(53);
                    [0; ACTOR_WORDS]
                },
                &mut {
                    self.bump(53);
                    [0; ACTOR_WORDS]
                },
            ),
            (body, owner),
            path,
        )
    }
    fn permission_event(
        &self,
        event: usize,
        needed: u8,
        (incoming, guards): (&mut [u64; ACTOR_WORDS], &mut [u64; ACTOR_WORDS]),
        (body, owner): (&Body<'_>, u8),
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(55);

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
    fn permission_prefix(
        &self,
        (source, start): (&Source<'_>, usize),
        needed: &[u8; E],
        (incoming, guards): (&mut [u64; ACTOR_WORDS], &mut [u64; ACTOR_WORDS]),
        (body, owner): (&Body<'_>, u8),
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(56);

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
    fn close_dependencies(
        &self,
        source: &Source<'_>,
        start: usize,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        self.bump(57);

        self.close_dependencies_after(source, start, start, needed, path)
    }
    fn close_dependencies_after(
        &self,
        source: &Source<'_>,
        start: usize,
        floor: usize,
        needed: &mut [u8; E],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        self.bump(59);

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
            &mut {
                self.bump(58);
                [0; ACTOR_WORDS]
            },
            path,
        )
    }
    fn dependency_event(
        &self,
        event: usize,
        needed: &mut [u8; E],
        incoming: &mut [u64; ACTOR_WORDS],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        self.bump(60);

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
    fn dependency_prefix(
        &self,
        (mut source, [mut start, mut stop]): (&Source<'_>, [usize; 2]),
        (floor, mut limit, first_seed): (usize, usize, usize),
        needed: &mut [u8; E],
        incoming: &mut [u64; ACTOR_WORDS],
        path: &Context<'_>,
    ) -> Result<(), Scope> {
        self.bump(61);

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
    fn selected_body(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
        mut owners: (Option<u8>, Option<u8>),
        (mut departure_floor, limit): (usize, usize),
    ) -> bool {
        self.bump(62);
        self.open_path("ordinary", selections);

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
    fn raw_transfer(&self, event: usize, key: EndpointKey) -> bool {
        self.bump(63);

        matches!(self.message_at(event).payload,
            Payload::Endpoint(payload) if payload.same(key))
    }
    fn restoration_actors_fixed(&self, key: EndpointKey) -> bool {
        self.bump(64);

        let role = key.role as usize;
        let mut at = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let event = self.transfer_events[at] as usize;
            at += 1;
            if self.raw_transfer(event, key)
                && (self.events[event].sender.0 >= 256 || self.events[event].receiver.0 >= 256)
            {
                return false;
            }
        }
        true
    }
    fn restoration_context(source: &Source<'_>, start: usize, rows: &[usize]) -> bool {
        let end = start + source.event_count();
        match source {
            Source::Send(_) => true,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                Self::restoration_context(left, start, rows)
                    && Self::restoration_context(right, start + left.event_count(), rows)
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let mut at = 1;
                let first = if rows[0] < start || rows[0] >= end {
                    0
                } else if rows[0] < split {
                    1
                } else {
                    2
                };
                while at < rows.len() {
                    let side = if rows[at] < start || rows[at] >= end {
                        0
                    } else if rows[at] < split {
                        1
                    } else {
                        2
                    };
                    if side != first {
                        return false;
                    }
                    at += 1;
                }
                Self::restoration_context(left, start, rows)
                    && Self::restoration_context(right, split, rows)
            }
            Source::Roll(inner, _) => {
                let inside = start <= rows[0] && rows[0] < end;
                let mut at = 1;
                while at < rows.len() {
                    if (start <= rows[at] && rows[at] < end) != inside {
                        return false;
                    }
                    at += 1;
                }
                Self::restoration_context(inner, start, rows)
            }
        }
    }
    fn restoration_group(&self, rows: &[usize]) -> bool {
        self.bump(65);

        let mut first = 0;
        while first < rows.len() {
            let mut later = first + 1;
            while later < rows.len() {
                if !self.before(rows[first], rows[later]) {
                    return false;
                }
                later += 1;
            }
            first += 1;
        }
        Self::restoration_context(self.root, 0, rows)
    }
    fn restoration_opposite_arms(&self, first: usize, second: usize) -> bool {
        self.bump(66);

        let mut route = self.event_scopes[first].0;
        while route != 0 {
            let (scope, parent, _) = self.scopes[route as usize];
            if scope.start as usize <= second
                && second < scope.stop as usize
                && (first < scope.split as usize) != (second < scope.split as usize)
            {
                return true;
            }
            route = parent;
        }
        false
    }
    fn restoration_return(
        &self,
        incoming: usize,
        key: EndpointKey,
        (actor, owner): (u8, u8),
    ) -> Option<usize> {
        self.bump(67);

        let message = self.message_at(incoming);
        let role = key.role as usize;
        let mut at = self.first_role_transfer(role, incoming + 1);
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let event = self.transfer_events[at] as usize;
            at += 1;
            let returned = self.message_at(event);
            if self.raw_transfer(event, key)
                && self.events[event].sender.0 == actor as u16
                && self.events[event].receiver.0 == owner as u16
                && returned.from.same(message.to)
                && returned.to.same(message.from)
                && self.restoration_group(&[incoming, event])
            {
                return Some(event);
            }
        }
        None
    }
    fn dose_return_precedes_departures(
        &self,
        resource: EndpointKey,
        owner: u8,
        loan: usize,
        returned: usize,
    ) -> bool {
        self.bump(68);

        let role = resource.role as usize;
        let mut at = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let departure = self.transfer_events[at] as usize;
            at += 1;
            let pair = self.events[departure];
            if self.raw_transfer(departure, resource)
                && pair.sender.0 == owner as u16
                && pair.receiver.0 != owner as u16
                && !self.before(returned, departure)
                && !self.restoration_opposite_arms(loan, departure)
            {
                return false;
            }
        }
        true
    }
    fn nested_resource_receipt(
        &self,
        resource: EndpointKey,
        (actor, owner): (u8, u8),
        incoming: usize,
        returned: usize,
    ) -> Option<usize> {
        self.bump(69);

        let message = self.message_at(incoming);
        let role = resource.role as usize;
        let first = self.transfer_offsets[role];
        let mut at = self.first_role_transfer(role, incoming);
        while at > first {
            at -= 1;
            let event = self.transfer_events[at] as usize;
            let received = self.message_at(event);
            if self.raw_transfer(event, resource)
                && self.events[event].sender.0 == owner as u16
                && self.events[event].receiver.0 == actor as u16
                && received.from.same(message.from)
                && received.to.same(message.to)
                && self.restoration_group(&[event, incoming, returned])
            {
                return Some(event);
            }
        }
        None
    }
    fn complete_restoration_catalogue(
        &self,
        resource: EndpointKey,
        carrier: EndpointKey,
        (actor, owner): (u8, u8),
    ) -> bool {
        self.bump(71);

        if !self.restoration_actors_fixed(resource) || !self.restoration_actors_fixed(carrier) {
            return false;
        }
        self.bump(70);
        let mut catalogue = [0u8; E];
        let mut found = false;
        let role = carrier.role as usize;
        let mut at = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let incoming = self.transfer_events[at] as usize;
            at += 1;
            if !self.raw_transfer(incoming, carrier)
                || self.events[incoming].receiver.0 != actor as u16
            {
                continue;
            }
            found = true;
            if self.events[incoming].sender.0 != owner as u16 {
                return false;
            }
            let Some(returned) = self.restoration_return(incoming, carrier, (actor, owner)) else {
                return false;
            };
            if catalogue[incoming] & G_RECEIPT != 0 || catalogue[returned] & G_RETURN != 0 {
                return false;
            }
            catalogue[incoming] |= G_RECEIPT;
            catalogue[returned] |= G_RETURN;
            if self.message_at(incoming).from.same(resource) {
                if !self.dose_return_precedes_departures(resource, owner, incoming, returned) {
                    return false;
                }
                continue;
            }
            let Some(received_r) =
                self.nested_resource_receipt(resource, (actor, owner), incoming, returned)
            else {
                return false;
            };
            let Some(returned_r) = self.restoration_return(received_r, resource, (actor, owner))
            else {
                return false;
            };
            if !self.restoration_group(&[received_r, incoming, returned, returned_r])
                || catalogue[received_r] & R_RECEIPT != 0
                || catalogue[returned_r] & R_RETURN != 0
            {
                return false;
            }
            catalogue[received_r] |= R_RECEIPT;
            catalogue[returned_r] |= R_RETURN;
        }
        // Literal all-raw partitions. Intra-actor transfers also have both
        // boundaries and cannot be silently skipped. Full keys, never just
        // role indexes, decide whether each source transfer belongs here.
        let mut event = self.first_transfer as usize;
        while event < self.events.len() {
            let pair = self.events[event];
            let mut expected = 0;
            if self.raw_transfer(event, carrier) {
                if pair.receiver.0 == actor as u16 {
                    expected |= G_RECEIPT;
                }
                if pair.sender.0 == actor as u16 {
                    expected |= G_RETURN;
                }
            } else if self.raw_transfer(event, resource) {
                if pair.receiver.0 == actor as u16 {
                    expected |= R_RECEIPT;
                }
                if pair.sender.0 == actor as u16 {
                    expected |= R_RETURN;
                }
            }
            if catalogue[event] != expected {
                return false;
            }
            event = self.next_transfer[event] as usize;
        }
        found
    }
    fn carrier_moves_in_body(&self, body: &Body<'_>, carrier: EndpointKey) -> bool {
        self.bump(72);

        let role = carrier.role as usize;
        let mut at = self.first_role_transfer(role, body.start);
        let stop = self.transfer_offsets[role + 1];
        let end = body.start + body.source.event_count();
        while at < stop {
            let event = self.transfer_events[at] as usize;
            if event >= end {
                break;
            }
            if self.raw_transfer(event, carrier) {
                return true;
            }
            at += 1;
        }
        false
    }
    fn custody_guarded_origin(
        &self,
        body: &Body<'_>,
        owner: u8,
        event: usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(73);

        let message = self.message_at(event);
        let pair = self.events[event];
        if !matches!(message.payload, Payload::Wire { .. })
            || !message.to.same(body.key)
            || message.from.same(body.key)
            || pair.sender.0 >= 256
            || pair.receiver.0 != owner as u16
            || pair.sender.0 == owner as u16
            || !self.root.transfers(message.from)
            || self.carrier_moves_in_body(body, message.from)
        {
            return Ok(false);
        }
        let actor = pair.sender.0 as u8;
        match self.entry_owner(body, message.from, path) {
            Ok(entry) if entry == actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        // The complete chronology begins with no local R or G custody.
        // Resolve both actual initial owners; endpoint role is not an owner.
        match self.owner(body.key, 0, path) {
            Ok(initial) if initial != actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        match self.owner(message.from, 0, path) {
            Ok(initial) if initial != actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        Ok(self.complete_restoration_catalogue(body.key, message.from, (actor, owner)))
    }
    fn nullable_owner_chain(
        &self,
        body: &Body<'_>,
        owner: u8,
        mut current: usize,
        parents: &[u16; E],
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.bump(74);

        let target = current;
        let end = body.start + body.source.event_count();
        let mut remaining = body.source.event_count();
        while remaining != 0 {
            remaining -= 1;
            if current < body.start || current >= end {
                return Ok(false);
            }
            let message = self.message_at(current);
            // A logical self-event has no transport acceptance. It needs a
            // different local-action certificate and is not claimed here.
            if message.from.same(message.to) {
                return Ok(false);
            }
            match self.present_at(current, path) {
                Ok(true) => (),
                Ok(false) => return Ok(false),
                Err(scope) => return Err(scope),
            }
            let sender = match self.side(current, 0, path) {
                Ok(sender) => sender,
                Err(scope) => return Err(scope),
            };
            let prior = parents[current] as usize;
            if prior == current {
                // The kernel's conservative interval exclusion includes this
                // exact source predecessor, even if a foreign-only prefix
                // means it is not a syntactic/global Roll head.
                return Ok(sender == owner
                    && (current == target || self.before(current, target))
                    && same_nullable_context(body.source, body.start, current, target));
            }
            if prior < body.start
                || prior >= current
                || !self.before(prior, current)
                || !same_nullable_context(body.source, body.start, prior, current)
            {
                return Ok(false);
            }
            let receiver = match self.side(prior, 1, path) {
                Ok(receiver) => receiver,
                Err(scope) => return Err(scope),
            };
            if receiver != sender {
                return Ok(false);
            }
            current = prior;
        }
        Ok(false)
    }
    fn nullable_origins_on_path(&self, body: &Body<'_>, path: &Context<'_>) -> Result<bool, Scope> {
        self.bump(76);
        let observed = (|| {
            let owner = match self.entry_owner(body, body.key, path) {
                Ok(owner) => owner,
                Err(scope) => return Err(scope),
            };
            let end = body.start + body.source.event_count();
            self.bump(75);
            let mut parents = [u16::MAX; E];
            let mut event = body.start;
            while event < end {
                match self.present_at(event, path) {
                    Ok(true) => (),
                    Ok(false) => {
                        event += 1;
                        continue;
                    }
                    Err(scope) => return Err(scope),
                }
                let message = self.message_at(event);
                if !message.from.same(message.to) {
                    let sender = match self.side(event, 0, path) {
                        Ok(sender) => sender,
                        Err(scope) => return Err(scope),
                    };
                    if sender == owner {
                        parents[event] = event as u16;
                    } else {
                        let mut prior = self.first_receiver_candidate(sender, body.start);
                        while prior < event {
                            if parents[prior] != u16::MAX
                                && self.before(prior, event)
                                && same_nullable_context(body.source, body.start, prior, event)
                            {
                                let receiver = match self.side(prior, 1, path) {
                                    Ok(receiver) => receiver,
                                    Err(scope) => return Err(scope),
                                };
                                if receiver == sender {
                                    parents[event] = prior as u16;
                                    break;
                                }
                            }
                            prior = self.next_receiver_candidate(prior);
                        }
                    }
                }
                // Check the literal complete incoming catalogue. Do not replace
                // this by the semantically empty rows of a dormant expansion.
                if message.to.same(body.key) {
                    match self.nullable_owner_chain(body, owner, event, &parents, path) {
                        Ok(true) => (),
                        other => return other,
                    }
                }
                event += 1;
            }
            Ok(true)
        })();
        assert_eq!(
            observed,
            self.original.profile_cost_original_origin(body, path)
        );
        self.report_result("nullable_origin", observed);
        observed
    }
    fn nullable_selected_origins(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
    ) -> bool {
        self.bump(78);

        // These three pure-query tables belong to this one immutable Body and
        // full-key call. Only the existing recursive path enumeration shares
        // them. The coordinator is fixed by the original source heads.
        self.nullable_origins_with_queries(
            body,
            selections,
            &mut {
                self.bump(77);
                [None; E]
            },
            &mut {
                self.bump(77);
                [None; E]
            },
            &mut {
                self.bump(77);
                [None; E]
            },
        )
    }
    fn nullable_origins_with_queries(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
        heads: &mut [Option<bool>; E],
        origins: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
    ) -> bool {
        self.bump(79);
        self.open_path("nullable", selections);

        let path = Context::from_source_slots(selections);
        let knowledge = match self.nullable_origins_on_path(body, &path) {
            // The ordinary owner-origin path remains unchanged. Only its
            // concrete false result may use the separate proved terminal
            // receipt certificate; unresolved paths are still enumerated.
            Ok(false) => self.nullable_controlled_receipts(body, &path, heads, origins, prefixes),
            other => other,
        };
        let scope = match knowledge {
            Ok(result) => return result,
            Err(scope) => scope,
        };
        let slot = scope.split as usize;
        assert!(selections[slot].is_none());
        selections[slot] = Some(Arm::Left);
        let mut valid =
            self.nullable_origins_with_queries(body, selections, heads, origins, prefixes);
        if valid {
            selections[slot] = Some(Arm::Right);
            valid = self.nullable_origins_with_queries(body, selections, heads, origins, prefixes);
        }
        selections[slot] = None;
        valid
    }
    fn controlled_actors(&self, event: usize) -> Option<[u8; 2]> {
        self.bump(80);

        let pair = self.events[event];
        if pair.sender.0 < 256 && pair.receiver.0 < 256 {
            Some([pair.sender.0 as u8, pair.receiver.0 as u8])
        } else {
            None
        }
    }
    fn controlled_event_nonrepeating(&self, event: usize) -> bool {
        self.bump(81);

        event < self.events.len() && self.nonrepeating[event]
    }
    fn controlled_required(&self, (first, stop): (usize, usize), event: usize) -> bool {
        self.bump(82);

        let mut route = self.event_scopes[event].0;
        while route != 0 {
            let (scope, parent, _) = self.scopes[route as usize];
            let start = scope.start as usize;
            let split = scope.split as usize;
            let end = scope.stop as usize;
            if !((start <= first && stop <= split && event < split)
                || (split <= first && stop <= end && split <= event))
            {
                return false;
            }
            route = parent;
        }
        true
    }
    fn controlled_head(&self, first: usize, event: usize) -> bool {
        self.bump(83);

        let mut prior = first;
        while prior < event {
            if self.before(prior, event) {
                return false;
            }
            prior += 1;
        }
        true
    }
    fn controlled_cached_head(
        &self,
        first: usize,
        event: usize,
        heads: &mut [Option<bool>; E],
    ) -> bool {
        self.bump(84);
        self.bump(if heads[event].is_some() { 85 } else { 86 });

        match heads[event] {
            Some(value) => value,
            None => {
                let value = self.controlled_head(first, event);
                heads[event] = Some(value);
                value
            }
        }
    }
    fn controlled_prefix(&self, body: &Body<'_>, after: usize) -> bool {
        self.bump(87);

        let end = body.start + body.source.event_count();
        if body.start == end || after < end || after >= self.events.len() {
            return false;
        }
        let mut event = body.start;
        while event < end {
            if !self.before(event, after) {
                return false;
            }
            event += 1;
        }
        true
    }
    fn controlled_cached_prefix(
        &self,
        body: &Body<'_>,
        after: usize,
        prefixes: &mut [Option<bool>; E],
    ) -> bool {
        self.bump(88);
        if after < E {
            self.bump(if prefixes[after].is_some() { 89 } else { 90 });
        } else {
            self.bump(91);
        }

        if after >= E {
            return self.controlled_prefix(body, after);
        }
        match prefixes[after] {
            Some(value) => value,
            None => {
                let value = self.controlled_prefix(body, after);
                prefixes[after] = Some(value);
                value
            }
        }
    }
    fn controlled_hard_edge(&self, before: usize, after: usize) -> bool {
        self.bump(92);

        self.before(before, after) && same_nullable_context(self.root, 0, before, after)
    }
    fn controlled_coordinator(&self, body: &Body<'_>, heads: &mut [Option<bool>; E]) -> Option<u8> {
        self.bump(93);

        let mut coordinator = None;
        let mut head = body.start;
        let end = body.start + body.source.event_count();
        while head < end {
            if self.controlled_cached_head(body.start, head, heads) {
                let message = self.message_at(head);
                if message.from.same(message.to) || !matches!(message.payload, Payload::Wire { .. })
                {
                    return None;
                }
                let Some([sender, _]) = self.controlled_actors(head) else {
                    return None;
                };
                match coordinator {
                    None => coordinator = Some(sender),
                    Some(owner) if owner == sender => (),
                    Some(_) => return None,
                }
            }
            head += 1;
        }
        coordinator
    }
    fn controlled_origin(&self, body: &Body<'_>, owner: u8, target: usize) -> bool {
        self.bump(95);

        self.bump(94);
        let mut known = [usize::MAX; 256];
        let mut event = body.start;
        while event <= target {
            if event != target
                && (!self.controlled_required((target, target + 1), event)
                    || !self.controlled_hard_edge(event, target))
            {
                event += 1;
                continue;
            }
            if self.message_at(event).from.same(self.message_at(event).to) {
                return false;
            }
            let Some([sender, receiver]) = self.controlled_actors(event) else {
                return false;
            };
            let prior = known[sender as usize];
            let seed = sender == owner && self.controlled_head(body.start, event);
            let reached = seed || (prior != usize::MAX && self.controlled_hard_edge(prior, event));
            if seed {
                known[sender as usize] = event;
            }
            if reached {
                known[receiver as usize] = event;
            }
            if event == target {
                return reached;
            }
            event += 1;
        }
        false
    }
    fn controlled_cached_origin(
        &self,
        body: &Body<'_>,
        coordinator: u8,
        target: usize,
        origins: &mut [Option<bool>; E],
    ) -> bool {
        self.bump(96);
        self.bump(if origins[target].is_some() { 97 } else { 98 });

        match origins[target] {
            Some(value) => value,
            None => {
                let value = self.controlled_origin(body, coordinator, target);
                origins[target] = Some(value);
                value
            }
        }
    }
    fn controlled_present(
        &self,
        event: usize,
        path: &Context<'_>,
        presence: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.bump(99);
        self.bump(if presence[event].is_some() { 100 } else { 101 });

        match presence[event] {
            Some(value) => Ok(value),
            None => match self.present_at(event, path) {
                Ok(value) => {
                    presence[event] = Some(value);
                    Ok(value)
                }
                Err(scope) => Err(scope),
            },
        }
    }
    fn controlled_sink(
        &self,
        body: &Body<'_>,
        owner: u8,
        target: usize,
        path: &Context<'_>,
        sinks: &mut [bool; E],
        presence: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.bump(103);

        self.bump(102);
        let mut known = [usize::MAX; 256];
        let mut end = body.start + body.source.event_count();
        while target < end {
            end -= 1;
            let event = end;
            // Both future review arms are checked by the existing path
            // enumerator. Runtime still requires its actual selected sink.
            match self.controlled_present(event, path, presence) {
                Ok(true) => (),
                Ok(false) => continue,
                Err(scope) => return Err(scope),
            }
            if self.message_at(event).from.same(self.message_at(event).to) {
                return Ok(false);
            }
            let Some([sender, receiver]) = self.controlled_actors(event) else {
                return Ok(false);
            };
            let next = known[receiver as usize];
            let reached =
                receiver == owner || (next != usize::MAX && self.controlled_hard_edge(event, next));
            if reached {
                known[sender as usize] = event;
            }
            sinks[event] = reached;
            if event == target {
                return Ok(reached);
            }
        }
        Ok(false)
    }
    fn controlled_catalogue(
        &self,
        body: &Body<'_>,
        owner: u8,
        path: &Context<'_>,
        origins: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.bump(106);

        let mut event = body.start;
        let end = body.start + body.source.event_count();
        self.bump(104);
        let mut presence = [None; E];
        // The first present row is the lowest queried ordinal. Keep its
        // origin check before the original reverse scan: a false origin
        // must still take precedence over an unresolved later route.
        while event < end {
            match self.controlled_present(event, path, &mut presence) {
                Ok(true) => break,
                Ok(false) => event += 1,
                Err(scope) => return Err(scope),
            }
        }
        if event == end {
            return Ok(true);
        }
        if !self.controlled_cached_origin(body, owner, event, origins) {
            return Ok(false);
        }
        // Every remaining query is a prefix of this same reverse scan.
        // ControlledSinkCache proves exact Result equality, including
        // rejection and unresolved paths. Scratch belongs to this call only.
        self.bump(105);
        let mut sinks = [false; E];
        match self.controlled_sink(body, owner, event, path, &mut sinks, &mut presence) {
            Ok(true) => (),
            other => return other,
        }
        event += 1;
        while event < end {
            match self.controlled_present(event, path, &mut presence) {
                Ok(true) => (),
                Ok(false) => {
                    event += 1;
                    continue;
                }
                Err(scope) => return Err(scope),
            }
            if !self.controlled_cached_origin(body, owner, event, origins) {
                return Ok(false);
            }
            if !sinks[event] {
                return Ok(false);
            }
            event += 1;
        }
        Ok(true)
    }
    fn controlled_no_restore(
        &self,
        body: &Body<'_>,
        key: EndpointKey,
        owner: u8,
        departure: usize,
    ) -> bool {
        self.bump(107);

        let end = body.start + body.source.event_count();
        // The existing role bucket is the stable original transfer filter.
        // Full keys still distinguish components sharing a logical role.
        let role = key.role as usize;
        let mut index = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while index < stop {
            let event = self.transfer_events[index] as usize;
            if matches!(self.message_at(event).payload, Payload::Endpoint(actual) if actual.same(key))
                && !(body.start <= event && event < end)
                && !(self.controlled_event_nonrepeating(event) && self.before(event, departure))
            {
                let Some([_, receiver]) = self.controlled_actors(event) else {
                    return false;
                };
                if receiver == owner {
                    return false;
                }
            }
            index += 1;
        }
        true
    }
    fn controlled_head_retirement(
        &self,
        body: &Body<'_>,
        owner: u8,
        head: usize,
        seal: usize,
        path: &Context<'_>,
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.bump(108);

        let key = self.message_at(head).from;
        let role = key.role as usize;
        let mut index = self.first_role_transfer(role, body.start + body.source.event_count());
        let stop = self.first_role_transfer(role, seal);
        while index < stop {
            let departure = self.transfer_events[index] as usize;
            if matches!(self.message_at(departure).payload,
                Payload::Endpoint(actual) if actual.same(key))
                && matches!(self.controlled_actors(departure),
                    Some([sender, receiver]) if sender == owner && receiver != owner)
                && self.controlled_event_nonrepeating(departure)
                && self.controlled_cached_prefix(body, departure, prefixes)
                && self.controlled_hard_edge(departure, seal)
                && self.controlled_no_restore(body, key, owner, departure)
            {
                // This real departure belongs to the selected closing path;
                // the no-restore check above retains every original path.
                match self.present_at(departure, path) {
                    Ok(true) => return Ok(true),
                    Ok(false) => (),
                    Err(scope) => return Err(scope),
                }
            }
            index += 1;
        }
        Ok(false)
    }
    fn controlled_heads_before(
        &self,
        body: &Body<'_>,
        owner: u8,
        seal: usize,
        path: &Context<'_>,
        heads: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.bump(109);

        let mut head = body.start;
        let end = body.start + body.source.event_count();
        let mut found = false;
        while head < end {
            if self.controlled_cached_head(body.start, head, heads) {
                found = true;
                match self.controlled_head_retirement(body, owner, head, seal, path, prefixes) {
                    Ok(true) => (),
                    other => return other,
                }
            }
            head += 1;
        }
        Ok(found)
    }
    fn controlled_seal_for(
        &self,
        body: &Body<'_>,
        coordinator: u8,
        owner: u8,
        departure: usize,
        path: &Context<'_>,
        queries: (&mut [Option<bool>; E], &mut [Option<bool>; E]),
    ) -> Result<bool, Scope> {
        self.bump(110);

        let (heads, prefixes) = queries;
        let mut seal = self.first_receiver_candidate(owner, body.start + body.source.event_count());
        while seal < departure {
            let message = self.message_at(seal);
            if !message.from.same(message.to)
                && matches!(message.payload, Payload::Wire { .. })
                && matches!(self.controlled_actors(seal),
                    Some([sender, receiver]) if sender == coordinator && receiver == owner)
                && self.controlled_event_nonrepeating(seal)
                && self.controlled_cached_prefix(body, seal, prefixes)
                && self.controlled_required((departure, departure + 1), seal)
                && self.controlled_hard_edge(seal, departure)
            {
                match self.controlled_heads_before(body, coordinator, seal, path, heads, prefixes) {
                    Ok(true) => return Ok(true),
                    Ok(false) => (),
                    Err(scope) => return Err(scope),
                }
            }
            seal = self.next_receiver_candidate(seal);
        }
        Ok(false)
    }
    fn nullable_controlled_receipts(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        heads: &mut [Option<bool>; E],
        origins: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.bump(111);
        self.bump(112);
        let mut reference_heads = *heads;
        let mut reference_origins = *origins;
        let mut reference_prefixes = *prefixes;
        let observed = (|| {
            let owner = match self.entry_owner(body, body.key, path) {
                Ok(owner) => owner,
                Err(scope) => return Err(scope),
            };
            let Some(coordinator) = self.controlled_coordinator(body, heads) else {
                return Ok(false);
            };
            if coordinator == owner {
                return Ok(false);
            }
            match self.controlled_catalogue(body, coordinator, path, origins) {
                Ok(true) => (),
                other => return other,
            }
            let end = body.start + body.source.event_count();
            let role = body.key.role as usize;
            let mut index = self.transfer_offsets[role];
            let stop = self.transfer_offsets[role + 1];
            let mut found = false;
            while index < stop {
                let event = self.transfer_events[index] as usize;
                if matches!(self.message_at(event).payload,
                Payload::Endpoint(actual) if actual.same(body.key))
                    && !(body.start <= event && event < end)
                {
                    match self.present_at(event, path) {
                        Ok(true) => (),
                        Ok(false) => {
                            index += 1;
                            continue;
                        }
                        Err(scope) => return Err(scope),
                    }
                    let Some([sender, receiver]) = self.controlled_actors(event) else {
                        return Ok(false);
                    };
                    if sender == owner && receiver != owner {
                        if self.controlled_event_nonrepeating(event)
                            && self.before(event, body.start)
                        {
                            index += 1;
                            continue;
                        }
                        if !self.controlled_event_nonrepeating(event)
                            || !self.controlled_cached_prefix(body, event, prefixes)
                        {
                            return Ok(false);
                        }
                        match self.controlled_seal_for(
                            body,
                            coordinator,
                            owner,
                            event,
                            path,
                            (&mut *heads, &mut *prefixes),
                        ) {
                            Ok(true) => (),
                            other => return other,
                        }
                        found = true;
                    }
                }
                index += 1;
            }
            Ok(found)
        })();
        let reference = self.original.profile_cost_original_controlled(
            body,
            path,
            &mut reference_heads,
            &mut reference_origins,
            &mut reference_prefixes,
        );
        assert_eq!(observed, reference);
        assert_eq!(*heads, reference_heads);
        assert_eq!(*origins, reference_origins);
        assert_eq!(*prefixes, reference_prefixes);
        self.report_result("controlled_fallback", observed);
        observed
    }
}
