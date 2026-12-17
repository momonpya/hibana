//! A real nonrepeating wire receipt carries a coordinator's terminal cut.
//! NullableControlledReceipt proves the immutable certificate; the runtime
//! separately requires its actual receive and the original sender cut.
//! These queries are construction scratch, never resident protocol state.

use super::super::{EndpointKey, Payload};
#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
use super::Source;
use super::{Body, Checker, Context, ControlledReuse, Scope};

impl<const E: usize> Checker<'_, E> {
    // Conditional physical references retain the original owner-origin path.
    const fn controlled_actors(&self, event: usize) -> Option<[u8; 2]> {
        let pair = self.events[event];
        if pair.sender.0 < 256 && pair.receiver.0 < 256 {
            Some([pair.sender.0 as u8, pair.receiver.0 as u8])
        } else {
            None
        }
    }

    // The original recursive predicate remains an independent comparison
    // oracle. Production reads the same fact from the source-indexing walk.
    #[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
    const fn controlled_nonrepeating(source: &Source<'_>, start: usize, event: usize) -> bool {
        if event < start || event >= start + source.event_count() {
            return false;
        }
        match source {
            Source::Send(_) => true,
            Source::Roll(_, _) => false,
            Source::Seq(left, right, _)
            | Source::Par(left, right, _)
            | Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                if event < split {
                    Self::controlled_nonrepeating(left, start, event)
                } else {
                    Self::controlled_nonrepeating(right, split, event)
                }
            }
        }
    }

    const fn controlled_event_nonrepeating(&self, event: usize) -> bool {
        event < self.events.len() && self.nonrepeating[event]
    }

    // Identical original-route context to the runtime's immutable catalogue.
    const fn controlled_required(&self, (first, stop): (usize, usize), event: usize) -> bool {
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

    const fn controlled_head(&self, first: usize, event: usize) -> bool {
        let mut prior = first;
        while prior < event {
            if self.before(prior, event) {
                return false;
            }
            prior += 1;
        }
        true
    }

    // One original-source query, memoized only within a fixed Body's path
    // enumeration. ControlledQueryMemo proves the exact bool and continuation
    // result. This table never contains selected-path or runtime facts.
    const fn controlled_cached_head(
        &self,
        first: usize,
        event: usize,
        heads: &mut [Option<bool>; E],
    ) -> bool {
        match heads[event] {
            Some(value) => value,
            None => {
                let value = self.controlled_head(first, event);
                heads[event] = Some(value);
                value
            }
        }
    }

    const fn controlled_prefix(&self, body: &Body<'_>, after: usize) -> bool {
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

    // The original prefix predicate is independent of selected route paths.
    // ControlledPrefixMemo refines these three separate scratch arrays to
    // disjoint query keys, preserving the exact enclosing Result and Scope.
    // Only a fixed Body/full-key enumeration may share this table.
    const fn controlled_cached_prefix(
        &self,
        body: &Body<'_>,
        after: usize,
        prefixes: &mut [Option<bool>; E],
    ) -> bool {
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

    const fn controlled_hard_edge(&self, before: usize, after: usize) -> bool {
        self.before(before, after) && self.same_nullable_context(before, after)
    }

    // Every original head is checked, including other route alternatives.
    const fn controlled_coordinator(
        &self,
        body: &Body<'_>,
        heads: &mut [Option<bool>; E],
    ) -> Option<u8> {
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

    // The Body is fixed for this complete nullable DFS. A completed query
    // has populated every head memo entry it will read again. Further head
    // writes only extend that same pure memo. CoordinatorMemo proves exact
    // result and head-state reuse, including a cached absent coordinator.
    const fn controlled_cached_coordinator(
        &self,
        body: &Body<'_>,
        heads: &mut [Option<bool>; E],
        memo: &mut Option<Option<u8>>,
    ) -> Option<u8> {
        match *memo {
            Some(coordinator) => coordinator,
            None => {
                let coordinator = self.controlled_coordinator(body, heads);
                *memo = Some(coordinator);
                coordinator
            }
        }
    }

    // Each frontier retains a hard path from a genuine original head.
    // Replacing one may lose a witness but cannot manufacture one.
    const fn controlled_origin(&self, body: &Body<'_>, owner: u8, target: usize) -> bool {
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

    // The coordinator is derived from all original heads and concrete actor
    // references, not the path-specific entry owner. The original origin
    // function has no Context input and stays unchanged, including its head
    // queries. Keep this cache separate from the head-query table.
    const fn controlled_cached_origin(
        &self,
        body: &Body<'_>,
        coordinator: u8,
        target: usize,
        origins: &mut [Option<bool>; E],
    ) -> bool {
        match origins[target] {
            Some(value) => value,
            None => {
                let value = self.controlled_origin(body, coordinator, target);
                origins[target] = Some(value);
                value
            }
        }
    }

    // Presence depends on this exact immutable path, unlike the three
    // Body-only query tables above. ControlledPresenceMemo proves that
    // caching only Ok answers preserves the original Result/Scope and all
    // surrounding scratch on success and error. Callers create a fresh
    // table for each catalogue invocation, never for path enumeration.
    const fn controlled_present(
        &self,
        event: usize,
        path: &Context<'_>,
        presence: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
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

    // Static compatibility only. Runtime needs the actual same-invocation
    // sink and preserves its stricter nested-reset and custody conditions.
    const fn controlled_sink(
        &self,
        body: &Body<'_>,
        owner: u8,
        target: usize,
        path: &Context<'_>,
        sinks: &mut [bool; E],
        presence: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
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

    const fn controlled_catalogue(
        &self,
        body: &Body<'_>,
        owner: u8,
        path: &Context<'_>,
        origins: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        let mut event = body.start;
        let end = body.start + body.source.event_count();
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

    // Earlier retained rolls remain future candidates. Only nonrepeating
    // strict predecessors of the actual departure may be omitted.
    const fn controlled_no_restore(
        &self,
        body: &Body<'_>,
        key: EndpointKey,
        owner: u8,
        departure: usize,
    ) -> bool {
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

    // NoRestoreMemo: the preceding caller guards identify the complete key
    // and owner with this immutable departure. Both positive and negative
    // answers are fixed for the same Body, independent of selected paths.
    const fn controlled_cached_no_restore(
        &self,
        body: &Body<'_>,
        departure: usize,
        memo: &mut [Option<bool>; E],
    ) -> bool {
        match memo[departure] {
            Some(value) => value,
            None => {
                let value = match self.message_at(departure).payload {
                    Payload::Endpoint(key) => match self.controlled_actors(departure) {
                        Some([owner, _]) => self.controlled_no_restore(body, key, owner, departure),
                        None => false,
                    },
                    Payload::Wire { .. } => false,
                };
                memo[departure] = Some(value);
                value
            }
        }
    }

    const fn controlled_head_retirement(
        &self,
        body: &Body<'_>,
        owner: u8,
        head: usize,
        seal: usize,
        path: &Context<'_>,
        queries: (&mut [Option<bool>; E], &mut [Option<bool>; E]),
    ) -> Result<bool, Scope> {
        let (prefixes, no_restore) = queries;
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
                && self.controlled_cached_no_restore(body, departure, no_restore)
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

    // NextHeadMemo proves that a completed ascending scan can be reused
    // after any append-only head queries, with the exact result and head
    // entries unchanged. The fixed Body and requested offset identify it.
    const fn controlled_next_head(
        &self,
        body: &Body<'_>,
        start: usize,
        heads: &mut [Option<bool>; E],
        next: &mut [Option<usize>; E],
    ) -> usize {
        match next[start] {
            Some(head) => head,
            None => {
                let mut head = start;
                let end = body.start + body.source.event_count();
                while head < end && !self.controlled_cached_head(body.start, head, heads) {
                    head += 1;
                }
                next[start] = Some(head);
                head
            }
        }
    }

    const fn controlled_heads_before(
        &self,
        body: &Body<'_>,
        owner: u8,
        seal: usize,
        path: &Context<'_>,
        queries: (
            &mut [Option<bool>; E],
            &mut [Option<bool>; E],
            &mut ControlledReuse<E>,
        ),
    ) -> Result<bool, Scope> {
        let (heads, prefixes, reuse) = queries;
        let mut head = body.start;
        let end = body.start + body.source.event_count();
        let mut found = false;
        while head < end {
            head = self.controlled_next_head(body, head, heads, &mut reuse.next_head);
            if head == end {
                break;
            }
            found = true;
            match self.controlled_head_retirement(
                body,
                owner,
                head,
                seal,
                path,
                (&mut *prefixes, &mut reuse.no_restore),
            ) {
                Ok(true) => (),
                other => return other,
            }
            head += 1;
        }
        Ok(found)
    }

    // A good final seal never covers an earlier unsealed resource loan.
    const fn controlled_seal_for(
        &self,
        body: &Body<'_>,
        coordinator: u8,
        owner: u8,
        departure: usize,
        path: &Context<'_>,
        queries: (
            &mut [Option<bool>; E],
            &mut [Option<bool>; E],
            &mut ControlledReuse<E>,
        ),
    ) -> Result<bool, Scope> {
        let (heads, prefixes, reuse) = queries;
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
                match self.controlled_heads_before(
                    body,
                    coordinator,
                    seal,
                    path,
                    (&mut *heads, &mut *prefixes, &mut *reuse),
                ) {
                    Ok(true) => return Ok(true),
                    Ok(false) => (),
                    Err(scope) => return Err(scope),
                }
            }
            seal = self.next_receiver_candidate(seal);
        }
        Ok(false)
    }

    #[cfg(hibana_profile)]
    pub(super) const fn nullable_controlled_receipts(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        heads: &mut [Option<bool>; E],
        origins: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        let mut catalogue_known = false;
        let mut reuse = ControlledReuse::new();
        self.nullable_controlled_receipts_with_catalogue(
            body,
            path,
            heads,
            origins,
            prefixes,
            &mut catalogue_known,
            &mut reuse,
        )
    }

    pub(super) const fn nullable_controlled_receipts_with_catalogue(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        heads: &mut [Option<bool>; E],
        origins: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
        catalogue_known: &mut bool,
        reuse: &mut ControlledReuse<E>,
    ) -> Result<bool, Scope> {
        let owner = match self.entry_owner(body, body.key, path) {
            Ok(owner) => owner,
            Err(scope) => return Err(scope),
        };
        let Some(coordinator) =
            self.controlled_cached_coordinator(body, heads, &mut reuse.coordinator)
        else {
            return Ok(false);
        };
        if coordinator == owner {
            return Ok(false);
        }
        // A successful parent catalogue resolved every presence query it
        // used. Refinement preserves those answers; all its origin writes
        // remain in the shared append-only memo. Replaying it is a no-op.
        // Owner/coordinator checks above and all later path checks remain.
        if !*catalogue_known {
            match self.controlled_catalogue(body, coordinator, path, origins) {
                Ok(true) => *catalogue_known = true,
                other => return other,
            }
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
                    if self.controlled_event_nonrepeating(event) && self.before(event, body.start) {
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
                        (&mut *heads, &mut *prefixes, &mut *reuse),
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
    }
}

#[cfg(all(test, hibana_repo_tests))]
#[path = "controlled_cache_tests.rs"]
mod cache_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "controlled_transfer_tests.rs"]
mod transfer_tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "nonrepeating_index_tests.rs"]
mod nonrepeating_index_tests;

// cfg-only observation of the original const predicates. No row is changed.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn inspect_controlled_event(
        &self,
        event: usize,
    ) -> crate::g::profiling::ControlledEventInspection {
        let message = self.message_at(event);
        let pair = self.events[event];
        crate::g::profiling::ControlledEventInspection {
            event,
            from: (message.from.component, message.from.role),
            to: (message.to.component, message.to.role),
            label: message.label,
            actor_refs: [pair.sender.0, pair.receiver.0],
        }
    }

    pub(in crate::g::source::ownership::actors::reentry) fn inspect_controlled(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
    ) -> crate::g::profiling::ControlledInspection {
        use crate::g::profiling::ControlledInspection;
        let mut heads = [None; E];
        let mut origins = [None; E];
        let mut prefixes = [None; E];
        let coordinator = self.controlled_coordinator(body, &mut heads);
        let owner = self.entry_owner(body, body.key, path).ok();
        let mut result = ControlledInspection {
            coordinator,
            original_result: self
                .nullable_controlled_receipts(body, path, &mut heads, &mut origins, &mut prefixes)
                .ok(),
            catalogue: coordinator.and_then(|owner| {
                self.controlled_catalogue(body, owner, path, &mut origins)
                    .ok()
            }),
            first_origin_failure: None,
            first_sink_failure: None,
            first_unsealed_departure: None,
            departure_nonrepeating: None,
            departure_after_body: None,
            last_candidate_seal: None,
            first_unretired_head: None,
        };
        let Some(coordinator) = coordinator else {
            return result;
        };
        let end = body.start + body.source.event_count();
        for event in body.start..end {
            if self.present_at(event, path).ok() != Some(true) {
                continue;
            }
            if result.first_origin_failure.is_none()
                && !self.controlled_origin(body, coordinator, event)
            {
                result.first_origin_failure = Some(self.inspect_controlled_event(event));
            }
            if result.first_sink_failure.is_none()
                && self
                    .controlled_sink(
                        body,
                        coordinator,
                        event,
                        path,
                        &mut [false; E],
                        &mut [None; E],
                    )
                    .ok()
                    == Some(false)
            {
                result.first_sink_failure = Some(self.inspect_controlled_event(event));
            }
        }
        let Some(owner) = owner else { return result };
        let mut departure = self.transfers_from(0);
        while departure < self.events.len() {
            if matches!(self.message_at(departure).payload,
                Payload::Endpoint(key) if key.same(body.key))
                && !(body.start <= departure && departure < end)
            {
                let actors = self.controlled_actors(departure);
                let outgoing = actors.is_none_or(|[from, to]| from == owner && to != owner);
                let preceding = Self::controlled_nonrepeating(self.root, 0, departure)
                    && self.before(departure, body.start);
                let nonrepeating = Self::controlled_nonrepeating(self.root, 0, departure);
                let after = self.controlled_prefix(body, departure);
                let sealed = self
                    .controlled_seal_for(
                        body,
                        coordinator,
                        owner,
                        departure,
                        path,
                        (&mut heads, &mut prefixes, &mut ControlledReuse::new()),
                    )
                    .ok();
                if outgoing
                    && !preceding
                    && (actors.is_none() || !nonrepeating || !after || sealed == Some(false))
                {
                    result.first_unsealed_departure =
                        Some(self.inspect_controlled_event(departure));
                    result.departure_nonrepeating = Some(nonrepeating);
                    result.departure_after_body = Some(after);
                    // Read every original matching wire; keep the last so a
                    // late real closure is not hidden by an earlier work EOF.
                    for seal in end..departure {
                        let message = self.message_at(seal);
                        if !message.from.same(message.to)
                            && matches!(message.payload, Payload::Wire { .. })
                            && Self::controlled_nonrepeating(self.root, 0, seal)
                            && self.controlled_prefix(body, seal)
                            && self.controlled_required((departure, departure + 1), seal)
                            && self.controlled_hard_edge(seal, departure)
                            && self.controlled_actors(seal) == Some([coordinator, owner])
                        {
                            result.last_candidate_seal = Some(self.inspect_controlled_event(seal));
                            result.first_unretired_head = (body.start..end)
                                .find(|&head| {
                                    self.controlled_head(body.start, head)
                                        && self
                                            .controlled_head_retirement(
                                                body,
                                                coordinator,
                                                head,
                                                seal,
                                                path,
                                                (&mut prefixes, &mut [None; E]),
                                            )
                                            .ok()
                                            == Some(false)
                                })
                                .map(|head| self.inspect_controlled_event(head));
                        }
                    }
                    break;
                }
            }
            departure = self.next_transfer[departure] as usize;
        }
        result
    }
}

// cfg-only shadow of the original controlled-receipt fallback. Each phase
// invokes the original helper or a separately checked observation replay;
// the caller compares the exact
// Result<Bool,Scope> and all three scratch-array deltas with the original.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    // Original dense seal search retained only for exact-result observation.
    // The shadow below compares this result and all scratch-array writes with
    // the indexed production path. No predicate or ordering is changed here.
    fn profile_dense_seal_for(
        &self,
        body: &Body<'_>,
        coordinator: u8,
        owner: u8,
        departure: usize,
        path: &Context<'_>,
        queries: (&mut [Option<bool>; E], &mut [Option<bool>; E]),
    ) -> Result<bool, Scope> {
        let (heads, prefixes) = queries;
        let mut seal = body.start + body.source.event_count();
        while seal < departure {
            let message = self.message_at(seal);
            if !message.from.same(message.to)
                && matches!(message.payload, Payload::Wire { .. })
                && matches!(self.controlled_actors(seal),
                    Some([sender, receiver]) if sender == coordinator && receiver == owner)
                && Self::controlled_nonrepeating(self.root, 0, seal)
                && self.controlled_cached_prefix(body, seal, prefixes)
                && self.controlled_required((departure, departure + 1), seal)
                && self.controlled_hard_edge(seal, departure)
            {
                match self.profile_full_transfer_heads_before(
                    body,
                    coordinator,
                    seal,
                    path,
                    heads,
                    prefixes,
                ) {
                    Ok(true) => return Ok(true),
                    Ok(false) => (),
                    Err(scope) => return Err(scope),
                }
            }
            seal += 1;
        }
        Ok(false)
    }

    pub(super) fn profile_controlled_shadow(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        queries: (
            &mut [Option<bool>; E],
            &mut [Option<bool>; E],
            &mut [Option<bool>; E],
        ),
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        use crate::g::profiling::OriginCostPhase::{
            ControlledCatalogue, ControlledCoordinator, ControlledEntryOwner, ControlledSeal,
        };
        let (heads, origins, prefixes) = queries;
        Self::profile_origin_boundary(
            body,
            ControlledEntryOwner,
            true,
            None,
            (usize::MAX, usize::MAX),
            observe,
        );
        let owner_result = self.entry_owner(body, body.key, path);
        Self::profile_origin_boundary(
            body,
            ControlledEntryOwner,
            false,
            owner_result.ok().map(|_| true),
            (usize::MAX, usize::MAX),
            observe,
        );
        let owner = match owner_result {
            Ok(owner) => owner,
            Err(scope) => return Err(scope),
        };
        Self::profile_origin_boundary(
            body,
            ControlledCoordinator,
            true,
            None,
            (usize::MAX, usize::MAX),
            observe,
        );
        let coordinator_result = self.controlled_coordinator(body, heads);
        Self::profile_origin_boundary(
            body,
            ControlledCoordinator,
            false,
            Some(coordinator_result.is_some()),
            (usize::MAX, usize::MAX),
            observe,
        );
        let Some(coordinator) = coordinator_result else {
            return Ok(false);
        };
        if coordinator == owner {
            return Ok(false);
        }
        Self::profile_origin_boundary(
            body,
            ControlledCatalogue,
            true,
            None,
            (usize::MAX, usize::MAX),
            observe,
        );
        let mut reference_origins = *origins;
        let catalogue = self.profile_catalogue_shadow(body, coordinator, path, origins, observe);
        Self::profile_origin_boundary(
            body,
            ControlledCatalogue,
            false,
            catalogue.ok(),
            (usize::MAX, usize::MAX),
            observe,
        );
        let reference_catalogue =
            self.controlled_catalogue(body, coordinator, path, &mut reference_origins);
        assert_eq!(catalogue, reference_catalogue);
        assert_eq!(*origins, reference_origins);
        match catalogue {
            Ok(true) => (),
            other => return other,
        }
        let end = body.start + body.source.event_count();
        let mut event = self.transfers_from(0);
        let mut found = false;
        while event < self.events.len() {
            if matches!(self.message_at(event).payload,
                Payload::Endpoint(actual) if actual.same(body.key))
                && !(body.start <= event && event < end)
            {
                match self.present_at(event, path) {
                    Ok(true) => (),
                    Ok(false) => {
                        event = self.next_transfer[event] as usize;
                        continue;
                    }
                    Err(scope) => return Err(scope),
                }
                let Some([sender, receiver]) = self.controlled_actors(event) else {
                    return Ok(false);
                };
                if sender == owner && receiver != owner {
                    if Self::controlled_nonrepeating(self.root, 0, event)
                        && self.before(event, body.start)
                    {
                        event = self.next_transfer[event] as usize;
                        continue;
                    }
                    if !Self::controlled_nonrepeating(self.root, 0, event)
                        || !self.controlled_cached_prefix(body, event, prefixes)
                    {
                        return Ok(false);
                    }
                    Self::profile_origin_boundary(
                        body,
                        ControlledSeal,
                        true,
                        None,
                        (usize::MAX, usize::MAX),
                        observe,
                    );
                    self.profile_receiver_start(
                        body,
                        owner,
                        body.start + body.source.event_count(),
                        crate::g::profiling::OriginCostPhase::ReceiverSealStart,
                        observe,
                    );
                    let seal = self.profile_dense_seal_for(
                        body,
                        coordinator,
                        owner,
                        event,
                        path,
                        (&mut *heads, &mut *prefixes),
                    );
                    Self::profile_origin_boundary(
                        body,
                        ControlledSeal,
                        false,
                        seal.ok(),
                        (usize::MAX, usize::MAX),
                        observe,
                    );
                    match seal {
                        Ok(true) => (),
                        other => return other,
                    }
                    found = true;
                }
            }
            event = self.next_transfer[event] as usize;
        }
        Ok(found)
    }
}
// cfg-only exact shadow of the original controlled catalogue.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn profile_catalogue_head(
        &self,
        body: &Body<'_>,
        event: usize,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
        use crate::g::profiling::OriginCostPhase::ControlledCatalogueHead;
        Self::profile_origin_boundary(
            body,
            ControlledCatalogueHead,
            true,
            None,
            (event, usize::MAX),
            observe,
        );
        let head = self.controlled_head(body.start, event);
        Self::profile_origin_boundary(
            body,
            ControlledCatalogueHead,
            false,
            Some(head),
            (event, usize::MAX),
            observe,
        );
        head
    }

    // Exact original uncached origin algorithm; observational replay only.
    // Its head timings are not added to the direct cold-query timer below.
    fn profile_catalogue_origin_raw(
        &self,
        body: &Body<'_>,
        owner: u8,
        target: usize,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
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
            let seed = sender == owner && self.profile_catalogue_head(body, event, observe);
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

    fn profile_catalogue_presence(
        &self,
        body: &Body<'_>,
        event: usize,
        path: &Context<'_>,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        use crate::g::profiling::OriginCostPhase::ControlledCataloguePresence;
        Self::profile_origin_boundary(
            body,
            ControlledCataloguePresence,
            true,
            None,
            (event, usize::MAX),
            observe,
        );
        let present = self.present_at(event, path);
        Self::profile_origin_boundary(
            body,
            ControlledCataloguePresence,
            false,
            present.ok(),
            (event, usize::MAX),
            observe,
        );
        present
    }

    fn profile_catalogue_origin(
        &self,
        body: &Body<'_>,
        owner: u8,
        event: usize,
        origins: &mut [Option<bool>; E],
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
        use crate::g::profiling::OriginCostPhase::{
            ControlledCatalogueOriginCold, ControlledCatalogueOriginWarm,
        };
        let warm = origins[event].is_some();
        let phase = if warm {
            ControlledCatalogueOriginWarm
        } else {
            ControlledCatalogueOriginCold
        };
        Self::profile_origin_boundary(body, phase, true, None, (event, usize::MAX), observe);
        let origin = self.controlled_cached_origin(body, owner, event, origins);
        Self::profile_origin_boundary(
            body,
            phase,
            false,
            Some(origin),
            (event, usize::MAX),
            observe,
        );
        if !warm {
            assert_eq!(
                origin,
                self.profile_catalogue_origin_raw(body, owner, event, observe)
            );
        }
        origin
    }

    // Original reverse scan, with only its pure presence calls observed.
    fn profile_catalogue_sink(
        &self,
        body: &Body<'_>,
        owner: u8,
        target: usize,
        path: &Context<'_>,
        sinks: &mut [bool; E],
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        let mut known = [usize::MAX; 256];
        let mut end = body.start + body.source.event_count();
        while target < end {
            end -= 1;
            let event = end;
            match self.profile_catalogue_presence(body, event, path, observe) {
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

    fn profile_catalogue_shadow(
        &self,
        body: &Body<'_>,
        owner: u8,
        path: &Context<'_>,
        origins: &mut [Option<bool>; E],
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        let mut event = body.start;
        let end = body.start + body.source.event_count();
        while event < end {
            match self.profile_catalogue_presence(body, event, path, observe) {
                Ok(true) => break,
                Ok(false) => event += 1,
                Err(scope) => return Err(scope),
            }
        }
        if event == end {
            return Ok(true);
        }
        if !self.profile_catalogue_origin(body, owner, event, origins, observe) {
            return Ok(false);
        }
        let mut sinks = [false; E];
        use crate::g::profiling::OriginCostPhase::ControlledCatalogueSink;
        Self::profile_origin_boundary(
            body,
            ControlledCatalogueSink,
            true,
            None,
            (event, usize::MAX),
            observe,
        );
        let mut reference_sinks = sinks;
        let reference_sink = self.controlled_sink(
            body,
            owner,
            event,
            path,
            &mut reference_sinks,
            &mut [None; E],
        );
        Self::profile_origin_boundary(
            body,
            ControlledCatalogueSink,
            false,
            reference_sink.ok(),
            (event, usize::MAX),
            observe,
        );
        let sink = self.profile_catalogue_sink(body, owner, event, path, &mut sinks, observe);
        assert_eq!(sink, reference_sink);
        assert_eq!(sinks, reference_sinks);
        match sink {
            Ok(true) => (),
            other => return other,
        }
        event += 1;
        while event < end {
            match self.profile_catalogue_presence(body, event, path, observe) {
                Ok(true) => (),
                Ok(false) => {
                    event += 1;
                    continue;
                }
                Err(scope) => return Err(scope),
            }
            if !self.profile_catalogue_origin(body, owner, event, origins, observe) {
                return Ok(false);
            }
            if !sinks[event] {
                return Ok(false);
            }
            event += 1;
        }
        Ok(true)
    }
}

// Original full-transfer callbacks, only for exact compiler comparisons.
#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
impl<const E: usize> Checker<'_, E> {
    fn profile_full_transfer_no_restore(
        &self,
        body: &Body<'_>,
        key: EndpointKey,
        owner: u8,
        departure: usize,
    ) -> bool {
        let end = body.start + body.source.event_count();
        let mut event = self.transfers_from(0);
        while event < self.events.len() {
            if matches!(self.message_at(event).payload, Payload::Endpoint(actual) if actual.same(key))
                && !(body.start <= event && event < end)
                && !(Self::controlled_nonrepeating(self.root, 0, event)
                    && self.before(event, departure))
            {
                let Some([_, receiver]) = self.controlled_actors(event) else {
                    return false;
                };
                if receiver == owner {
                    return false;
                }
            }
            event = self.next_transfer[event] as usize;
        }
        true
    }

    fn profile_full_transfer_head_retirement(
        &self,
        body: &Body<'_>,
        owner: u8,
        head: usize,
        seal: usize,
        path: &Context<'_>,
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        let key = self.message_at(head).from;
        let mut departure = self.transfers_from(body.start + body.source.event_count());
        while departure < seal {
            if matches!(self.message_at(departure).payload,
                Payload::Endpoint(actual) if actual.same(key))
                && matches!(self.controlled_actors(departure),
                    Some([sender, receiver]) if sender == owner && receiver != owner)
                && Self::controlled_nonrepeating(self.root, 0, departure)
                && self.controlled_cached_prefix(body, departure, prefixes)
                && self.controlled_hard_edge(departure, seal)
                && self.profile_full_transfer_no_restore(body, key, owner, departure)
            {
                // This real departure belongs to the selected closing path;
                // the no-restore check above retains every original path.
                match self.present_at(departure, path) {
                    Ok(true) => return Ok(true),
                    Ok(false) => (),
                    Err(scope) => return Err(scope),
                }
            }
            departure = self.next_transfer[departure] as usize;
        }
        Ok(false)
    }

    fn profile_full_transfer_heads_before(
        &self,
        body: &Body<'_>,
        owner: u8,
        seal: usize,
        path: &Context<'_>,
        heads: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        let mut head = body.start;
        let end = body.start + body.source.event_count();
        let mut found = false;
        while head < end {
            if self.controlled_cached_head(body.start, head, heads) {
                found = true;
                match self
                    .profile_full_transfer_head_retirement(body, owner, head, seal, path, prefixes)
                {
                    Ok(true) => (),
                    other => return other,
                }
            }
            head += 1;
        }
        Ok(found)
    }
}
// Exact full-domain oracle comparison and explicitly counted recursive work.
// These counts describe this diagnostic's query set, not total compile time.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn profile_original_nonrepeating_steps(
        source: &Source<'_>,
        start: usize,
        event: usize,
    ) -> (bool, usize) {
        if event < start || event >= start + source.event_count() {
            return (false, 1);
        }
        match source {
            Source::Send(_) => (true, 1),
            Source::Roll(_, _) => (false, 1),
            Source::Seq(left, right, _)
            | Source::Par(left, right, _)
            | Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let (result, steps) = if event < split {
                    Self::profile_original_nonrepeating_steps(left, start, event)
                } else {
                    Self::profile_original_nonrepeating_steps(right, split, event)
                };
                (result, steps + 1)
            }
        }
    }

    fn profile_indexing_walk_nodes(source: &Source<'_>) -> usize {
        match source {
            Source::Send(_) => 1,
            Source::Roll(body, _) => 1 + Self::profile_indexing_walk_nodes(body),
            Source::Seq(left, right, _)
            | Source::Par(left, right, _)
            | Source::Route { left, right, .. } => {
                1 + Self::profile_indexing_walk_nodes(left)
                    + Self::profile_indexing_walk_nodes(right)
            }
        }
    }

    pub(in crate::g::source::ownership::actors::reentry) fn compare_nonrepeating_index(
        &self,
    ) -> crate::g::profiling::NonrepeatingIndex {
        let mut result = crate::g::profiling::NonrepeatingIndex {
            stored_rows: self.events.len(),
            indexing_walk_nodes: Self::profile_indexing_walk_nodes(self.root),
            padding_rows: E - self.events.len(),
            ..Default::default()
        };
        let queries = (0..self.events.len()).chain([self.events.len(), E, usize::MAX]);
        for event in queries {
            let original = Self::controlled_nonrepeating(self.root, 0, event);
            let (counted, steps) = Self::profile_original_nonrepeating_steps(self.root, 0, event);
            assert_eq!(original, counted, "counted original differs at {event}");
            assert_eq!(
                self.controlled_event_nonrepeating(event),
                original,
                "nonrepeating source column differs at {event}"
            );
            result.checked_queries += 1;
            result.recursive_node_visits += steps;
            if event < self.events.len() {
                result.index_reads += 1;
                result.nonrepeating_rows += usize::from(original);
            }
        }
        assert!(
            self.nonrepeating[self.events.len()..]
                .iter()
                .all(|bit| !bit)
        );
        result
    }
}
