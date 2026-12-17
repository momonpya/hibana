//! Conservative first-entry knowledge for an explicitly zero-minimum roll.
//!
//! Every selected incoming operation on the queried full Endpoint key has
//! a checked body-internal path from a real action of its entry owner. The
//! path consists of accepted send -> actual receive -> later accepted send.
//! This is construction scratch, never a resident owner/progress table.
//! NullableZeroCut proves the complete-catalogue and accepted/publication
//! observation rule; a clear local bitmap by itself is never that rule.

#[cfg(any(hibana_profile, all(test, hibana_repo_tests)))]
use super::Source;
use super::{Arm, Body, Checker, Context, Scope};

#[path = "nullable/controlled.rs"]
mod controlled;

// Pure query reuse for one immutable Body/full-key nullable DFS. A departure
// fixes its complete payload key and concrete sender under the existing
// caller guards. These tables never become resident protocol state.
pub(super) struct ControlledReuse<const E: usize> {
    coordinator: Option<Option<u8>>,
    no_restore: [Option<bool>; E],
    next_head: [Option<usize>; E],
}

impl<const E: usize> ControlledReuse<E> {
    const fn new() -> Self {
        Self {
            coordinator: None,
            no_restore: [None; E],
            next_head: [None; E],
        }
    }
}

/// A parent may not disappear inside an optional inner visit while its child
/// remains selected. NullableHardOrigins proves that this original-source
/// ancestor check excludes nullable-prefix discharge of a witness edge.
#[cfg(hibana_profile)]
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

impl<const E: usize> Checker<'_, E> {
    // NullableIntervalIndex: nested nullable ancestors form nested intervals,
    // so their conjunction is membership in the innermost one. No ancestor
    // admits every after, including outside the root. Body-local callers
    // establish that both ordinals are inside that same actual Body subtree.
    const fn same_nullable_context(&self, before: usize, after: usize) -> bool {
        if before >= self.root.event_count() {
            return true;
        }
        let (start, stop) = self.nullable_context[before];
        stop == 0 || (start as usize <= after && after < stop as usize)
    }

    /// Recheck the finite witness independently of its forward search. All
    /// ordinals remain in this exact body and selected original source path.
    const fn nullable_owner_chain(
        &self,
        body: &Body<'_>,
        owner: u8,
        mut current: usize,
        parents: &[u16; E],
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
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
                    && self.same_nullable_context(current, target));
            }
            if prior < body.start
                || prior >= current
                || !self.before(prior, current)
                || !self.same_nullable_context(prior, current)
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

    const fn nullable_origins_on_path(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let owner = match self.entry_owner(body, body.key, path) {
            Ok(owner) => owner,
            Err(scope) => return Err(scope),
        };
        let end = body.start + body.source.event_count();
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
                            && self.same_nullable_context(prior, event)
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
    }

    pub(super) const fn nullable_selected_origins(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
    ) -> bool {
        // These three pure-query tables belong to this one immutable Body and
        // full-key call. Only the existing recursive path enumeration shares
        // them. The coordinator is fixed by the original source heads.
        self.nullable_origins_with_queries(
            body,
            selections,
            &mut [None; E],
            &mut [None; E],
            &mut [None; E],
            (false, false),
            &mut ControlledReuse::new(),
        )
    }

    const fn nullable_origins_with_queries(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
        heads: &mut [Option<bool>; E],
        origins: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
        (mut catalogue_known, mut origin_failed): (bool, bool),
        reuse: &mut ControlledReuse<E>,
    ) -> bool {
        let path = Context::from_source_slots(selections);
        let ordinary = if origin_failed {
            Ok(false)
        } else {
            self.nullable_origins_on_path(body, &path)
        };
        let knowledge = match ordinary {
            // The ordinary owner-origin path remains unchanged. Only its
            // concrete false result may use the separate proved terminal
            // receipt certificate; unresolved paths are still enumerated.
            Ok(false) => {
                // OriginFailureRefinement: with concrete actors and this
                // exact cached entry owner, the completed query reads the
                // path only through presence. Its false result survives
                // either child refinement; all query scratch was local.
                origin_failed = origin_failed
                    || (self.constant_actor_count.is_some()
                        && body.entry_owners.get(body.key).is_some());
                self.nullable_controlled_receipts_with_catalogue(
                    body,
                    &path,
                    heads,
                    origins,
                    prefixes,
                    &mut catalogue_known,
                    reuse,
                )
            }
            other => other,
        };
        let scope = match knowledge {
            Ok(result) => return result,
            Err(scope) => scope,
        };
        let slot = scope.split as usize;
        assert!(selections[slot].is_none());
        selections[slot] = Some(Arm::Left);
        // ControlledCatalogueRefinement: each child refines this path and
        // inherits only this parent's complete catalogue and origin facts.
        // A fact discovered by the left child never reaches its sibling.
        let mut valid = self.nullable_origins_with_queries(
            body,
            selections,
            heads,
            origins,
            prefixes,
            (catalogue_known, origin_failed),
            reuse,
        );
        if valid {
            selections[slot] = Some(Arm::Right);
            valid = self.nullable_origins_with_queries(
                body,
                selections,
                heads,
                origins,
                prefixes,
                (catalogue_known, origin_failed),
                reuse,
            );
        }
        selections[slot] = None;
        valid
    }
}

// cfg-only observation of the indexed query, not an admission rule or cache.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn profile_receiver_start(
        &self,
        body: &Body<'_>,
        receiver: u8,
        begin: usize,
        phase: crate::g::profiling::OriginCostPhase,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> usize {
        use crate::g::profiling::{OriginCostRecord, ReceiverStartWork};
        assert!(begin <= self.events.len());
        Self::profile_origin_boundary(body, phase, true, None, (receiver as usize, begin), observe);
        let indexed = self.constant_actor_count.is_some();
        let first = if indexed {
            self.first_receiver[receiver as usize] as usize
        } else {
            begin
        };
        let mut candidate = first;
        let mut link_hops = 0;
        if indexed {
            while candidate < begin {
                candidate = self.next_receiver[candidate] as usize;
                link_hops += 1;
            }
        }
        assert_eq!(candidate, self.first_receiver_candidate(receiver, begin));
        observe(OriginCostRecord {
            range: (body.start, body.start + body.source.event_count()),
            key: (body.key.component, body.key.role),
            phase,
            entering: false,
            accepted: Some(candidate < self.events.len()),
            operands: (receiver as usize, begin),
            receiver_start: Some(ReceiverStartWork {
                receiver,
                begin,
                first,
                candidate,
                link_hops,
                indexed,
            }),
        });
        candidate
    }

    // Literal production ordinary-origin loop; the only query substitution is
    // the read-only receiver-start wrapper above. Its Result/Scope is compared
    // with production and the retained original dense replay by the caller.
    fn profile_receiver_origin_path(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        let owner = match self.entry_owner(body, body.key, path) {
            Ok(owner) => owner,
            Err(scope) => return Err(scope),
        };
        let end = body.start + body.source.event_count();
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
                    let mut prior = self.profile_receiver_start(
                        body,
                        sender,
                        body.start,
                        crate::g::profiling::OriginCostPhase::ReceiverOriginStart,
                        observe,
                    );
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
            if message.to.same(body.key) {
                match self.nullable_owner_chain(body, owner, event, &parents, path) {
                    Ok(true) => (),
                    other => return other,
                }
            }
            event += 1;
        }
        Ok(true)
    }
}

#[cfg(all(test, hibana_repo_tests))]
#[path = "nullable/tests.rs"]
mod tests;

#[cfg(all(test, hibana_repo_tests))]
#[path = "nullable/receiver_index_tests.rs"]
mod receiver_index_tests;

// cfg-only copies for observation. Every path/chain result is compared with
// its untouched original after the timed boundary. No runtime logic changes.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    fn profile_origin_boundary(
        body: &Body<'_>,
        phase: crate::g::profiling::OriginCostPhase,
        entering: bool,
        accepted: Option<bool>,
        operands: (usize, usize),
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) {
        observe(crate::g::profiling::OriginCostRecord {
            range: (body.start, body.start + body.source.event_count()),
            key: (body.key.component, body.key.role),
            phase,
            entering,
            accepted,
            operands,
            receiver_start: None,
        });
    }

    fn profile_origin_context(
        body: &Body<'_>,
        before: usize,
        after: usize,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
        use crate::g::profiling::OriginCostPhase::Context;
        Self::profile_origin_boundary(body, Context, true, None, (before, after), observe);
        let result = same_nullable_context(body.source, body.start, before, after);
        Self::profile_origin_boundary(body, Context, false, Some(result), (before, after), observe);
        result
    }

    fn profile_origin_owner_chain(
        &self,
        body: &Body<'_>,
        owner: u8,
        original: usize,
        state: (&[u16; E], &Context<'_>),
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        use crate::g::profiling::OriginCostPhase::OwnerChain;
        let (parents, path) = state;
        Self::profile_origin_boundary(
            body,
            OwnerChain,
            true,
            None,
            (usize::MAX, usize::MAX),
            observe,
        );
        let result = (|| {
            let mut current = original;
            let target = current;
            let end = body.start + body.source.event_count();
            let mut remaining = body.source.event_count();
            while remaining != 0 {
                remaining -= 1;
                if current < body.start || current >= end {
                    return Ok(false);
                }
                let message = self.message_at(current);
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
                    return Ok(sender == owner
                        && (current == target || self.before(current, target))
                        && Self::profile_origin_context(body, current, target, observe));
                }
                if prior < body.start
                    || prior >= current
                    || !self.before(prior, current)
                    || !Self::profile_origin_context(body, prior, current, observe)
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
        })();
        Self::profile_origin_boundary(
            body,
            OwnerChain,
            false,
            result.ok(),
            (usize::MAX, usize::MAX),
            observe,
        );
        assert_eq!(
            result,
            self.nullable_owner_chain(body, owner, original, parents, path)
        );
        result
    }

    fn profile_original_origin_path(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> Result<bool, Scope> {
        use crate::g::profiling::OriginCostPhase::OriginalPath;
        Self::profile_origin_boundary(
            body,
            OriginalPath,
            true,
            None,
            (usize::MAX, usize::MAX),
            observe,
        );
        let result = (|| {
            let owner = match self.entry_owner(body, body.key, path) {
                Ok(owner) => owner,
                Err(scope) => return Err(scope),
            };
            let end = body.start + body.source.event_count();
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
                        let mut prior = body.start;
                        while prior < event {
                            if parents[prior] != u16::MAX
                                && self.before(prior, event)
                                && Self::profile_origin_context(body, prior, event, observe)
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
                            prior += 1;
                        }
                    }
                }
                if message.to.same(body.key) {
                    match self.profile_origin_owner_chain(
                        body,
                        owner,
                        event,
                        (&parents, path),
                        observe,
                    ) {
                        Ok(true) => (),
                        other => return other,
                    }
                }
                event += 1;
            }
            Ok(true)
        })();
        Self::profile_origin_boundary(
            body,
            OriginalPath,
            false,
            result.ok(),
            (usize::MAX, usize::MAX),
            observe,
        );
        use crate::g::profiling::OriginCostPhase::OriginalReference;
        Self::profile_origin_boundary(
            body,
            OriginalReference,
            true,
            None,
            (usize::MAX, usize::MAX),
            observe,
        );
        let reference = self.nullable_origins_on_path(body, path);
        Self::profile_origin_boundary(
            body,
            OriginalReference,
            false,
            reference.ok(),
            (usize::MAX, usize::MAX),
            observe,
        );
        assert_eq!(result, reference);
        assert_eq!(
            reference,
            self.profile_receiver_origin_path(body, path, observe)
        );
        result
    }

    pub(super) fn profile_nullable_origins(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
        let initial = *selections;
        let result = self.profile_nullable_origin_paths(
            body,
            selections,
            (&mut [None; E], &mut [None; E], &mut [None; E]),
            observe,
        );
        assert_eq!(*selections, initial);
        assert_eq!(result, self.nullable_selected_origins(body, selections));
        assert_eq!(*selections, initial);
        result
    }

    fn profile_nullable_origin_paths(
        &self,
        body: &Body<'_>,
        selections: &mut [Option<Arm>; E],
        queries: (
            &mut [Option<bool>; E],
            &mut [Option<bool>; E],
            &mut [Option<bool>; E],
        ),
        observe: &mut dyn FnMut(crate::g::profiling::OriginCostRecord),
    ) -> bool {
        use crate::g::profiling::OriginCostPhase::ControlledFallback;
        let (heads, origins, prefixes) = queries;
        let path = Context::from_source_slots(selections);
        let knowledge = match self.profile_original_origin_path(body, &path, observe) {
            Ok(false) => {
                let mut shadow_heads = *heads;
                let mut shadow_origins = *origins;
                let mut shadow_prefixes = *prefixes;
                Self::profile_origin_boundary(
                    body,
                    ControlledFallback,
                    true,
                    None,
                    (usize::MAX, usize::MAX),
                    observe,
                );
                let result =
                    self.nullable_controlled_receipts(body, &path, heads, origins, prefixes);
                Self::profile_origin_boundary(
                    body,
                    ControlledFallback,
                    false,
                    result.ok(),
                    (usize::MAX, usize::MAX),
                    observe,
                );
                let shadow = self.profile_controlled_shadow(
                    body,
                    &path,
                    (&mut shadow_heads, &mut shadow_origins, &mut shadow_prefixes),
                    observe,
                );
                assert_eq!(shadow, result);
                assert_eq!(*heads, shadow_heads);
                assert_eq!(*origins, shadow_origins);
                assert_eq!(*prefixes, shadow_prefixes);
                result
            }
            other => other,
        };
        let scope = match knowledge {
            Ok(result) => return result,
            Err(scope) => scope,
        };
        let slot = scope.split as usize;
        assert!(selections[slot].is_none());
        selections[slot] = Some(Arm::Left);
        let mut valid = self.profile_nullable_origin_paths(
            body,
            selections,
            (&mut *heads, &mut *origins, &mut *prefixes),
            observe,
        );
        if valid {
            selections[slot] = Some(Arm::Right);
            valid = self.profile_nullable_origin_paths(
                body,
                selections,
                (heads, origins, prefixes),
                observe,
            );
        }
        selections[slot] = None;
        valid
    }
}

// Observation bridges expose only the unchanged private original predicates.
#[cfg(hibana_profile)]
impl<const E: usize> Checker<'_, E> {
    pub(super) fn profile_cost_original_origin(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        self.nullable_origins_on_path(body, path)
    }
    pub(super) fn profile_cost_original_controlled(
        &self,
        body: &Body<'_>,
        path: &Context<'_>,
        heads: &mut [Option<bool>; E],
        origins: &mut [Option<bool>; E],
        prefixes: &mut [Option<bool>; E],
    ) -> Result<bool, Scope> {
        self.nullable_controlled_receipts(body, path, heads, origins, prefixes)
    }
}
