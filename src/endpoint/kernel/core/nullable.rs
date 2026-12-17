//! Admission for an explicitly nullable immutable source prefix.
//!
//! Structural predecessor discovery does not authorize a transport operation.
//! These checks read the existing affine headers, selected source rows and
//! pending commit plans. They never reset a visit or create completion credit.

use super::{
    CommitEventRow, OperationIo, OperationKernel, PendingIo, PreparedCommitDelta, PublicActiveOp,
    ScopeId, SendState, Transport,
};
use crate::eff::EventPayload;
use crate::global::role_program::RoleLocalDirection;
use crate::global::typestate::EventAdmissionError;

#[path = "nullable/terminal.rs"]
mod terminal;

#[path = "nullable/retained.rs"]
mod retained;

#[cfg(all(test, hibana_repo_tests))]
#[path = "nullable/tests.rs"]
mod tests;

#[derive(Clone, Copy)]
struct NullableInterval {
    first: usize,
    departure: usize,
    returned: usize,
}

impl<'r, T: Transport + 'r> OperationKernel<'_, 'r, T> {
    fn nullable_pending_matches(
        &self,
        mut matches: impl FnMut(Option<&PreparedCommitDelta>) -> bool,
    ) -> bool {
        let mut observed = |operation: &OperationIo<'r>| {
            let PendingIo::Send(SendState::Sending { pending }) = &operation.pending_io else {
                return false;
            };
            pending.transport.acceptance_may_be_unpublished()
                && matches(
                    pending
                        .commit_plan
                        .as_ref()
                        .map(|plan| &plan.proof.progress),
                )
        };
        if observed(self.operation) {
            return true;
        }
        for view in self.views.as_slice() {
            for operation in view.operations() {
                if core::ptr::eq(operation.state.get(), self.operation) {
                    continue;
                }
                // SAFETY: the current actor lease excludes another kernel;
                // the current mutable operation was excluded above.
                if observed(unsafe { &*operation.state.get() }) {
                    return true;
                }
            }
        }
        false
    }

    fn nullable_pending_in_body(&self, body: core::ops::Range<usize>) -> bool {
        self.nullable_pending_matches(|plan| {
            plan.and_then(PreparedCommitDelta::event)
                .is_none_or(|event| body.contains(&event.eff_index().dense_ordinal()))
        })
    }

    fn nullable_pending_reset_overlaps(&self, body: core::ops::Range<usize>) -> bool {
        let overlaps = |scope| {
            self.context
                .program
                .source_scope_bounds(scope)
                .is_none_or(|(first, _, stop)| first < body.end && body.start < stop)
        };
        self.nullable_pending_matches(|plan| {
            let Some(plan) = plan else { return true };
            if !plan.body_reentry().is_none() && overlaps(plan.body_reentry()) {
                return true;
            }
            for index in 0..plan.selected_routes().len() {
                if plan.route_is_fresh(index) {
                    let Some(row) = plan.selected_routes().get(&self.progress.cursor, index) else {
                        return true;
                    };
                    if overlaps(row.scope()) {
                        return true;
                    }
                }
            }
            false
        })
    }

    fn nullable_source_row_done(&self, event: usize, direction: RoleLocalDirection) -> bool {
        let cursor = &self.progress.cursor;
        (cursor.source_effect_start(event)..cursor.source_effect_start(event + 1)).any(|index| {
            cursor.event_row_at(index).is_some_and(|row| {
                row.effect().dense_ordinal() == event
                    && row.direction() == direction
                    && cursor.node_event_done_for_lane(index, row.atom().lane)
            })
        })
    }

    /// Membership in the complete source-head family already checked by
    /// nullable_interval. This query does not repeat its transfer/dominance
    /// certificate or assume that an unknown route has selected either arm.
    fn nullable_interval_has_head(&self, interval: NullableInterval, head: usize) -> bool {
        let program = &self.context.program;
        interval.first <= head
            && head < interval.departure
            && program.source_event_is_head(interval.first, head)
            && program
                .source_separating_route(head, interval.departure)
                .is_none()
    }

    fn nullable_interval_active(&self, interval: NullableInterval) -> bool {
        // A new accepted but unpublished H belongs to its prepared invocation.
        // Its old return bit is not the new invocation's receipt. Publication
        // applies the already prepared reset before the ordinary bit rule.
        self.nullable_pending_matches(|plan| {
            plan.and_then(PreparedCommitDelta::event)
                .is_none_or(|event| {
                    self.nullable_interval_has_head(interval, event.eff_index().dense_ordinal())
                })
        }) || (!self.nullable_source_row_done(interval.returned, RoleLocalDirection::Recv)
            && (interval.first..interval.departure).any(|head| {
                self.nullable_interval_has_head(interval, head)
                    && self.nullable_source_row_done(head, RoleLocalDirection::Send)
            }))
    }

    /// A sealed ordinary image has no endpoint transfer and uses logical
    /// event roles as its identity actor references. Explicit ownership rows
    /// retain their original lookup, including a missing row's failure.
    fn nullable_actor_references(&self, event: usize) -> Option<[u16; 2]> {
        let program = &self.context.program;
        if event >= program.columns.atom_count() {
            return None;
        }
        if program.has_actor_bindings() {
            return program.actor_binding_at(event);
        }
        let (from, to) = program.event_roles(event);
        Some([u16::from(from), u16::from(to)])
    }

    /// Resolve normalized physical owners in this actual source occurrence's
    /// context. An independent unknown decision never supplies an owner.
    fn nullable_concrete_actors(&self, event: usize) -> Option<[u8; 2]> {
        let program = &self.context.program;
        let [from, to] = self.nullable_actor_references(event)?;
        let mut selected = |scope| {
            program
                .source_route_arm_for_event(scope, event)
                .or_else(|| self.selected_arm_for_scope(scope))
        };
        Some([
            program.selected_actor(from, &mut selected)?,
            program.selected_actor(to, &mut selected)?,
        ])
    }

    fn nullable_source_potential(&self, event: usize) -> bool {
        let program = &self.context.program;
        for (scope, expected) in program.source_routes_for_event(event) {
            if self
                .selected_arm_for_scope(scope)
                .is_some_and(|selected| selected != expected)
            {
                return false;
            }
        }
        true
    }

    /// Unknown route state remains potential work, never a selected future
    /// sink. Current-path witnesses need every enclosing choice explicitly.
    fn nullable_source_selected(&self, event: usize) -> bool {
        let program = &self.context.program;
        for (scope, expected) in program.source_routes_for_event(event) {
            if self.selected_arm_for_scope(scope) != Some(expected) {
                return false;
            }
        }
        true
    }

    fn nullable_scope_uses(&self, scope: ScopeId, role: u8) -> bool {
        self.context.source_scope_uses(scope, role)
    }

    fn source_roll_allows_empty(&self, scope: ScopeId) -> bool {
        self.context
            .source_roll_allows_empty(scope, &self.progress.cursor)
    }

    fn nullable_roll_precedes(&self, scope: ScopeId, after: usize) -> bool {
        self.progress
            .cursor
            .nullable_roll_precedes(self.context.program, scope, after)
    }

    fn nullable_partial_resource(&self, scope: ScopeId, role: u8) -> bool {
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(scope) else {
            return false;
        };
        // A partial cut never changes ownership inside B. A nested R-using
        // repetition could have a different invocation from the current bits;
        // this initial sufficient subset leaves that case to actual completion.
        if (first..stop).any(|event| {
            self.nullable_source_potential(event) && program.event_endpoint(event) == Some(role)
        }) {
            return false;
        }
        for marker in 0..program.source_scope_marker_count() {
            let Some((child, start, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if child != scope
                && first <= start
                && end <= stop
                && (start..end).any(|event| {
                    let atom = program.event_atom_at(event);
                    self.nullable_source_potential(event)
                        && (atom.from == role
                            || atom.to == role
                            || atom.payload == EventPayload::Endpoint(role))
                })
            {
                return false;
            }
        }
        true
    }

    fn nullable_entry_owner_is_local(&self, scope: ScopeId, role: u8) -> Option<bool> {
        self.nullable_entry_owner_actor(scope, role)
            .map(|owner| owner == self.progress.cursor.role())
    }

    /// Exact head-family / loan / reverse-return source certificate. Keep the
    /// original whole-roll certificate first. A narrower certificate may use
    /// an immutable containing route arm when its head and both transfers have
    /// the same literal route context and the same direct enclosing roll.
    fn nullable_interval(&self, departure: usize) -> Option<NullableInterval> {
        let program = &self.context.program;
        let Some(role) = program.event_endpoint(departure) else {
            return None;
        };
        let [owner, borrower] = self.nullable_concrete_actors(departure)?;
        if owner == borrower || owner != self.progress.cursor.role() {
            return None;
        }
        let scope = program.source_roll_containing(departure, departure + 1)?;
        let (first, _, stop) = program.source_scope_bounds(scope)?;
        if let Some(interval) =
            self.nullable_interval_in_region(departure, scope, first..stop, role, [owner, borrower])
        {
            return Some(interval);
        }
        // The source iterator names actual containing arms using full scope
        // keys. No current choice is used to hide another possible head.
        for (route, arm) in program.source_routes_for_event(departure) {
            let Some((start, split, end)) = program.source_route_bounds(route) else {
                continue;
            };
            if program.source_roll_containing(start, end) != Some(scope) {
                continue;
            }
            let region = match arm {
                0 => start..split,
                1 => split..end,
                _ => continue,
            };
            if region.start < first || stop < region.end {
                continue;
            }
            let Some(interval) =
                self.nullable_interval_in_region(departure, scope, region, role, [owner, borrower])
            else {
                continue;
            };
            // Existing H->D, H->U and D->U checks plus D->H and U->H bind all three
            // literal route contexts. A smaller route reset cannot clear H
            // while retaining U from an old continuation invocation.
            if (interval.first..departure).all(|head| {
                !self.nullable_interval_has_head(interval, head)
                    || (program.source_routes_required_in_context((departure, departure + 1), head)
                        && program.source_routes_required_in_context(
                            (interval.returned, interval.returned + 1),
                            head,
                        ))
            }) {
                return Some(interval);
            }
        }
        None
    }

    /// Every possible head and both transfers are direct members of `scope`.
    /// Each head dominates compatible rows of this exact original region.
    /// Mutually exclusive heads are alternatives, never parallel permission;
    /// exactly two compatible R transfers retain the real reverse return.
    fn nullable_interval_in_region(
        &self,
        departure: usize,
        scope: ScopeId,
        region: core::ops::Range<usize>,
        role: u8,
        [owner, borrower]: [u8; 2],
    ) -> Option<NullableInterval> {
        let program = &self.context.program;
        let first = region.start;
        let stop = region.end;
        let possible = |event: usize| {
            event == departure
                || program
                    .source_separating_route(event.min(departure), event.max(departure))
                    .is_none()
        };
        let mut first_transfer = None;
        let mut returned = None;
        for event in first..stop {
            if possible(event) && program.event_endpoint(event) == Some(role) {
                if first_transfer.is_none() {
                    first_transfer = Some(event);
                } else if returned.is_none() {
                    returned = Some(event);
                } else {
                    return None;
                }
            }
        }
        if first_transfer != Some(departure) {
            return None;
        }
        let returned = returned?;
        if self.nullable_concrete_actors(returned)? != [borrower, owner]
            || program.source_roll_containing(returned, returned + 1) != Some(scope)
            || !program.source_precedes(departure, returned)
            || !program.source_routes_required_in_context((departure, departure + 1), returned)
        {
            return None;
        }
        let interval = NullableInterval {
            first,
            departure,
            returned,
        };
        let mut has_head = false;
        for head in first..departure {
            if !self.nullable_interval_has_head(interval, head) {
                continue;
            }
            has_head = true;
            let atom = program.event_atom_at(head);
            if atom.from == atom.to
                || !matches!(atom.payload, EventPayload::Wire(_))
                || program.source_roll_containing(head, head + 1) != Some(scope)
                || self
                    .nullable_concrete_actors(head)
                    .is_none_or(|actors| actors[0] != owner)
                || !program.source_routes_required_in_context((head, head + 1), departure)
                || !program.source_routes_required_in_context((head, head + 1), returned)
            {
                return None;
            }
            if !(first..stop).all(|event| {
                event == head
                    || !possible(event)
                    || program
                        .source_separating_route(head.min(event), head.max(event))
                        .is_some()
                    || program.source_precedes(head, event)
            }) {
                return None;
            }
        }
        has_head.then_some(interval)
    }

    fn nullable_view_has_unreceived_or_held_io(&self, role: u8, sent: Option<u8>) -> bool {
        let Some(view) = self.views.get(role) else {
            return true;
        };
        view.operations().any(|slot| {
            let operation = if core::ptr::eq(slot.state.get(), self.operation) {
                &*self.operation
            } else {
                // SAFETY: the actor lease excludes another kernel and this
                // shared cell is distinct from the current mutable operation.
                unsafe { &*slot.state.get() }
            };
            if operation
                .public_active_op
                .check_payload_borrow(role, sent)
                .is_err()
                || operation.public_active_op == PublicActiveOp::Poisoned
                || operation
                    .public_route_branch
                    .as_ref()
                    .is_some_and(|branch| branch.offered_frame.is_some())
            {
                return true;
            }
            match &operation.pending_io {
                PendingIo::Send(SendState::Sending { pending }) => {
                    pending.transport.acceptance_may_be_unpublished()
                }
                PendingIo::Offer(offer) => offer.has_staged_transport(),
                PendingIo::Empty
                | PendingIo::Send(SendState::Preparing { .. } | SendState::Done) => false,
            }
        })
    }

    fn nullable_resource_cut(
        &self,
        scope: ScopeId,
        role: u8,
        event: CommitEventRow,
        partial: bool,
    ) -> Result<(), EventAdmissionError> {
        let Some((first, _, stop)) = self.context.program.source_scope_bounds(scope) else {
            return Err(EventAdmissionError::Invariant);
        };
        let sent = match self
            .context
            .program
            .event_atom_at(event.eff_index().dense_ordinal())
            .payload
        {
            EventPayload::Endpoint(role) => Some(role),
            EventPayload::Wire(_) => None,
        };
        if self.nullable_pending_reset_overlaps(first..stop)
            || self.nullable_view_has_unreceived_or_held_io(role, sent)
        {
            return Err(EventAdmissionError::OtherViewPending);
        }
        if !partial
            && self.nullable_controlled_receipt(scope, role, event.eff_index().dense_ordinal())
        {
            return Ok(());
        }
        if self
            .progress
            .cursor
            .nullable_body_complete(scope, &mut |scope| self.selected_arm_for_scope(scope))
        {
            return Ok(());
        }
        if self.progress.cursor.nullable_body_quiet(scope)
            && !self.nullable_pending_in_body(first..stop)
            && (partial || self.nullable_terminal_full_origins(first, stop, false))
        {
            return Ok(());
        }
        if partial
            && self.nullable_partial_resource(scope, role)
            && self
                .progress
                .cursor
                .nullable_inputs_received(scope, role, &mut |scope| {
                    self.selected_arm_for_scope(scope)
                })
        {
            return Ok(());
        }
        if !partial
            && self
                .progress
                .cursor
                .nullable_resource_uses_complete(scope, role, &mut |scope| {
                    self.selected_arm_for_scope(scope)
                })
        {
            return Ok(());
        }
        Err(EventAdmissionError::OtherViewPending)
    }

    fn nullable_body_precedes_input(&self, body: ScopeId, event: usize, role: u8) -> bool {
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return true;
        };
        // A real owner seed can follow a source prefix containing only foreign
        // actors; it need not be the global Roll head. Every checked receipt
        // chain advances in source order, so this conservative predecessor set
        // contains its owner-side seed. Opposite route arms are never ordered.
        // Once the last incoming R/owned-R row is past, a non-R suffix remains
        // available even if a later outgoing R-carried row must wait for return.
        let predecessor = (first..stop).any(|input| {
            let atom = program.event_atom_at(input);
            (atom.to == role || atom.payload == EventPayload::Endpoint(role))
                && program.source_precedes(event, input)
        });
        if predecessor {
            return true;
        }
        // Retain the first-entry condition as well for bodies whose use of R
        // is an outgoing operation only. Independent inner suffixes retain
        // their own source bounds and do not acquire an unrelated R barrier.
        let Some(inner) = program.source_roll_containing(event, event + 1) else {
            return true;
        };
        let Some((start, _, end)) = program.source_scope_bounds(inner) else {
            return true;
        };
        first <= start
            && end <= stop
            && program.source_event_is_head(start, event)
            && self.nullable_scope_uses(inner, role)
            && !program.source_roll_entry_excludes_role(inner, event, role)
    }

    /// Shared by preview, candidate admission, commit preparation and resumed
    /// sends through preflight_roll_entry_views. No transport is performed here.
    pub(in crate::endpoint::kernel) fn preflight_nullable_event(
        &self,
        event: Option<CommitEventRow>,
    ) -> Result<(), EventAdmissionError> {
        let Some(event) = event else { return Ok(()) };
        let program = &self.context.program;
        if !program.source_has_nullable_roll() {
            return Ok(());
        }
        let target = event.eff_index().dense_ordinal();
        let atom = program.event_atom_at(target);
        for marker in 0..program.source_scope_marker_count() {
            let Some((body, first, stop, nullable)) = program.source_roll_at_with_empty(marker)
            else {
                continue;
            };
            if !nullable {
                continue;
            }
            let body_precedes = |after| {
                first < stop
                    && stop <= after
                    && after < program.columns.atom_count()
                    && program.source_precedes(stop - 1, after)
            };
            let inside = first <= target && target < stop;
            let continuation = body_precedes(target);
            if !inside && !continuation {
                continue;
            }
            if continuation {
                self.nullable_retained_outgoing(body, event)?;
            }
            self.nullable_terminal_event(body, target, inside)?;
            // Earlier departures cannot be this target or contain it as a
            // head. NullableDeparturePrefix proves that prefix only continues.
            for departure in stop.max(target)..program.columns.atom_count() {
                let Some(role) = program.event_endpoint(departure) else {
                    continue;
                };
                if !body_precedes(departure) || !self.nullable_scope_uses(body, role) {
                    continue;
                }
                // The actual borrower returns its one received resource by the
                // ordinary affine rule. This owner cut is evaluated by B's
                // entry owner, never by another actor's empty local projection.
                // Resolve the actual sender before consulting local B rows:
                // a receiver can legitimately have no B projection at all.
                if self
                    .nullable_concrete_actors(departure)
                    .is_some_and(|actors| actors[0] != self.progress.cursor.role())
                {
                    continue;
                }
                match self.nullable_entry_owner_is_local(body, role) {
                    Some(false) => continue,
                    None => {
                        if target == departure {
                            return Err(EventAdmissionError::Invariant);
                        }
                        continue;
                    }
                    Some(true) => {}
                }
                let interval = self.nullable_interval(departure);
                if inside {
                    if let Some(interval) = interval
                        && self.nullable_interval_active(interval)
                        && (atom.from == role
                            || atom.to == role
                            || atom.payload == EventPayload::Endpoint(role)
                            || self.nullable_body_precedes_input(body, target, role))
                        && !self.nullable_restored_retained_child(body, departure, event, role)
                    {
                        return Err(EventAdmissionError::OtherViewPending);
                    }
                    continue;
                }
                if interval
                    .is_some_and(|interval| self.nullable_interval_has_head(interval, target))
                {
                    self.nullable_resource_cut(body, role, event, true)?;
                }
                if interval.is_none() && target < departure {
                    if let Some(scope) = program.source_roll_containing(departure, departure + 1)
                        && program.source_roll_containing(target, target + 1) == Some(scope)
                        && let Some((start, _, _)) = program.source_scope_bounds(scope)
                        && program.source_event_is_head(start, target)
                        && program.source_precedes(target, departure)
                        && program
                            .source_routes_required_in_context((target, target + 1), departure)
                        && (self.nullable_pending_reset_overlaps(first..stop)
                            || !self
                                .progress
                                .cursor
                                .nullable_body_complete(body, &mut |scope| {
                                    self.selected_arm_for_scope(scope)
                                }))
                    {
                        return Err(EventAdmissionError::OtherViewPending);
                    }
                }
                if target == departure {
                    let temporary = program
                        .source_roll_containing(departure, departure + 1)
                        .is_some();
                    if temporary
                        && interval.is_none()
                        && !self
                            .progress
                            .cursor
                            .nullable_body_complete(body, &mut |scope| {
                                self.selected_arm_for_scope(scope)
                            })
                    {
                        return Err(EventAdmissionError::OtherViewPending);
                    }
                    self.nullable_resource_cut(body, role, event, temporary)?;
                }
            }
        }
        Ok(())
    }
}
