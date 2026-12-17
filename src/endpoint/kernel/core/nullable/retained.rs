//! Retained child admission at a nullable predecessor boundary.
//!
//! Preserve the original retained-child entry and outgoing rules at a nullable
//! predecessor boundary. These queries read the existing source image, affine
//! views, current rows and pending commit plans. They create no progress.

use super::*;
use crate::global::const_dsl::ScopeKind;

impl<'r, T: Transport + 'r> OperationKernel<'_, 'r, T> {
    /// The complete direct transfer pair of one original body. Proper child
    /// visits cannot add a transfer of this key, and neither endpoint is a
    /// child row whose current done bit could name a different invocation.
    fn nullable_source_cut_pair(
        &self,
        scope: ScopeId,
        key: u8,
        [lender, borrower]: [u8; 2],
    ) -> Option<(usize, usize)> {
        let program = &self.context.program;
        let (first, _, stop) = program.source_scope_bounds(scope)?;
        let mut loan = None;
        let mut returned = None;
        for original in first..stop {
            if program.event_endpoint(original) != Some(key) {
                continue;
            }
            if program.source_single_roll_at(original) != Some(scope) {
                return None;
            }
            let actors = self.nullable_concrete_actors(original)?;
            if actors == [lender, borrower] {
                if loan.replace(original).is_some() {
                    return None;
                }
            } else if actors == [borrower, lender] {
                if returned.replace(original).is_some() {
                    return None;
                }
            } else {
                return None;
            }
        }
        let (loan, returned) = (loan?, returned?);
        (loan < returned).then_some((loan, returned))
    }

    /// A sufficient original-source obstruction for a new retained head.
    /// Every parameter is read from this checked source and the actual local
    /// operation. The certificate creates no owner, receipt or progress state.
    pub(in crate::endpoint::kernel::core) fn nullable_source_cut_obstructs(
        &self,
        child: ScopeId,
        event: CommitEventRow,
    ) -> bool {
        let program = &self.context.program;
        let borrower = self.progress.cursor.role();
        let key = self.public_header.role();
        let target = event.eff_index().dense_ordinal();
        let atom = program.event_atom_at(target);
        if self.operation.public_active_op != PublicActiveOp::Send
            || !program.has_actor_bindings()
            || program.actor_decision_count() != 0
            || child.kind() != Some(ScopeKind::Roll)
            || self.source_roll_allows_empty(child)
            || atom.from != key
            || !matches!(atom.payload, EventPayload::Wire(_))
            || self
                .nullable_concrete_actors(target)
                .is_none_or(|[from, to]| from != borrower || from == to)
            || program.initial_actor_for(key).unwrap_or(key) == borrower
        {
            return false;
        }
        let Some((first, _, stop)) = program.source_scope_bounds(child) else {
            return false;
        };
        if target != first || !program.source_event_is_head(first, target) {
            return false;
        }
        let Some(parent) = program.source_roll_parents(child).next() else {
            return false;
        };
        if !self.source_roll_allows_empty(parent)
            || program.source_roll_parents(parent).next().is_some()
        {
            return false;
        }
        let Some((parent_first, _, parent_stop)) = program.source_scope_bounds(parent) else {
            return false;
        };
        if stop >= parent_stop
            || program.source_single_roll_at(stop) != Some(parent)
            || program.event_atom_at(stop).payload != EventPayload::Endpoint(key)
            || !self.nullable_source_row_done(stop, RoleLocalDirection::Send)
            || self.nullable_pending_reset_overlaps(parent_first..parent_stop)
        {
            return false;
        }
        let Some([returned_by, lender]) = self.nullable_concrete_actors(stop) else {
            return false;
        };
        if returned_by != borrower || lender == borrower {
            return false;
        }
        let Some((parent_loan, parent_return)) =
            self.nullable_source_cut_pair(parent, key, [lender, borrower])
        else {
            return false;
        };
        if parent_loan >= first || parent_return != stop {
            return false;
        }

        // The whole immutable source is sequential. Every retained continuation
        // starts after this child, so no resuming focus can split a child copy.
        // Nullable and incoming-receipt scopes end strictly after its return.
        for marker in 0..program.source_scope_marker_count() {
            let Some((scope, _, _)) = program.source_marker_at(marker) else {
                return false;
            };
            if scope.kind() != Some(ScopeKind::Roll) {
                return false;
            }
            if let Some((scope, _, end, nullable)) = program.source_roll_at_with_empty(marker)
                && (end < stop
                    || (nullable && end == stop)
                    || program
                        .source_roll_parents(scope)
                        .any(|ancestor| ancestor == child))
            {
                return false;
            }
        }
        for original in first..stop {
            if !matches!(
                program.event_atom_at(original).payload,
                EventPayload::Wire(_)
            ) {
                return false;
            }
        }

        // Respect atom_at's compact identity boundary even for a full image.
        let mut events = 0;
        while events < crate::eff::meta::COMPACT_EVENT_IDENTITY_CAPACITY
            && program.atom_at(events).is_some()
        {
            events += 1;
        }
        let mut later_loan = None;
        for original in 0..events {
            let Some([from, to]) = self.nullable_concrete_actors(original) else {
                return false;
            };
            if program.event_atom_at(original).payload != EventPayload::Endpoint(key)
                || to != borrower
            {
                continue;
            }
            if from != lender
                || program.source_roll_ancestors(original).any(|scope| {
                    program
                        .source_scope_bounds(scope)
                        .is_none_or(|(_, _, end)| end <= stop)
                })
            {
                return false;
            }
            if original != parent_loan && later_loan.replace(original).is_some() {
                return false;
            }
        }
        let Some(later_loan) = later_loan else {
            return false;
        };
        let Some(later) = program.source_single_roll_at(later_loan) else {
            return false;
        };
        let Some((later_first, _, _)) = program.source_scope_bounds(later) else {
            return false;
        };
        if later == parent || later_first < parent_stop || !self.source_roll_allows_empty(later) {
            return false;
        }
        let Some((pair_loan, later_return)) =
            self.nullable_source_cut_pair(later, key, [lender, borrower])
        else {
            return false;
        };
        if pair_loan != later_loan {
            return false;
        }
        // Complete births of the two carrier cycles retain their exact direct
        // transfer lists under arbitrary expansion of these wire-only children.
        for marker in 0..program.source_scope_marker_count() {
            let Some((scope, start, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if program
                .source_roll_parents(scope)
                .any(|ancestor| ancestor == parent || ancestor == later)
                && (start..end).any(|original| {
                    !matches!(
                        program.event_atom_at(original).payload,
                        EventPayload::Wire(_)
                    )
                })
            {
                return false;
            }
        }

        // A used auxiliary key must have exactly one initial transfer and one
        // direct enclosing pair in the later cycle. Missing catalogue facts
        // leave the existing admission rule unchanged.
        let encloses_carrier = |auxiliary| {
            let issuer = program.initial_actor_for(auxiliary).unwrap_or(auxiliary);
            if auxiliary == key || issuer == lender {
                return false;
            }
            let mut bootstrap = None;
            let mut borrowed = None;
            let mut restored = None;
            let mut away = None;
            for original in 0..events {
                if program.event_atom_at(original).payload != EventPayload::Endpoint(auxiliary) {
                    continue;
                }
                let Some([from, to]) = self.nullable_concrete_actors(original) else {
                    return false;
                };
                if program.source_unconditional_once(original) {
                    if [from, to] != [issuer, lender] || bootstrap.replace(original).is_some() {
                        return false;
                    }
                } else if program.source_single_roll_at(original) != Some(later) {
                    return false;
                } else if original < later_loan && from == lender && to != lender {
                    if borrowed.replace(original).is_some() || to == issuer {
                        return false;
                    }
                    away = Some(to);
                } else if later_return < original && to == lender {
                    if restored.replace(original).is_some() || Some(from) != away {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            bootstrap.is_some() && borrowed.is_some() && restored.is_some()
        };
        (first..stop).any(|original| {
            let auxiliary = program.event_atom_at(original).from;
            self.nullable_concrete_actors(original)
                .is_some_and(|[from, _]| from == lender)
                && encloses_carrier(auxiliary)
        })
    }

    /// The same immutable first-occurrence convention as the existing local
    /// entry-owner query, retaining the actual actor rather than only a bool.
    pub(super) fn nullable_entry_owner_actor(&self, scope: ScopeId, role: u8) -> Option<u8> {
        let program = &self.context.program;
        let (first, _, stop) = program.source_scope_bounds(scope)?;
        for event in first..stop {
            let atom = program.event_atom_at(event);
            let side = if atom.from == role || atom.payload == EventPayload::Endpoint(role) {
                0
            } else if atom.to == role {
                1
            } else {
                continue;
            };
            let owner = program.actor_binding_at(event)?[side];
            return program.selected_actor(owner, &mut |route| {
                program
                    .source_route_arm_for_event(route, event)
                    .or_else(|| self.selected_arm_for_scope(route))
            });
        }
        None
    }

    fn nullable_retained_row_is_local(&self, index: usize) -> Option<bool> {
        let cursor = &self.progress.cursor;
        let row = cursor.event_row_at(index)?;
        let program = &self.context.program;
        if program.actor_decision_count() == 0 {
            // The checked local image already binds this unconditional row.
            return Some(true);
        }
        let actors = program.actor_binding_at(row.effect().dense_ordinal())?;
        let actor = actors[usize::from(row.direction() == RoleLocalDirection::Recv)];
        program
            .selected_actor(actor, &mut |scope| self.selected_arm_for_scope(scope))
            .map(|actor| actor == cursor.role())
    }

    fn nullable_child_has_current_local_entry(&self, child: ScopeId) -> bool {
        let cursor = &self.progress.cursor;
        let Some((first, _, stop)) = self.context.program.source_scope_bounds(child) else {
            return false;
        };
        (cursor.source_effect_start(first)..cursor.source_effect_start(stop)).any(|index| {
            cursor.event_row_at(index).is_some_and(|row| {
                self.context
                    .program
                    .source_roll_ancestors(row.effect().dense_ordinal())
                    .any(|scope| scope == child)
                    && self.nullable_source_selected(row.effect().dense_ordinal())
                    && self.nullable_retained_row_is_local(index) == Some(true)
                    && cursor.node_event_done_for_lane(index, row.atom().lane)
            })
        })
    }

    /// A possibly accepted first child restart has not necessarily published
    /// the reset which removes its old complete bits. Its actual prepared
    /// scope supplies this case even before the retained flag becomes visible.
    fn nullable_pending_child_restart(&self, child: ScopeId) -> bool {
        self.nullable_pending_matches(|plan| plan.is_none_or(|plan| plan.body_reentry() == child))
    }

    /// Structural min-zero discharge cannot erase an actor's current retained
    /// child prerequisites for a later outgoing acceptance. The existing
    /// selected rows, not an old ancestor receipt, supply those prerequisites.
    pub(super) fn nullable_retained_outgoing(
        &self,
        body: ScopeId,
        event: CommitEventRow,
    ) -> Result<(), EventAdmissionError> {
        let program = &self.context.program;
        let cursor = &self.progress.cursor;
        let target = event.eff_index().dense_ordinal();
        let index = cursor
            .node_index_for_relocatable_step(event.progress_step())
            .ok_or(EventAdmissionError::Invariant)?;
        let row = cursor
            .event_row_at(index)
            .ok_or(EventAdmissionError::Invariant)?;
        // This restores the original outgoing-acceptance rule. An incoming
        // continuation does not acquire a new current-child prerequisite.
        if row.direction() == RoleLocalDirection::Recv {
            return Ok(());
        }
        for marker in 0..program.source_scope_marker_count() {
            let Some((child, first, stop)) = program.source_roll_at(marker) else {
                continue;
            };
            if child == body
                || self.source_roll_allows_empty(child)
                || !program
                    .source_roll_parents(child)
                    .any(|parent| parent == body)
                || cursor.roll_entry_views(child).is_none()
            {
                continue;
            }
            let retained = cursor.roll_has_retained_completion(child);
            if self.nullable_pending_child_restart(child)
                || (retained && self.nullable_pending_reset_overlaps(first..stop))
            {
                return Err(EventAdmissionError::OtherViewPending);
            }
            if !retained || !self.nullable_child_has_current_local_entry(child) {
                continue;
            }
            for prior in cursor.source_effect_start(first)..cursor.source_effect_start(stop) {
                let before = cursor
                    .event_row_at(prior)
                    .ok_or(EventAdmissionError::Invariant)?;
                let source = before.effect().dense_ordinal();
                if !program
                    .source_roll_ancestors(source)
                    .any(|scope| scope == child)
                    || !program.source_precedes(source, target)
                    || !self.nullable_source_potential(source)
                    || self.nullable_retained_row_is_local(prior) == Some(false)
                {
                    continue;
                }
                if !cursor.node_event_done_for_lane(prior, before.atom().lane) {
                    return Err(EventAdmissionError::OtherViewPending);
                }
            }
        }
        Ok(())
    }

    /// Sufficient structural subset: a direct positive wire child, with no
    /// nested repetitions, whose original heads all originate on the actual
    /// borrowed resource at the same borrower. The child keeps every original
    /// entry owner; merely finding a foreign owner is not permission.
    pub(super) fn nullable_restored_retained_child(
        &self,
        body: ScopeId,
        departure: usize,
        event: CommitEventRow,
        resource: u8,
    ) -> bool {
        let program = &self.context.program;
        let cursor = &self.progress.cursor;
        let target = event.eff_index().dense_ordinal();
        let Some(index) = cursor.node_index_for_relocatable_step(event.progress_step()) else {
            return false;
        };
        let Some(row) = cursor.event_row_at(index) else {
            return false;
        };
        let (carrier, payload) = row
            .direction()
            .required_views(program.event_atom_at(target));
        if carrier == resource
            || payload == Some(resource)
            || self.nullable_retained_row_is_local(index) != Some(true)
        {
            return false;
        }
        let Some(child) = program.source_roll_containing(target, target + 1) else {
            return false;
        };
        if child == body
            || self.source_roll_allows_empty(child)
            || program.source_roll_parents(child).next() != Some(body)
            || cursor.roll_entry_views(child).is_none()
        {
            return false;
        }
        let Some((first, _, stop)) = program.source_scope_bounds(child) else {
            return false;
        };
        let Some([owner, borrower]) = self.nullable_concrete_actors(departure) else {
            return false;
        };
        if owner != cursor.role()
            || borrower == owner
            || self.nullable_entry_owner_actor(child, resource) != Some(borrower)
            || self.nullable_pending_reset_overlaps(first..stop)
        {
            return false;
        }
        for marker in 0..program.source_scope_marker_count() {
            if let Some((nested, _, _)) = program.source_roll_at(marker)
                && program
                    .source_roll_parents(nested)
                    .any(|parent| parent == child)
            {
                return false;
            }
        }
        let mut head_present = false;
        for original in first..stop {
            let atom = program.event_atom_at(original);
            if !matches!(atom.payload, EventPayload::Wire(_)) {
                return false;
            }
            if program.source_event_is_head(first, original) {
                head_present = true;
                if atom.from != resource
                    || atom.from == atom.to
                    || self
                        .nullable_concrete_actors(original)
                        .is_none_or(|actors| actors[0] != borrower)
                {
                    return false;
                }
            }
        }
        if !head_present {
            return false;
        }
        let prepared = self.prepared_body_reentry_scope(Some(event));
        if prepared.is_some_and(|scope| scope != child) {
            // A fresh enclosing visit cannot borrow this child's old anchor.
            return false;
        }
        let restarting = prepared == Some(child);
        if !restarting
            && (!cursor.roll_has_retained_completion(child)
                || !self.nullable_child_has_current_local_entry(child))
        {
            return false;
        }
        self.preflight_entry_views_at(child, Some(event), Some(index), restarting)
            .is_ok()
    }
}
