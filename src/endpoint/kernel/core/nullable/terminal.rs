//! Literal finite source catalogues for a nullable ancestor's terminal cut.
//! NullableTerminalCut, NullableTerminalSearch and NullableTerminalClosure
//! prove the checked paths, erased search scratch and preserved actual history.
//! These queries never reset a row, issue a value, or create visit credit.

use super::{OperationKernel, PendingIo, PublicActiveOp, ScopeId, Transport};
use crate::eff::EventPayload;
use crate::global::role_program::RoleLocalDirection;
use crate::global::typestate::EventAdmissionError;

#[path = "controlled.rs"]
mod controlled;

impl<'r, T: Transport + 'r> OperationKernel<'_, 'r, T> {
    /// Same original-source hard edge as NullableHardOrigins. A selected
    /// parent cannot disappear in a distinct nested zero-minimum prefix.
    fn nullable_terminal_hard_edge(&self, before: usize, after: usize) -> bool {
        let program = &self.context.program;
        if !program.source_precedes(before, after) {
            return false;
        }
        // NullableHardEdgeAncestors derives the relevant membership from the
        // checked source index. Keep the original full-key minimum query.
        for scope in program.source_roll_ancestors(before) {
            let Some((first, _, stop)) = program.source_scope_bounds(scope) else {
                crate::invariant();
            };
            if first <= before
                && before < stop
                && !(first <= after && after < stop)
                && self.source_roll_allows_empty(scope)
            {
                return false;
            }
        }
        true
    }

    /// An original Route join can keep a real owner head in either
    /// arm even though neither arm is a required literal context of the suffix.
    /// Both complete arms must supply that root independently of live choices.
    /// The result certifies only an origin path, never a new head or receipt.
    fn nullable_terminal_owner_join(&self, first: usize, point: usize) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        let atoms = program.columns.atom_count();
        if point == 0 || point >= atoms {
            return false;
        }
        let Some(body) = program.source_roll_containing(point, point + 1) else {
            return false;
        };
        let Some((body_first, _, body_stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        if body_first != first || first > point || point >= body_stop || body_stop > atoms {
            return false;
        }
        let atom = program.event_atom_at(point);
        if atom.from == atom.to
            || !matches!(atom.payload, EventPayload::Wire(_))
            || !self
                .nullable_terminal_original_actors(point)
                .is_some_and(|actors| actors[0] == owner)
        {
            return false;
        }
        let mut boundary = point;
        while first < boundary {
            if program
                .source_routes_for_event(boundary - 1)
                .any(|(join, _)| {
                    let Some((start, split, stop)) = program.source_route_bounds(join) else {
                        return false;
                    };
                    // The constructor also accepts some exit-only raw rows.
                    // Check this rule's full geometry before reading an arm.
                    if !(first <= start && start < split && split < stop && stop == boundary)
                        || program.source_roll_containing(start, stop) != Some(body)
                    {
                        return false;
                    }
                    [(start, split), (split, stop)]
                        .into_iter()
                        .all(|(arm_first, arm_stop)| {
                            (arm_first..arm_stop).any(|head| {
                                let atom = program.event_atom_at(head);
                                atom.from != atom.to
                                    && matches!(atom.payload, EventPayload::Wire(_))
                                    && program.source_roll_containing(head, head + 1) == Some(body)
                                    && program.source_event_is_head(first, head)
                                    && program.source_routes_required_in_context(
                                        (arm_first, arm_stop),
                                        head,
                                    )
                                    && self.nullable_terminal_hard_edge(head, point)
                                    && self
                                        .nullable_terminal_original_actors(head)
                                        .is_some_and(|actors| actors[0] == owner)
                                    && program.source_routes_for_event(head).all(|(scope, arm)| {
                                        scope == join
                                            || program.source_route_arm_for_event(scope, point)
                                                == Some(arm)
                                    })
                            })
                        })
                })
            {
                return true;
            }
            // Skip only a source-indexed sibling of this fixed point. A real
            // sequential predecessor ends the search; every retry decreases.
            let Some(cut) = program.source_predecessor_cut(boundary - 1, point) else {
                return false;
            };
            if cut < first || boundary <= cut {
                return false;
            }
            boundary = cut;
        }
        false
    }

    /// Forward receipt search for one literal original message. The source
    /// context is the target message, not a future/final choice selection.
    /// `known` is temporary proof-search scratch: each stored row has a path
    /// from a real action of this actor to that row's actual receive.
    fn nullable_terminal_origin(&self, first: usize, target: usize, rooted: bool) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        let mut known = [usize::MAX; 256];
        for event in first..=target {
            if event != target
                && (!program.source_routes_required_in_context((target, target + 1), event)
                    || !self.nullable_terminal_hard_edge(event, target))
            {
                continue;
            }
            let Some([sender, receiver]) = self.nullable_concrete_actors(event) else {
                continue;
            };
            let prior = known[sender as usize];
            let seed = sender == owner && (!rooted || program.source_event_is_head(first, event));
            let reached =
                seed || (prior != usize::MAX && self.nullable_terminal_hard_edge(prior, event));
            let joined = !reached
                && rooted
                && sender == owner
                && self.nullable_terminal_owner_join(first, event);
            let reached = reached || joined;
            if seed || joined {
                // The same real acceptance precedes its sender publication.
                // A join erases the path from a real original head, retaining
                // only its proven owner frontier for co-resident operations.
                known[sender as usize] = event;
            }
            if reached {
                // A send->receive edge is actual transport acceptance. A
                // logical self-event is one actual committed local action.
                known[receiver as usize] = event;
            }
            if event == target {
                return reached;
            }
        }
        false
    }

    pub(super) fn nullable_terminal_full_origins(
        &self,
        first: usize,
        stop: usize,
        rooted: bool,
    ) -> bool {
        (first..stop).all(|event| {
            !self.nullable_source_potential(event)
                || self.nullable_terminal_origin(first, event, rooted)
        })
    }

    /// Reverse source search from the target receive to an actual committed
    /// owner sink. No remote sender-publication bit is inferred from delivery.
    /// Unknown branches cannot supply an acknowledgement for another branch.
    fn nullable_terminal_receipt(
        &self,
        body: ScopeId,
        target: usize,
        stop: usize,
        allow_later_closure: bool,
    ) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        let mut limit = stop;
        for marker in 0..program.source_scope_marker_count() {
            let Some((child, first, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if first <= target
                && target < end
                && end <= stop
                && !self.source_roll_allows_empty(child)
                && !self.nullable_terminal_foreign_heads_unavailable(
                    body,
                    first,
                    end,
                    allow_later_closure,
                )
            {
                // A child can start a fresh actual visit while an outside
                // parent's old sink remains complete. Only a sink inside
                // this child's reset domain can certify that new visit.
                // The exception requires actual affine custody to make every
                // foreign child head unavailable, never a retained bit.
                limit = limit.min(end);
            }
        }
        let mut known = [usize::MAX; 256];
        for event in (target..limit).rev() {
            if event != target
                && !program.source_routes_required_in_context((target, target + 1), event)
                && !self.nullable_source_selected(event)
            {
                continue;
            }
            if !self.nullable_source_potential(event) {
                continue;
            }
            let Some([sender, receiver]) = self.nullable_concrete_actors(event) else {
                continue;
            };
            let atom = program.event_atom_at(event);
            let next = known[receiver as usize];
            let reached = if receiver == owner {
                self.nullable_source_row_done(
                    event,
                    if atom.from == atom.to {
                        RoleLocalDirection::Local
                    } else {
                        RoleLocalDirection::Recv
                    },
                )
            } else {
                next != usize::MAX && self.nullable_terminal_hard_edge(event, next)
            };
            if reached {
                // The predecessor's receive can enable this sender's actual
                // acceptance. The checked suffix already ends at a real sink.
                known[sender as usize] = event;
            }
            if event == target {
                return reached;
            }
        }
        false
    }

    fn nullable_terminal_all_receipts(
        &self,
        body: ScopeId,
        first: usize,
        stop: usize,
        allow_later_closure: bool,
    ) -> bool {
        (first..stop).all(|event| {
            !self.nullable_source_potential(event)
                || self.nullable_terminal_receipt(body, event, stop, allow_later_closure)
        })
    }

    /// Literal future source catalogue from NullableTerminalCustody. A
    /// statically earlier retained roll can still execute after this cut.
    /// Only a nonrepeating strict predecessor of the actual departure is
    /// omitted. The current body is governed by the separate drained cut.
    fn nullable_terminal_no_restore(
        &self,
        body: ScopeId,
        departure: Option<usize>,
        role: u8,
        excluded: u8,
    ) -> bool {
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        (0..program.columns.atom_count()).all(|event| {
            if (first..stop).contains(&event)
                || program.event_endpoint(event) != Some(role)
                || departure.is_some_and(|departure| {
                    program.source_nonrepeating(event) && program.source_precedes(event, departure)
                })
            {
                return true;
            }
            self.nullable_concrete_actors(event)
                .is_some_and(|actors| actors[1] != excluded)
        })
    }

    /// Future custody cannot use today's selection for an independent
    /// original route. Only a choice forced by this literal source row may
    /// resolve its physical actor; unresolved owners refuse the leaf.
    fn nullable_terminal_original_actors(&self, event: usize) -> Option<[u8; 2]> {
        let program = &self.context.program;
        let [from, to] = self.nullable_actor_references(event)?;
        let mut required = |scope| program.source_route_arm_for_event(scope, event);
        Some([
            program.selected_actor(from, &mut required)?,
            program.selected_actor(to, &mut required)?,
        ])
    }

    /// Check the immutable origin template for every original target,
    /// including unselected future arms. Scratch is rebuilt per target and
    /// never stored as an invocation or ownership fact.
    fn nullable_terminal_all_original_origins(&self, first: usize, stop: usize) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        (first..stop).all(|target| {
            let mut known = [usize::MAX; 256];
            for event in first..=target {
                if event != target
                    && (!program.source_routes_required_in_context((target, target + 1), event)
                        || !self.nullable_terminal_hard_edge(event, target))
                {
                    continue;
                }
                let Some([sender, receiver]) = self.nullable_terminal_original_actors(event) else {
                    continue;
                };
                let prior = known[sender as usize];
                let seed = sender == owner && program.source_event_is_head(first, event);
                let reached =
                    seed || (prior != usize::MAX && self.nullable_terminal_hard_edge(prior, event));
                let joined =
                    !reached && sender == owner && self.nullable_terminal_owner_join(first, event);
                let reached = reached || joined;
                if seed || joined {
                    known[sender as usize] = event;
                }
                if reached {
                    known[receiver as usize] = event;
                }
                if event == target {
                    return reached;
                }
            }
            false
        })
    }

    /// Head permanence includes the later body's own rows and every earlier
    /// retained roll. A restoring predecessor is omitted only after its
    /// actual selected receive, outside every original roll. Observed-prefix
    /// replay and occurrence uniqueness then exclude another acceptance.
    fn nullable_terminal_leaf_head_permanent(&self, first: usize, role: u8) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        (0..program.columns.atom_count()).all(|event| {
            if program.event_endpoint(event) != Some(role) {
                return true;
            }
            let Some([_, receiver]) = self.nullable_terminal_original_actors(event) else {
                return false;
            };
            receiver != owner
                || (program.source_nonrepeating(event)
                    && program.source_precedes(event, first)
                    && self.nullable_source_selected(event)
                    && self.nullable_source_row_done(event, RoleLocalDirection::Recv))
        })
    }

    /// The all-path outer roots and each positive retained child's own roots
    /// must use those same original full-key carriers at this coordinator.
    /// Child origins are checked in their own reset domain; old outer sinks
    /// cannot provide a fresh child's origin or acceptance.
    fn nullable_terminal_leaf_regions(&self, later: ScopeId, first: usize, stop: usize) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        if !self.nullable_terminal_all_original_origins(first, stop) {
            return false;
        }
        for head in first..stop {
            if !program.source_event_is_head(first, head) {
                continue;
            }
            let atom = program.event_atom_at(head);
            if atom.from == atom.to
                || !matches!(atom.payload, EventPayload::Wire(_))
                || !self
                    .nullable_terminal_original_actors(head)
                    .is_some_and(|actors| actors[0] == owner)
                || !self.nullable_terminal_leaf_head_permanent(first, atom.from)
            {
                return false;
            }
        }
        for marker in 0..program.source_scope_marker_count() {
            let Some((child, start, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if child == later || start < first || end > stop {
                continue;
            }
            if self.source_roll_allows_empty(child)
                || !self.nullable_terminal_all_original_origins(start, end)
            {
                return false;
            }
            for head in start..end {
                if !program.source_event_is_head(start, head) {
                    continue;
                }
                let atom = program.event_atom_at(head);
                let covered = (first..stop).any(|outer| {
                    program.source_event_is_head(first, outer)
                        && program.event_roles(outer).0 == atom.from
                });
                if atom.from == atom.to
                    || !matches!(atom.payload, EventPayload::Wire(_))
                    || !self
                        .nullable_terminal_original_actors(head)
                        .is_some_and(|actors| actors[0] == owner)
                    || !covered
                {
                    return false;
                }
            }
        }
        true
    }

    /// One-level read-only leaf check. The complete base current cut is
    /// rechecked in this same actor lease with later pruning disabled.
    /// NullableLeafContext covers every original alternative in that leaf;
    /// its first atom's internal route arm is not the whole leaf's context.
    /// All head retirements, leaf regions and the current base cut remain required.
    fn nullable_terminal_later_scope_closed(&self, body: ScopeId, event: usize) -> bool {
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        for marker in 0..program.source_scope_marker_count() {
            let Some((later, start, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if first >= stop
                || start >= end
                || !self.source_roll_allows_empty(later)
                || start < stop
                || !(start..end).contains(&event)
                || !self.nullable_roll_precedes(body, start)
            {
                continue;
            }
            if self.nullable_terminal_heads_departed(later, None)
                && self.nullable_terminal_leaf_regions(later, start, end)
                && self.nullable_terminal_cut_with_later(later, false).is_ok()
            {
                return true;
            }
        }
        false
    }

    /// Refine only a foreign child's possible future restoration scan. The
    /// original head retirement and controlled wire geometry remain intact.
    fn nullable_terminal_foreign_no_restore(
        &self,
        body: ScopeId,
        departure: Option<usize>,
        role: u8,
        excluded: u8,
        allow_later_closure: bool,
    ) -> bool {
        if !allow_later_closure {
            return self.nullable_terminal_no_restore(body, departure, role, excluded);
        }
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        (0..program.columns.atom_count()).all(|event| {
            if (first..stop).contains(&event)
                || program.event_endpoint(event) != Some(role)
                || departure.is_some_and(|departure| {
                    program.source_nonrepeating(event) && program.source_precedes(event, departure)
                })
            {
                return true;
            }
            match self.nullable_terminal_original_actors(event) {
                Some(actors) if actors[1] != excluded => true,
                Some(_) => self.nullable_terminal_later_scope_closed(body, event),
                None => false,
            }
        })
    }

    /// Find an actual nonrepeating selected departure of a specific head.
    /// A missing/unissued view or an old source occurrence is not evidence.
    fn nullable_terminal_head_departed(
        &self,
        body: ScopeId,
        head: usize,
        after: Option<usize>,
    ) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        let role = program.event_roles(head).0;
        if self
            .views
            .get(role)
            .is_some_and(|view| view.public_header.generation() != 0)
        {
            return false;
        }
        let limit = after.unwrap_or(program.columns.atom_count());
        for departure in 0..limit {
            if program.event_endpoint(departure) != Some(role)
                || !program.source_nonrepeating(departure)
                || !self.nullable_roll_precedes(body, departure)
                || after.is_some_and(|after| !self.nullable_terminal_hard_edge(departure, after))
                || !self.nullable_source_selected(departure)
                || !self.nullable_source_row_done(departure, RoleLocalDirection::Send)
            {
                continue;
            }
            let Some([sender, receiver]) = self.nullable_concrete_actors(departure) else {
                continue;
            };
            if sender != owner || receiver == owner {
                continue;
            }
            // No later possible source loan can restore this head. Unknown
            // conditional ownership is a reason to refuse this certificate.
            let permanent = self.nullable_terminal_no_restore(body, Some(departure), role, owner);
            if permanent {
                return true;
            }
        }
        false
    }

    /// All original alternatives are checked, including arms not selected in
    /// this visit. A new visit must not regain an unreturned guest head.
    fn nullable_terminal_heads_departed(&self, scope: ScopeId, after: Option<usize>) -> bool {
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(scope) else {
            return false;
        };
        let mut present = false;
        for head in first..stop {
            if !program.source_event_is_head(first, head) {
                continue;
            }
            present = true;
            let atom = program.event_atom_at(head);
            if atom.from == atom.to
                || !matches!(atom.payload, EventPayload::Wire(_))
                || !self
                    .nullable_concrete_actors(head)
                    .is_some_and(|actors| actors[0] == self.progress.cursor.role())
                || !self.nullable_terminal_head_departed(scope, head, after)
            {
                return false;
            }
        }
        present
    }

    /// Current selected execution is drained only through real terminal
    /// receipts. This does not mark rows, complete foreign publication, spend
    /// a credit, or erase an accepted/partial invocation.
    fn nullable_terminal_cut(&self, scope: ScopeId) -> Result<(), EventAdmissionError> {
        self.nullable_terminal_cut_with_later(scope, true)
    }

    fn nullable_terminal_cut_with_later(
        &self,
        scope: ScopeId,
        allow_later_closure: bool,
    ) -> Result<(), EventAdmissionError> {
        let Some((first, _, stop)) = self.context.program.source_scope_bounds(scope) else {
            return Err(EventAdmissionError::Invariant);
        };
        if self.nullable_pending_reset_overlaps(first..stop)
            || self.nullable_pending_in_body(first..stop)
            || self.nullable_terminal_staged_input(scope, first, stop)
        {
            return Err(EventAdmissionError::OtherViewPending);
        }
        // An incomplete, nonquiet body cannot close. Check that before the
        // origin search; NullableTerminalShortCircuit preserves every result.
        let quiet = self.progress.cursor.nullable_body_quiet(scope);
        if !quiet
            && !self
                .progress
                .cursor
                .nullable_body_complete(scope, &mut |scope| self.selected_arm_for_scope(scope))
        {
            return Err(EventAdmissionError::OtherViewPending);
        }
        if !self.nullable_terminal_full_origins(first, stop, true) {
            return Err(EventAdmissionError::OtherViewPending);
        }
        if quiet {
            return Ok(());
        }
        if self.nullable_terminal_all_receipts(scope, first, stop, allow_later_closure)
            && self.nullable_terminal_foreign_children_closed(
                scope,
                first,
                stop,
                allow_later_closure,
            )
        {
            return Ok(());
        }
        Err(EventAdmissionError::OtherViewPending)
    }

    /// An untouched optional source prefix is a current zero-visit
    /// alternative to its genuine continuation. NullableParallelFrontier
    /// composes the exact original-body order with the unchanged full cut;
    /// this query creates no completion, retirement, receipt or visit credit.
    pub(in crate::endpoint::kernel) fn nullable_quiet_predecessor_of(
        &self,
        event: usize,
        continuation: usize,
    ) -> bool {
        let program = &self.context.program;
        if event >= continuation || !program.source_has_nullable_roll() {
            return false;
        }
        program.source_roll_ancestors(event).any(|scope| {
            self.nullable_roll_precedes(scope, continuation)
                && program
                    .source_scope_bounds(scope)
                    .is_some_and(|(first, _, stop)| first <= event && event < stop)
                && self.progress.cursor.nullable_body_quiet(scope)
                && self.nullable_terminal_cut(scope).is_ok()
        })
    }

    /// A quiet optional body has no current invocation to finish once all
    /// its original entry carriers have left permanently. Reuse the full
    /// terminal cut, including staged input, unpublished acceptance and reset
    /// exclusions. This read-only certificate creates no row or visit credit.
    ///
    /// Only destruction's completion query uses this refinement. Parallel
    /// frontier discovery retains its original structural completion query.
    pub(in crate::endpoint::kernel) fn nullable_quiet_event_is_retired(
        &self,
        event: usize,
    ) -> bool {
        let program = &self.context.program;
        if !program.source_has_nullable_roll() {
            return false;
        }
        program.source_roll_ancestors(event).any(|scope| {
            self.source_roll_allows_empty(scope)
                && program
                    .source_scope_bounds(scope)
                    .is_some_and(|(first, _, stop)| first <= event && event < stop)
                && self.progress.cursor.nullable_body_quiet(scope)
                && self.nullable_terminal_heads_departed(scope, None)
                && self.nullable_terminal_cut(scope).is_ok()
        })
    }

    /// An unknown staged frame is actual unreceived evidence. An empty offer
    /// or a metadata-only outgoing preview is not such a frame.
    fn nullable_terminal_staged_input(&self, scope: ScopeId, first: usize, stop: usize) -> bool {
        for view in self.views.as_slice() {
            if !self.nullable_scope_uses(scope, view.public_header.role()) {
                continue;
            }
            for slot in view.operations() {
                let operation = if core::ptr::eq(slot.state.get(), self.operation) {
                    &*self.operation
                } else {
                    // SAFETY: the actor lease excludes another kernel and
                    // the current mutable operation was excluded above.
                    unsafe { &*slot.state.get() }
                };
                if operation.public_active_op == PublicActiveOp::Poisoned {
                    return true;
                }
                if let Some(branch) = operation.public_route_branch.as_ref()
                    && branch.offered_frame.is_some()
                    && (first..stop).contains(&branch.branch_meta.eff_index.dense_ordinal())
                {
                    return true;
                }
                if let PendingIo::Offer(offer) = &operation.pending_io
                    && offer.has_staged_transport()
                {
                    return true;
                }
            }
        }
        false
    }

    /// Full owner destruction clears the preattached session guard. Transfer
    /// retirement preserves it. Under drained kernel access and without a
    /// fault, RetiredViewCustody proves this authority cannot be recreated.
    fn nullable_terminal_resource_disposed(&self, role: u8) -> bool {
        let Some(view) = self.views.get(role) else {
            return false;
        };
        if view.public_header.view_generation() == 0
            || view.public_header.generation() != 0
            || self.context.public_generation.get() == 0
            || self.session_fault().is_some()
            || core::ptr::eq(&view.public_header, self.public_header)
        {
            return false;
        }
        // SAFETY: this retired view is distinct from the current view. The
        // common cursor borrow excludes another kernel or partial cleanup.
        // Every published logical view has its session lane in guard slot 0.
        let io = unsafe { &*view.io.get() };
        io.guards.get(0).is_some_and(Option::is_none)
    }

    /// Actual custody is either here, a checked nonrepeating departure to
    /// another actor, or a positively certified completed disposal. Absence
    /// of a local view alone supplies no evidence.
    /// For live or transferred custody, the full source catalogue rules out
    /// later restoration, including an earlier retained roll. Completed
    /// disposal instead consumes all physical authority permanently.
    fn nullable_terminal_resource_excludes_sender(
        &self,
        body: ScopeId,
        role: u8,
        excluded: u8,
        allow_later_closure: bool,
    ) -> bool {
        if self.nullable_terminal_resource_disposed(role) {
            return true;
        }
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        if self
            .views
            .get(role)
            .is_some_and(|view| view.public_header.generation() != 0)
            && self.nullable_terminal_foreign_no_restore(
                body,
                None,
                role,
                excluded,
                allow_later_closure,
            )
        {
            return true;
        }
        for departure in 0..program.columns.atom_count() {
            if program.event_endpoint(departure) != Some(role)
                || !program.source_nonrepeating(departure)
                || !self.nullable_roll_precedes(body, departure)
                || !self.nullable_source_row_done(departure, RoleLocalDirection::Send)
            {
                continue;
            }
            let Some([sender, receiver]) = self.nullable_concrete_actors(departure) else {
                continue;
            };
            if sender == owner
                && receiver != owner
                && receiver != excluded
                && self.nullable_terminal_foreign_no_restore(
                    body,
                    Some(departure),
                    role,
                    excluded,
                    allow_later_closure,
                )
            {
                return true;
            }
        }
        false
    }

    /// Every original child head is foreign and its required actual carrier
    /// (or Endpoint payload) is unavailable to that sender. Unknown ownership
    /// or an uncovered head refuses the certificate.
    fn nullable_terminal_foreign_heads_unavailable(
        &self,
        body: ScopeId,
        first: usize,
        end: usize,
        allow_later_closure: bool,
    ) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        let mut present = false;
        for head in first..end {
            if !program.source_event_is_head(first, head) {
                continue;
            }
            present = true;
            let Some([sender, _]) = self.nullable_concrete_actors(head) else {
                return false;
            };
            if sender == owner {
                return false;
            }
            let atom = program.event_atom_at(head);
            let required = [
                Some(atom.from),
                match atom.payload {
                    EventPayload::Endpoint(role) => Some(role),
                    EventPayload::Wire(_) => None,
                },
            ];
            let blocked = required.into_iter().flatten().any(|role| {
                self.nullable_terminal_resource_excludes_sender(
                    body,
                    role,
                    sender,
                    allow_later_closure,
                )
            });
            if !blocked {
                return false;
            }
        }
        present
    }

    /// A foreign nested sender cannot be inferred quiet from this actor's
    /// old completion bits. Local nested senders are covered by the real
    /// pending reset scan and this same ancestor cut before a new acceptance.
    fn nullable_terminal_foreign_children_closed(
        &self,
        parent: ScopeId,
        first: usize,
        stop: usize,
        allow_later_closure: bool,
    ) -> bool {
        let program = &self.context.program;
        let owner = self.progress.cursor.role();
        for marker in 0..program.source_scope_marker_count() {
            let Some((child, start, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if child == parent || start < first || end > stop {
                continue;
            }
            // A distinct min-zero child can omit an original entry. The
            // initial terminal subset does not guess that child's context.
            if self.source_roll_allows_empty(child) {
                return false;
            }
            let has_foreign = (start..end).any(|head| {
                program.source_event_is_head(start, head)
                    && !self
                        .nullable_concrete_actors(head)
                        .is_some_and(|actors| actors[0] == owner)
            });
            if has_foreign
                && !self.nullable_terminal_foreign_heads_unavailable(
                    parent,
                    start,
                    end,
                    allow_later_closure,
                )
            {
                return false;
            }
        }
        true
    }

    /// A strictly later nullable body's real head can leave independently
    /// when its full key is absent from every raw earlier-body operation.
    /// This is an intermediate value transfer, not an earlier terminal cut.
    /// The caller continues through the later body's ordinary resource cut.
    /// NullableHeadWithdrawal proves pointwise custody and trace preservation;
    /// an unconditional nonrepeating target cannot reset either body.
    /// NullableWithdrawalContext preserves the complete leaf's original keys
    /// without treating its first atom's internal route arm as a scope-wide
    /// requirement. The ordinary later-body resource cut still follows.
    pub(super) fn nullable_terminal_independent_head_retirement(
        &self,
        body: ScopeId,
        target: usize,
    ) -> bool {
        let program = &self.context.program;
        let Some(role) = program.event_endpoint(target) else {
            return false;
        };
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        let owner = self.progress.cursor.role();
        if !program.source_unconditional_once(target)
            || self.nullable_scope_uses(body, role)
            || !self
                .nullable_terminal_original_actors(target)
                .is_some_and(|actors| actors[0] == owner && actors[1] != owner)
        {
            return false;
        }
        for marker in 0..program.source_scope_marker_count() {
            let Some((later, start, end)) = program.source_roll_at(marker) else {
                continue;
            };
            if first >= stop
                || start >= end
                || start < stop
                || !self.source_roll_allows_empty(later)
                || !self.nullable_roll_precedes(body, start)
                || !self.nullable_roll_precedes(later, target)
                || !self.nullable_terminal_leaf_head_permanent(start, role)
            {
                continue;
            }
            if (start..end).any(|head| {
                let atom = program.event_atom_at(head);
                program.source_event_is_head(start, head)
                    && atom.from == role
                    && atom.from != atom.to
                    && matches!(atom.payload, EventPayload::Wire(_))
                    && self
                        .nullable_terminal_original_actors(head)
                        .is_some_and(|actors| actors[0] == owner)
            }) {
                return true;
            }
        }
        false
    }

    /// An unused affine payload may reach a final source sink without
    /// closing this body. Every original row strictly precedes that send;
    /// every receiver action is unconditional and nonrepeating. Thus this
    /// receipt cannot enable a later or repeated receiver action to export
    /// permission for the still-live body. Unknown actors refuse the check.
    fn nullable_terminal_final_endpoint_sink(&self, body: ScopeId, target: usize) -> bool {
        let program = &self.context.program;
        let Some(role) = program.event_endpoint(target) else {
            return false;
        };
        // Last ordinal is only a cheap necessary filter. The full source
        // relation below still excludes a last row in a parallel sibling.
        if !program.source_unconditional_once(target)
            || target + 1 != program.columns.atom_count()
            || self.nullable_scope_uses(body, role)
            || !self.nullable_roll_precedes(body, target)
        {
            return false;
        }
        let Some([sender, receiver]) = self.nullable_terminal_original_actors(target) else {
            return false;
        };
        if sender != self.progress.cursor.role() || sender == receiver {
            return false;
        }
        (0..program.columns.atom_count()).all(|event| {
            if event == target {
                return true;
            }
            if !program.source_precedes(event, target) {
                return false;
            }
            self.nullable_terminal_original_actors(event)
                .is_some_and(|actors| {
                    (actors[0] != receiver && actors[1] != receiver)
                        || program.source_unconditional_once(event)
                })
        })
    }

    pub(super) fn nullable_terminal_event(
        &self,
        body: ScopeId,
        target: usize,
        inside: bool,
    ) -> Result<(), EventAdmissionError> {
        if !inside {
            // A source-controlled remote certificate has an explicit sender
            // cut. Failure to establish actual retired heads is not a reason
            // to skip this guard and let a later receiver infer permission.
            self.nullable_controlled_sender(body, target)?;
        }
        let after = (!inside).then_some(target);
        if !self.nullable_terminal_heads_departed(body, after) {
            return Ok(());
        }
        if !inside && self.nullable_terminal_independent_head_retirement(body, target) {
            // Do not turn the earlier body into a completed visit. Its own
            // accepted/partial execution stays live; real terminal sends
            // still need the complete cut below. No row or credit is changed.
            return Ok(());
        }
        if !inside && self.nullable_terminal_final_endpoint_sink(body, target) {
            // Only this unused payload moves. In particular, neither this
            // body's pending receipts nor its invocation become complete.
            return Ok(());
        }
        let closed = self.nullable_terminal_cut(body);
        if inside {
            // The current partial visit can finish, including its necessary
            // inner retries. Once the same visit is actually drained and its
            // real outer heads are gone, any further B call is a new attempt.
            if closed.is_ok() {
                return Err(EventAdmissionError::EntryViewUnavailable);
            }
            Ok(())
        } else {
            closed
        }
    }
}
