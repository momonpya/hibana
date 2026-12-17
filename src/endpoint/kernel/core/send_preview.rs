use super::send_preview_authority::ControllerSendPreview;
use core::{cell::Cell, task::Poll};

use super::{
    CommitEventRow, CommitRow, OperationKernel, PublicActiveOp, ScopeId, SendError, SendMeta,
    SendPreviewError, SendResult, StateIndex, Transport, state_index_to_usize,
};

#[cfg(all(test, hibana_repo_tests))]
#[path = "send_preview_tests.rs"]
mod tests;

impl<'r, T> OperationKernel<'_, 'r, T>
where
    T: Transport + 'r,
{
    fn permanently_departed_entry(&self, head: usize) -> bool {
        let program = &self.context.program;
        if program.source_nonrepeating(head) {
            return false;
        }
        let Some(scope) = program.source_roll_containing(head, head + 1) else {
            return false;
        };
        if !matches!(program.source_scope_bounds(scope), Some((start, _, _)) if start == head) {
            return false;
        }
        let old = program.event_atom_at(head);
        self.progress
            .cursor
            .declared_send_candidates(old.from, old.label)
            .any(|index| {
                let Some(row) = self.progress.cursor.event_row_at(index) else {
                    return false;
                };
                let later = row.effect().dense_ordinal();
                let Some(role) = self.progress.cursor.completed_positive_entry_guard(
                    head,
                    later,
                    &mut |scope| self.selected_arm_for_scope(scope),
                ) else {
                    return false;
                };
                self.views
                    .get(role)
                    .is_none_or(|view| view.public_header.generation() == 0)
            })
    }

    fn poll_send_entry_views(&self, meta: SendMeta, index: StateIndex) -> Poll<SendResult<()>> {
        let step = self
            .progress
            .cursor
            .relocatable_resident_lane_step_at_index(
                state_index_to_usize(index),
                usize::from(meta.lane),
            )
            .map_err(|_| SendError::PhaseInvariant)?;
        let event = CommitEventRow::new(
            meta.eff_index,
            meta.label,
            meta.origin,
            CommitRow::from_send_meta(meta),
            step,
        );
        match self.preflight_roll_entry_views(Some(event)) {
            Ok(_) => Poll::Ready(Ok(())),
            Err(crate::global::typestate::EventAdmissionError::OtherViewPending) => Poll::Pending,
            Err(crate::global::typestate::EventAdmissionError::EntryViewUnavailable)
                if self.operation.public_active_op == PublicActiveOp::Send
                    && matches!(meta.payload_kind, crate::eff::EventPayload::Wire(_)) =>
            {
                Poll::Ready(Err(SendError::Unavailable))
            }
            Err(
                crate::global::typestate::EventAdmissionError::Invariant
                | crate::global::typestate::EventAdmissionError::EntryViewUnavailable,
            ) => Poll::Ready(Err(SendError::PhaseInvariant)),
            Err(
                crate::global::typestate::EventAdmissionError::PredecessorPending
                | crate::global::typestate::EventAdmissionError::HeldPredecessorPending,
            ) => Poll::Ready(Err(SendError::OutOfOrder)),
        }
    }

    /// A fresh resolver can select an independent head of another live view.
    /// Retain only an ordinary Wire request at its exact opposite source head.
    /// The selected subtree must never use this borrowed Endpoint, including
    /// as a moved payload, so holding the request cannot block that workflow.
    fn inactive_coowned_head_can_wait(
        &self,
        scope: ScopeId,
        selected: u8,
        original: usize,
    ) -> bool {
        if self.operation.public_active_op != PublicActiveOp::Send
            || !self.progress.cursor.route_scope_reentry(scope)
            || self.progress.cursor.route_scope_resolver(scope).is_none()
            || self.selected_arm_for_scope(scope).is_some()
            || self.parked_preview_arm_for_scope(scope).is_some()
            || !self.is_route_controller(scope)
            || self.has_other_active_operations()
        {
            return false;
        }
        let Some(row) = self.progress.cursor.event_row_at(original) else {
            return false;
        };
        let view = self.public_header.role();
        if row.logical_role() != view
            || !matches!(row.atom().payload, crate::eff::EventPayload::Wire(_))
            || !self.permits_event(original)
            || !self.owns_lane(usize::from(row.atom().lane))
            || self.public_header.generation() == 0
        {
            return false;
        }
        let program = &self.context.program;
        let Some((start, split, stop)) = program.source_route_bounds(scope) else {
            return false;
        };
        let (selected_range, opposite_range) = match selected {
            0 => (start..split, split..stop),
            1 => (split..stop, start..split),
            _ => return false,
        };
        let event = row.effect().dense_ordinal();
        let owned_head = |head| match program.actor_binding_at(head) {
            Some([owner, _]) => {
                program.selected_actor(owner, &mut |known| self.selected_arm_for_scope(known))
                    == Some(self.progress.cursor.role())
            }
            None => program.event_roles(head).0 == self.progress.cursor.role(),
        };
        if !opposite_range.contains(&event)
            || program.event_roles(event).0 != view
            || !program.source_event_is_head(opposite_range.start, event)
            || !owned_head(event)
            || selected_range.clone().any(|event| {
                let atom = program.event_atom_at(event);
                atom.from == view
                    || atom.to == view
                    || atom.payload == crate::eff::EventPayload::Endpoint(view)
            })
        {
            return false;
        }
        let first = selected_range.start;
        selected_range.into_iter().any(|event| {
            let other = program.event_roles(event).0;
            if other == view || !program.source_event_is_head(first, event) || !owned_head(event) {
                return false;
            }
            let Some(other_view) = self.views.get(other) else {
                return false;
            };
            if other_view.public_header.actor() != self.public_header.actor()
                || other_view.public_header.generation() != self.public_header.generation()
            {
                return false;
            }
            // SAFETY: the common actor progress lease excludes another kernel.
            // This distinct view cannot alias the mutable current operation.
            let phase = unsafe { (*other_view.primary_operation().state.get()).public_active_op };
            !matches!(
                phase,
                PublicActiveOp::SendPayload | PublicActiveOp::Poisoned
            )
        })
    }

    /// A callback can decline only an exact ordinary Wire head of this issued
    /// logical view. The existing registry dispatch and current kernel lease
    /// bind the program, actor, generation and resolver before this query.
    /// Prior completed visits stay recorded; a live or parked selection wins.
    pub(in crate::endpoint::kernel::core) fn temporary_resolver_unavailable_for_contract(
        &self,
        scope: ScopeId,
        resolver_id: u16,
        label: u8,
        payload: crate::eff::EventPayload,
    ) -> bool {
        if self.operation.public_active_op != PublicActiveOp::Send
            || !matches!(payload, crate::eff::EventPayload::Wire(_))
            || self.session_fault().is_some()
            || self.public_header.generation() == 0
            || self
                .views
                .get(self.public_header.role())
                .is_none_or(|view| !core::ptr::eq(&view.public_header, self.public_header))
            || self.has_other_active_operations()
            || !self.is_route_controller(scope)
            || self.selected_live_arm_for_scope(scope).is_some()
            || self.parked_preview_arm_for_scope(scope).is_some()
            || !self
                .progress
                .cursor
                .route_scope_resolver(scope)
                .is_some_and(|current| current.resolver_id() == resolver_id)
        {
            return false;
        }
        let program = &self.context.program;
        let Some((start, split, stop)) = program.source_route_bounds(scope) else {
            return false;
        };
        let view = self.public_header.role();
        self.progress
            .cursor
            .declared_send_candidates(view, label)
            .any(|index| {
                let Some(row) = self.progress.cursor.event_row_at(index) else {
                    return false;
                };
                if row.logical_role() != view
                    || row.atom().payload != payload
                    || !self.permits_event(index)
                    || !self.owns_lane(usize::from(row.atom().lane))
                {
                    return false;
                }
                let event = row.effect().dense_ordinal();
                let arm_start = if start <= event && event < split {
                    start
                } else if split <= event && event < stop {
                    split
                } else {
                    return false;
                };
                if program.event_roles(event).0 != view
                    || !program.source_event_is_head(arm_start, event)
                {
                    return false;
                }
                match program.actor_binding_at(event) {
                    Some([owner, _]) => {
                        program
                            .selected_actor(owner, &mut |known| self.selected_arm_for_scope(known))
                            == Some(self.progress.cursor.role())
                    }
                    None => view == self.progress.cursor.role(),
                }
            })
    }

    #[inline]
    fn map_send_preview_error(error: SendPreviewError) -> Poll<SendError> {
        match error {
            SendPreviewError::Unavailable => Poll::Ready(SendError::OutOfOrder),
            SendPreviewError::InactiveResolverArm { .. } => Poll::Ready(SendError::OutOfOrder),
            SendPreviewError::OtherViewPending => Poll::Pending,
            SendPreviewError::Invariant => Poll::Ready(SendError::PhaseInvariant),
            SendPreviewError::OutOfOrder => Poll::Ready(SendError::OutOfOrder),
            SendPreviewError::LabelMismatch { expected, actual } => {
                Poll::Ready(SendError::LabelMismatch { expected, actual })
            }
            SendPreviewError::PayloadMismatch { expected, actual } => {
                Poll::Ready(SendError::PayloadMismatch { expected, actual })
            }
        }
    }

    /// Preview the current send transition without advancing the cursor.
    ///
    /// A declared borrowed-payload contract with an unavailable source prefix
    /// is refused before callbacks or I/O without faulting. Scope mismatches,
    /// owned sends and resolver rejection retain their terminal boundaries.
    /// After a valid dynamic resolver answer, an exact contract in its opposite
    /// arm can also be unavailable before payload admission. That answer may
    /// emit a resolver audit; it does not publish a rejected send or choice.
    #[inline(never)]
    pub(crate) fn poll_send_preview(
        &mut self,
        target_label: u8,
        target_payload: crate::eff::EventPayload,
    ) -> Poll<SendResult<crate::endpoint::kernel::SendPreview>> {
        let mut result = (|| {
            if let Some(kind) = self.session_fault() {
                return Poll::Ready(Err(SendError::SessionFault(kind)));
            }
            match self.operation.public_active_op {
                PublicActiveOp::Send => {}
                PublicActiveOp::BranchSend => {
                    let preview = self.preview_branch_send_meta(target_label, target_payload)?;
                    let (meta, index, _) = preview.into_parts();
                    return self.poll_send_entry_views(meta, index).map_ok(|()| preview);
                }
                PublicActiveOp::Poisoned
                | PublicActiveOp::Idle
                | PublicActiveOp::Recv
                | PublicActiveOp::Offer
                | PublicActiveOp::RouteBranch
                | PublicActiveOp::BranchRecv
                | PublicActiveOp::SendPayload => {
                    return Poll::Ready(Err(SendError::PhaseInvariant));
                }
            }
            let preview_error = Cell::new(None::<SendError>);
            let temporary_refusal = Cell::new(false);
            let preview_result = {
                let endpoint = &*self;
                let held = endpoint.held;
                let actor = endpoint.public_header.actor();
                let borrowed = |role| held.is_some_and(|views| views.contains(actor, role));
                let mut selector = crate::global::typestate::MessageSelector::new(
                    self.public_header.role(),
                    target_label,
                    target_payload,
                );

                let bounds = endpoint.region.bounds();
                selector.borrowed = endpoint.operation_borrow(&bounds, &borrowed);
                let excluded_entry = |event| endpoint.permanently_departed_entry(event);
                selector.excluded_entry = Some(&excluded_entry);

                let mut committed_arm_for_scope = |scope| endpoint.selected_arm_for_scope(scope);
                let mut preview_controller_arm_for_scope = |scope| match endpoint
                    .preview_controller_send_arm_for_scope(scope, target_label, target_payload)
                {
                    Ok(ControllerSendPreview::Selected(arm)) => Some(arm),
                    Ok(ControllerSendPreview::Unresolved) => None,
                    Ok(ControllerSendPreview::Unavailable) => {
                        temporary_refusal.set(true);
                        None
                    }
                    Err(error) => {
                        preview_error.set(Some(error));
                        None
                    }
                };
                let mut selected_arm_for_scope =
                    |scope| match endpoint.preview_send_arm_for_scope(scope) {
                        Ok(arm) => arm,
                        Err(error) => {
                            preview_error.set(Some(error));
                            None
                        }
                    };
                let mut lane_for_contract_or_offer = |scope, label, schema| {
                    endpoint.lane_for_contract_or_offer(scope, label, schema)
                };
                endpoint.progress.cursor.send_preview_meta_for_contract(
                    selector,
                    &mut committed_arm_for_scope,
                    &mut preview_controller_arm_for_scope,
                    &mut selected_arm_for_scope,
                    &mut lane_for_contract_or_offer,
                )
            };
            if let Some(error) = preview_error.get() {
                return Poll::Ready(Err(error));
            }
            // Existing callback errors keep their exact last-error order.
            // A temporary nonselection never overwrites or conceals one.
            if temporary_refusal.get() {
                return Poll::Ready(Err(SendError::Unavailable));
            }
            let preview_result = match preview_result {
                Err(SendPreviewError::InactiveResolverArm {
                    scope,
                    selected,
                    original,
                }) => {
                    if self.inactive_coowned_head_can_wait(scope, selected, original) {
                        return Poll::Pending;
                    }
                    Err(SendPreviewError::Unavailable)
                }
                other => other,
            };
            let (meta, cursor_index) = match preview_result {
                Ok(preview) => preview,
                Err(SendPreviewError::Unavailable)
                    if matches!(target_payload, crate::eff::EventPayload::Wire(_))
                        && self
                            .progress
                            .cursor
                            .declared_send_candidates(self.public_header.role(), target_label)
                            .any(|index| {
                                self.permits_event(index)
                                    && self
                                        .progress
                                        .cursor
                                        .event_row_at(index)
                                        .is_some_and(|row| row.atom().payload == target_payload)
                            }) =>
                {
                    return Poll::Ready(Err(SendError::Unavailable));
                }
                Err(error) => match Self::map_send_preview_error(error) {
                    Poll::Pending => return Poll::Pending,
                    Poll::Ready(error) => return Poll::Ready(Err(error)),
                },
            };
            if meta.payload_kind != target_payload {
                return Poll::Ready(Err(SendError::PayloadMismatch {
                    expected: meta.payload_kind,
                    actual: target_payload,
                }));
            }
            if !self.region.contains(meta.eff_index.dense_ordinal()) {
                return Poll::Ready(Err(SendError::PhaseInvariant));
            }
            match self.poll_send_entry_views(meta, cursor_index) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(result) => result?,
            }
            let route_authority = self.prepare_send_route_authority(
                &meta,
                target_label,
                state_index_to_usize(cursor_index),
            )?;
            Poll::Ready(Ok(
                crate::endpoint::kernel::SendPreview::with_route_authority(
                    meta,
                    cursor_index,
                    route_authority,
                ),
            ))
        })();
        self.reconcile_retirements();
        if let Some(kind) = self.session_fault() {
            result = Poll::Ready(Err(SendError::SessionFault(kind)));
        }
        result
    }
}
