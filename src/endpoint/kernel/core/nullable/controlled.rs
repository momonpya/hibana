//! Checked remote terminal receipt; qualification uses the private fixture.
//!
//! NullableControlledReceipt03: a real nonrepeating wire receive carries a
//! terminal cut checked before its actual transport acceptance. No resident
//! receipt bit, epoch, owner field or visit credit is added by these queries.

use super::{
    EventAdmissionError, EventPayload, OperationKernel, RoleLocalDirection, ScopeId, Transport,
};

impl<'r, T: Transport + 'r> OperationKernel<'_, 'r, T> {
    /// Source-only shape, before resolving conditional physical actors.
    /// Unknown actor facts must not make the sender skip a cut which a later
    /// receiver could discover after observing more actual source choices.
    fn nullable_controlled_shape(
        &self,
        body: ScopeId,
        role: u8,
        departure: usize,
        receipt: usize,
    ) -> bool {
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        let wire = program.event_atom_at(receipt);
        if !matches!(wire.payload, EventPayload::Wire(_))
            || wire.from == wire.to
            || program.event_endpoint(departure) != Some(role)
            || !program.source_nonrepeating(receipt)
            || !program.source_nonrepeating(departure)
            || !self.nullable_roll_precedes(body, receipt)
            || !self.nullable_roll_precedes(body, departure)
            || !self.nullable_terminal_hard_edge(receipt, departure)
            || !program.source_routes_required_in_context((departure, departure + 1), receipt)
        {
            return false;
        }
        let mut present = false;
        for head in first..stop {
            if !program.source_event_is_head(first, head) {
                continue;
            }
            present = true;
            let head_atom = program.event_atom_at(head);
            if head_atom.from == head_atom.to
                || !matches!(head_atom.payload, EventPayload::Wire(_))
                || !(stop..receipt).any(|retirement| {
                    program.event_endpoint(retirement) == Some(head_atom.from)
                        && program.source_nonrepeating(retirement)
                        && self.nullable_roll_precedes(body, retirement)
                        && self.nullable_terminal_hard_edge(retirement, receipt)
                })
            {
                return false;
            }
        }
        present
    }

    fn nullable_controlled_entry_owner(&self, body: ScopeId, role: u8) -> Option<u8> {
        let program = &self.context.program;
        let (first, _, stop) = program.source_scope_bounds(body)?;
        for event in first..stop {
            let atom = program.event_atom_at(event);
            let side = if atom.from == role || atom.payload == EventPayload::Endpoint(role) {
                0
            } else if atom.to == role {
                1
            } else {
                continue;
            };
            return Some(self.nullable_concrete_actors(event)?[side]);
        }
        None
    }

    /// Full immutable geometry. Err means a structurally possible certificate
    /// is not established, not that a future choice may be guessed. The
    /// constructor checks every selected closing path against the complete
    /// potential head/future catalogue (ControlledAlternatives03). A receiver
    /// need not observe the sender's private closing choice: the sender hook
    /// separately requires the actual nonrepeating head SEND commits.
    fn nullable_controlled_geometry(
        &self,
        body: ScopeId,
        role: u8,
        departure: usize,
        receipt: usize,
    ) -> Result<Option<(u8, u8)>, EventAdmissionError> {
        if !self.nullable_controlled_shape(body, role, departure, receipt) {
            return Ok(None);
        }
        let program = &self.context.program;
        let Some((first, _, stop)) = program.source_scope_bounds(body) else {
            return Err(EventAdmissionError::Invariant);
        };
        let [coordinator, receiver] = self
            .nullable_concrete_actors(receipt)
            .ok_or(EventAdmissionError::OtherViewPending)?;
        let [sender, destination] = self
            .nullable_concrete_actors(departure)
            .ok_or(EventAdmissionError::OtherViewPending)?;
        let entry = self
            .nullable_controlled_entry_owner(body, role)
            .ok_or(EventAdmissionError::OtherViewPending)?;
        if coordinator == receiver
            || receiver != sender
            || receiver != entry
            || sender == destination
        {
            return Ok(None);
        }
        for head in first..stop {
            if !program.source_event_is_head(first, head) {
                continue;
            }
            let actors = self
                .nullable_concrete_actors(head)
                .ok_or(EventAdmissionError::OtherViewPending)?;
            if actors[0] != coordinator {
                return Ok(None);
            }
            let head_role = program.event_roles(head).0;
            let mut proved = false;
            for retirement in stop..receipt {
                if program.event_endpoint(retirement) != Some(head_role)
                    || !program.source_nonrepeating(retirement)
                    || !self.nullable_roll_precedes(body, retirement)
                    || !self.nullable_terminal_hard_edge(retirement, receipt)
                {
                    continue;
                }
                let [from, to] = self
                    .nullable_concrete_actors(retirement)
                    .ok_or(EventAdmissionError::OtherViewPending)?;
                if from == coordinator
                    && to != coordinator
                    && self.nullable_terminal_no_restore(
                        body,
                        Some(retirement),
                        head_role,
                        coordinator,
                    )
                {
                    proved = true;
                    break;
                }
            }
            if !proved {
                return Err(EventAdmissionError::OtherViewPending);
            }
        }
        Ok(Some((coordinator, receiver)))
    }

    /// Explicit sender-side hook. The ordinary wire is never accepted merely
    /// because its own local dependency bits happen to be complete.
    pub(super) fn nullable_controlled_sender(
        &self,
        body: ScopeId,
        receipt: usize,
    ) -> Result<(), EventAdmissionError> {
        let program = &self.context.program;
        let wire = program.event_atom_at(receipt);
        if !matches!(wire.payload, EventPayload::Wire(_))
            || wire.from == wire.to
            || !program.source_nonrepeating(receipt)
        {
            return Ok(());
        }
        // This method runs during both send and receive preflight. Only the
        // actual normalized sender evaluates its own dynamic terminal cut.
        if !self
            .nullable_concrete_actors(receipt)
            .is_some_and(|actors| actors[0] == self.progress.cursor.role())
        {
            return Ok(());
        }
        for departure in receipt + 1..program.columns.atom_count() {
            let Some(role) = program.event_endpoint(departure) else {
                continue;
            };
            if !self.nullable_scope_uses(body, role) {
                continue;
            }
            let Some((coordinator, _)) =
                self.nullable_controlled_geometry(body, role, departure, receipt)?
            else {
                continue;
            };
            if coordinator != self.progress.cursor.role()
                || !self.nullable_terminal_heads_departed(body, Some(receipt))
            {
                return Err(EventAdmissionError::OtherViewPending);
            }
            self.nullable_terminal_cut(body)?;
        }
        Ok(())
    }

    /// The receiver has only the real immutable source row plus its existing
    /// RECV commit. A selected/queued/accepted wire grants no permission.
    pub(in crate::endpoint::kernel::core::nullable) fn nullable_controlled_receipt(
        &self,
        body: ScopeId,
        role: u8,
        departure: usize,
    ) -> bool {
        let program = &self.context.program;
        let Some((_, _, stop)) = program.source_scope_bounds(body) else {
            return false;
        };
        if !program.source_nonrepeating(departure) {
            return false;
        }
        for receipt in stop..departure {
            if !self.nullable_source_row_done(receipt, RoleLocalDirection::Recv) {
                continue;
            }
            if self
                .nullable_controlled_geometry(body, role, departure, receipt)
                .ok()
                .flatten()
                .is_some_and(|(_, receiver)| receiver == self.progress.cursor.role())
            {
                return true;
            }
        }
        false
    }
}
