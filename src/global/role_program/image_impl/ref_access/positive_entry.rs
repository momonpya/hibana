//! Check selector exclusion against the existing immutable image.
use super::{PackedLaneRange, RoleImageRef, invalid_resident_descriptor};
use crate::{
    eff::EventPayload,
    global::{
        const_dsl::{PositiveEntryGuard, PositiveEntrySource, ScopeId},
        typestate::LocalConflict,
    },
};

impl RoleImageRef {
    const fn positive_entry_route_extent(&self, slot: usize) -> PackedLaneRange {
        let left = self.route_arm_event_row_by_slot(slot, 0);
        let right = self.route_arm_event_row_by_slot(slot, 1);
        if left.is_zero_len() {
            right
        } else if right.is_zero_len() {
            left
        } else {
            let first = if left.start() < right.start() {
                left.start()
            } else {
                right.start()
            };
            let stop = if left.end() > right.end() {
                left.end()
            } else {
                right.end()
            };
            PackedLaneRange::new(first, stop - first)
        }
    }

    /// None is a malformed or exhausted parent chain, never evidence of
    /// independence. Every actual reentrant slot is checked by the caller.
    const fn positive_entry_route_reset_affects(
        &self,
        restarting: ScopeId,
        target: ScopeId,
    ) -> Option<bool> {
        if restarting.same(target) {
            return Some(true);
        }
        let mut child = target;
        let mut depth = 0;
        while depth < self.footprint().route_scope_count + 1 {
            let Some(slot) = self.route_scope_slot(child) else {
                return None;
            };
            match self.route_scope_conflict_by_slot(slot).to_conflict() {
                None => return Some(false),
                Some(LocalConflict::RouteArm { scope, .. }) => {
                    if scope.same(restarting) {
                        return Some(true);
                    }
                    child = scope;
                }
                Some(_) => return None,
            }
            depth += 1;
        }
        None
    }

    pub(super) const fn positive_entry_choice_is_permanent(&self, scope: ScopeId) -> bool {
        let Some(scope_slot) = self.route_scope_slot(scope) else {
            return false;
        };
        let extent = self.positive_entry_route_extent(scope_slot);
        if extent.is_zero_len() {
            return false;
        }
        // Body reset clears choices using these actual local extents, not
        // source-event ordinals. Inspect every roll, including inactive arms.
        let mut slot = 0;
        while let Some(row) = self.roll_scope_row(slot) {
            let body = row.event_row();
            if body.start() <= extent.start() && extent.end() <= body.end() {
                return false;
            }
            slot += 1;
        }
        slot = 0;
        while slot < self.footprint().route_scope_count {
            if self.route_scope_reentry_by_slot(slot) {
                let Some(restarting) = self.route_scope_by_slot(slot) else {
                    return false;
                };
                if !matches!(
                    self.positive_entry_route_reset_affects(restarting, scope),
                    Some(false)
                ) {
                    return false;
                }
            }
            slot += 1;
        }
        true
    }

    pub(crate) const fn positive_entry_receipt_choice(
        &self,
        departure: usize,
        receipt: usize,
    ) -> Option<(ScopeId, u8)> {
        if receipt >= self.local_step_count() {
            return None;
        }
        PositiveEntrySource::<0>::Compiled(self.program)
            .incompatible_guard_choice(departure, self.local_step_effect(receipt).dense_ordinal())
    }

    /// Read the complete G receipt slice and every reset range. The shared
    /// source witness excludes nested scopes and entering-arm header bypasses.
    pub(crate) const fn positive_entry_receipts(
        &self,
        head: usize,
        later: usize,
    ) -> Option<(u8, usize, PackedLaneRange)> {
        let source = PositiveEntrySource::<0>::Compiled(self.program);
        let Some(guard) = source.witness(head, later) else {
            return None;
        };
        self.positive_entry_receipts_with_guard(head, guard)
    }

    // The caller supplies the complete witness from this same immutable
    // source. Query factoring is checked in PositiveEntryCertificateSharing;
    // all receipt and reset checks below are preserved. The complete loop
    // transposition is checked in EntryReceiptTranspose.
    const fn positive_entry_receipts_with_guard(
        &self,
        head: usize,
        guard: PositiveEntryGuard,
    ) -> Option<(u8, usize, PackedLaneRange)> {
        if guard.actor != self.role {
            return None;
        }
        let Some(scope) = self.program.source_roll_containing(head, head + 1) else {
            return None;
        };
        let mut old_slot = 0;
        loop {
            let Some(row) = self.roll_scope_row(old_slot) else {
                return None;
            };
            if row.scope().same(scope) {
                break;
            }
            old_slot += 1;
        }
        let entries = self.roll_entry_range(old_slot);
        let mut entry = entries.start();
        let receipts = loop {
            if entry == entries.end() {
                return None;
            }
            let (role, actor) = self.roll_entry_view(entry);
            if role == guard.role && actor == guard.actor as u16 {
                break self.roll_entry_receipts(entry);
            }
            entry += 1;
        };
        // Keep the entire catalog. A raw row can leave the live done/reset
        // partition only with this same exact source and local choice proof.
        let mut receipt = receipts.start();
        while receipt < receipts.end() {
            let event = self.owned_receipt(receipt).0 as usize;
            if let Some((choice, _)) = self.positive_entry_receipt_choice(guard.departure, event) {
                if !self.positive_entry_choice_is_permanent(choice) {
                    return None;
                }
            } else {
                // Only the source-checked old linear roll may reset an
                // unexcluded G receipt. Inspect every other roll range.
                let mut slot = 0;
                while let Some(row) = self.roll_scope_row(slot) {
                    let range = row.event_row();
                    if !row.scope().same(scope) && range.start() <= event && event < range.end() {
                        return None;
                    }
                    slot += 1;
                }
                // Check both arms' complete extent, including holes,
                // regardless of current arm. No reset row is omitted.
                slot = 0;
                while slot < self.footprint().route_scope_count {
                    if self.route_scope_reentry_by_slot(slot) {
                        let extent = self.positive_entry_route_extent(slot);
                        if extent.start() <= event && event < extent.end() {
                            return None;
                        }
                    }
                    slot += 1;
                }
            }
            receipt += 1;
        }
        Some((guard.role, guard.departure, receipts))
    }

    /// Refuse any static source witness whose actual local image fails its
    /// complete receipt/reset certificate. Nothing is stored as runtime state.
    pub(super) const fn validate_positive_entry_certificates(&self) {
        if self.program.actor_binding_at(0).is_none() {
            return;
        }
        let source = PositiveEntrySource::<0>::Compiled(self.program);
        let mut slot = 0;
        while let Some(row) = self.roll_scope_row(slot) {
            let Some((head, _, _)) = self.program.source_scope_bounds(row.scope()) else {
                invalid_resident_descriptor();
            };
            let old = self.program.event_atom_at(head);
            if matches!(old.payload, EventPayload::Wire(_))
                && matches!(self.program.actor_binding_at(head), Some([actor, _]) if actor == self.role as u16)
                && source.has_linear_entry_head(head)
            {
                let mut later = head + 1;
                while later < self.program.columns.atom_count() {
                    let next = self.program.event_atom_at(later);
                    if old.from == next.from
                        && old.label == next.label
                        && old.payload.selector_bits() == next.payload.selector_bits()
                        && let Some(guard) = source.witness(head, later)
                        && self
                            .positive_entry_receipts_with_guard(head, guard)
                            .is_none()
                    {
                        invalid_resident_descriptor();
                    }
                    later += 1;
                }
            }
            slot += 1;
        }
    }
}
