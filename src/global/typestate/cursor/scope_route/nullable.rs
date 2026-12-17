//! Read-only structural queries for the separately checked nullable cut.
//!
//! These queries do not admit transport, complete rows, select arms, reset a
//! visit, or create retained completion. A kernel cut must guard every actual
//! first entry and continuation, including a request before its later loan.

use super::super::{EventCursor, ScopeId};
use super::ConflictAdmission;
use crate::eff::EventPayload;
use crate::global::role_program::RoleLocalDirection;

#[cfg(all(test, hibana_repo_tests))]
#[path = "nullable/tests.rs"]
mod tests;

impl EventCursor {
    /// Reuse only a checked row from this exact immutable source program.
    /// Absence is distinct from a present row whose minimum is positive.
    pub(crate) fn resident_roll_minimum(
        &self,
        program: &crate::global::compiled::images::CompiledProgramRef,
        scope: ScopeId,
    ) -> Option<bool> {
        if !core::ptr::eq(self.program_ref(), program) {
            return None;
        }
        // An invalid raw query belongs to the original source fallback;
        // never send its kind or absent sentinel to an ordinal lookup.
        let decoded = ScopeId::decode_raw(scope.raw())?;
        let local = self.machine().event_program();
        let slot = local.roll_scope_slot(decoded)?;
        let (resident, allows_empty, _) = local.roll_scope_minimum_by_slot(slot)?;
        resident.same(scope).then_some(allows_empty)
    }

    /// The exact source query without reading or writing ActorContext caches.
    /// A missing resident row keeps the original source fallback lazy.
    pub(crate) fn source_roll_allows_empty(
        &self,
        program: &crate::global::compiled::images::CompiledProgramRef,
        scope: ScopeId,
    ) -> bool {
        match self.resident_roll_minimum(program, scope) {
            Some(answer) => answer,
            None => program.source_roll_allows_empty(scope),
        }
    }

    /// Reuse only the checked minimum; every original order guard still runs.
    pub(crate) fn nullable_roll_precedes(
        &self,
        program: &crate::global::compiled::images::CompiledProgramRef,
        scope: ScopeId,
        after: usize,
    ) -> bool {
        match self.resident_roll_minimum(program, scope) {
            Some(false) => false,
            Some(true) => program.nullable_roll_precedes_after_minimum(scope, after),
            None => program.nullable_roll_precedes(scope, after),
        }
    }

    pub(crate) fn nullable_continuation_scopes(
        &self,
        target: usize,
    ) -> impl Iterator<Item = ScopeId> + '_ {
        let program = self.program_ref();
        let after = self
            .event_row_at(target)
            .map(|row| row.effect().dense_ordinal());
        (0..program.source_scope_marker_count()).filter_map(move |marker| {
            let after = after?;
            let (scope, _, _) = program.source_roll_at(marker)?;
            self.nullable_roll_precedes(program, scope, after)
                .then_some(scope)
        })
    }

    /// Existing source heads with an uncommitted row. Discovering a first
    /// nullable head never invokes the positive-roll reset machinery.
    pub(crate) fn nullable_first_entry_scopes<'a>(
        &'a self,
        target: usize,
        selected: &'a mut dyn FnMut(ScopeId) -> Option<u8>,
    ) -> impl Iterator<Item = ScopeId> + 'a {
        let row = self.event_row_at(target);
        row.into_iter()
            .flat_map(move |_| self.machine().event_program().roll_ancestors(target))
            .filter(move |&scope| {
                row.is_some_and(|row| {
                    self.machine()
                        .event_program()
                        .roll_scope_allows_empty(scope)
                        && !self.local_event_done(target)
                        && self.roll_scope_head_allows_index(
                            scope,
                            target,
                            row.atom().lane,
                            selected,
                        )
                })
            })
    }

    /// Region discovery for a genuine later par borrow. Borrowing discovers
    /// no accepted occurrence; its eventual head/send still needs the cut.
    pub(crate) fn nullable_roll_continuation_after(
        &self,
        index: usize,
        source: core::ops::Range<usize>,
    ) -> bool {
        if source.is_empty() {
            return false;
        }
        self.nullable_continuation_scopes(index).any(|scope| {
            self.program_ref()
                .source_scope_bounds(scope)
                .is_some_and(|(start, _, end)| start <= source.start && source.end <= end)
        })
    }

    /// A structural prefix may be considered by candidate discovery only.
    /// Actual discharge also requires the kernel's accepted-I/O/ownership cut.
    pub(in crate::global::typestate::cursor) fn nullable_predecessor_end(
        &self,
        predecessor: usize,
        target: usize,
    ) -> Option<usize> {
        let after = self.event_row_at(target)?.effect().dense_ordinal();
        let local = self.machine().event_program();
        // The sealed local roll table already records the minimum bit and
        // exact ancestor membership. A positive body never needs a scan of
        // all original source markers merely to reject this classification.
        local
            .roll_ancestors(predecessor)
            .filter(|&scope| local.roll_scope_allows_empty(scope))
            .filter_map(|scope| {
                if !self.nullable_roll_precedes(self.program_ref(), scope, after) {
                    return None;
                }
                let (_, _, end) = self.program_ref().source_scope_bounds(scope)?;
                Some(self.source_effect_start(end))
            })
            .max()
    }

    /// This is local absence, not proof of absence of an in-flight remote send.
    /// The kernel additionally checks pending transport and the owner chain.
    pub(crate) fn nullable_body_quiet(&self, scope: ScopeId) -> bool {
        let program = self.program_ref();
        if !self.source_roll_allows_empty(program, scope) {
            return false;
        }
        let Some((start, _, end)) = program.source_scope_bounds(scope) else {
            return false;
        };
        if self
            .machine()
            .event_program()
            .roll_scope_slot(scope)
            .is_some()
            && self.roll_has_retained_completion(scope)
        {
            return false;
        }
        (self.source_effect_start(start)..self.source_effect_start(end))
            .all(|index| !self.local_event_done(index))
    }

    fn nullable_rows_complete(
        &self,
        scope: ScopeId,
        selected: &mut dyn FnMut(ScopeId) -> Option<u8>,
        mut required: impl FnMut(usize) -> bool,
    ) -> bool {
        let program = self.program_ref();
        if !self.source_roll_allows_empty(program, scope) {
            return false;
        }
        let Some((start, _, end)) = program.source_scope_bounds(scope) else {
            return false;
        };
        for index in self.source_effect_start(start)..self.source_effect_start(end) {
            if !required(index) {
                continue;
            }
            match self.event_conflict_row_admission(
                self.event_conflict_for_index(index),
                ScopeId::none(),
                None,
                selected,
            ) {
                ConflictAdmission::Excluded { .. } => continue,
                ConflictAdmission::Invalid => return false,
                ConflictAdmission::Allowed => {}
            }
            // Unknown ownership remains a potential live row, not completion.
            if self.event_actor_is_local(index, selected) != Some(false)
                && !self.local_event_done(index)
            {
                return false;
            }
        }
        true
    }

    /// Strict current selected-body completion, without historical credit or
    /// passive-continuation erasure. No accepted current occurrence is hidden.
    pub(crate) fn nullable_body_complete(
        &self,
        scope: ScopeId,
        selected: &mut dyn FnMut(ScopeId) -> Option<u8>,
    ) -> bool {
        self.nullable_rows_complete(scope, selected, |_| true)
    }

    /// Ordinary inputs on the logical resource. Incoming ownership of that
    /// resource is a different boundary; the partial cut additionally requires
    /// that this body's original source never transfers the resource.
    pub(crate) fn nullable_inputs_received(
        &self,
        scope: ScopeId,
        role: u8,
        selected: &mut dyn FnMut(ScopeId) -> Option<u8>,
    ) -> bool {
        self.nullable_rows_complete(scope, selected, |index| {
            let row = crate::invariant_some(self.event_row_at(index));
            row.direction() == RoleLocalDirection::Recv && row.atom().to == role
        })
    }

    pub(crate) fn nullable_resource_uses_complete(
        &self,
        scope: ScopeId,
        role: u8,
        selected: &mut dyn FnMut(ScopeId) -> Option<u8>,
    ) -> bool {
        self.nullable_rows_complete(scope, selected, |index| {
            let row = crate::invariant_some(self.event_row_at(index));
            let atom = row.atom();
            atom.from == role || atom.to == role || atom.payload == EventPayload::Endpoint(role)
        })
    }
}
