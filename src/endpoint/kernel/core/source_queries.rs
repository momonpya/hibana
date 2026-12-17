//! Bounded reuse of queries on this actor's immutable source program.
//!
//! Entries contain no progress, ownership or admission evidence. A collision
//! only recomputes the original query. The actor's program never changes, and
//! an answer is installed only after the original query returns normally.

use super::{ActorContext, EventCursor, ScopeId, Transport};
use core::cell::Cell;

const ROLE_ENTRIES: usize = 32;
const ROLL_ENTRIES: usize = 16;

pub(in crate::endpoint::kernel) struct SourceQueryCache {
    roles: [Cell<Option<(ScopeId, u8, bool)>>; ROLE_ENTRIES],
    rolls: [Cell<Option<(ScopeId, bool)>>; ROLL_ENTRIES],
}

impl SourceQueryCache {
    pub(in crate::endpoint::kernel) const fn new() -> Self {
        Self {
            roles: [const { Cell::new(None) }; ROLE_ENTRIES],
            rolls: [const { Cell::new(None) }; ROLL_ENTRIES],
        }
    }
}

impl<'r, T: Transport + 'r> ActorContext<'r, T> {
    pub(in crate::endpoint::kernel) fn source_scope_uses(&self, scope: ScopeId, role: u8) -> bool {
        let slot = (usize::from(scope.raw()) ^ (usize::from(role) * 17)) % ROLE_ENTRIES;
        let cached = &self.source_queries.roles[slot];
        if let Some((old_scope, old_role, answer)) = cached.get()
            && old_scope == scope
            && old_role == role
        {
            return answer;
        }
        // Keep the old missing-scope answer and short-circuit row scan. In
        // particular, do not eagerly read the rest of an accepted prefix.
        let answer = match self.program.source_scope_bounds(scope) {
            None => true,
            Some((first, _, stop)) => (first..stop).any(|event| {
                let (from, to) = self.program.event_roles(event);
                from == role || to == role || self.program.event_endpoint(event) == Some(role)
            }),
        };
        cached.set(Some((scope, role, answer)));
        answer
    }

    pub(in crate::endpoint::kernel) fn source_roll_allows_empty(
        &self,
        scope: ScopeId,
        cursor: &EventCursor,
    ) -> bool {
        let slot = usize::from(scope.raw()) % ROLL_ENTRIES;
        let cached = &self.source_queries.rolls[slot];
        if let Some((old_scope, answer)) = cached.get()
            && old_scope == scope
        {
            return answer;
        }
        // Keep cache hits ahead of every resident lookup. The complete
        // projection check binds a matching row to the first source enter;
        // absence or a different program keeps the original lazy fallback.
        let answer = match cursor.resident_roll_minimum(self.program, scope) {
            Some(answer) => answer,
            None => self.program.source_roll_allows_empty(scope),
        };
        cached.set(Some((scope, answer)));
        answer
    }
}
