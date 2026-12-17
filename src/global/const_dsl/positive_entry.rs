//! One immutable witness shared by construction and public candidate search.
//! Only a linear, unnested roll's first source head is covered. The actual
//! positive entry view must leave this same fixed actor permanently before
//! the later nonrepeating contract. No resident state or image column is added.
use super::{EffList, ScopeId, ScopeKind, scope_ranges};
use crate::{
    eff::{EffAtom, EventPayload},
    global::compiled::images::CompiledProgramRef,
};

#[cfg(all(test, hibana_repo_tests))]
#[path = "positive_entry_tests.rs"]
mod tests;

pub(crate) enum PositiveEntrySource<'a, const E: usize> {
    Lowered(&'a EffList<E>, &'a [crate::g::ActorPair]),
    Compiled(&'a CompiledProgramRef),
}

#[derive(Clone, Copy)]
struct SourceScope {
    id: ScopeId,
    kind: ScopeKind,
    start: usize,
    split: usize,
    end: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct PositiveEntryGuard {
    pub(crate) role: u8,
    pub(crate) actor: u8,
    pub(crate) departure: usize,
}

impl<const E: usize> PositiveEntrySource<'_, E> {
    const fn len(&self) -> usize {
        match self {
            Self::Lowered(source, _) => source.len(),
            Self::Compiled(source) => source.columns.atom_count(),
        }
    }

    const fn atom(&self, event: usize) -> EffAtom {
        match self {
            Self::Lowered(source, _) => source.atom_at(event),
            Self::Compiled(source) => source.event_atom_at(event),
        }
    }

    const fn actors(&self, event: usize) -> Option<[u16; 2]> {
        match self {
            Self::Lowered(_, actors) => {
                if event >= actors.len() {
                    None
                } else {
                    Some([actors[event].sender.0, actors[event].receiver.0])
                }
            }
            Self::Compiled(source) => source.actor_binding_at(event),
        }
    }

    const fn markers(&self) -> usize {
        match self {
            Self::Lowered(source, _) => source.scope_markers().len(),
            Self::Compiled(source) => source.source_scope_marker_count(),
        }
    }

    const fn scope(&self, marker: usize) -> Option<SourceScope> {
        match self {
            Self::Lowered(source, _) => {
                let markers = source.scope_markers();
                let at = markers.at(marker);
                if !at.event.is_primary_enter() {
                    return None;
                }
                let Some(kind) = at.scope_id.kind() else {
                    return None;
                };
                let (start, split, end) = match kind {
                    ScopeKind::Roll => {
                        let Some((start, end)) =
                            scope_ranges::roll_body_range_from_enter(markers, marker)
                        else {
                            return None;
                        };
                        (start, end, end)
                    }
                    ScopeKind::Parallel => {
                        let Some((start, split, _, end)) =
                            scope_ranges::parallel_arm_ranges_from_enter(markers, marker)
                        else {
                            return None;
                        };
                        (start, split, end)
                    }
                    ScopeKind::Route => {
                        let [(start, split), (_, end)] =
                            scope_ranges::route_arm_ranges_from_first_enter(markers, marker);
                        (start, split, end)
                    }
                };
                Some(SourceScope {
                    id: at.scope_id,
                    kind,
                    start,
                    split,
                    end,
                })
            }
            Self::Compiled(source) => {
                let Some((id, at, tag)) = source.source_marker_at(marker) else {
                    return None;
                };
                if tag & 3 != 0 {
                    return None;
                }
                let Some(kind) = id.kind() else {
                    return None;
                };
                let Some((start, split, end)) = source.source_scope_bounds(id) else {
                    return None;
                };
                // A route's second-arm enter is not another enclosing scope.
                if at as usize != start {
                    return None;
                }
                Some(SourceScope {
                    id,
                    kind,
                    start,
                    split,
                    end,
                })
            }
        }
    }

    const fn nonrepeating(&self, event: usize) -> bool {
        if let Self::Compiled(source) = self {
            // The compact descriptor validates this complete index against
            // the same source markers. PositiveEntryRollIndex proves the
            // mixed-stack sweep and full interval scan give the same query.
            // Keep the legacy true result for an out-of-range event too.
            return event >= source.columns.atom_count() || source.source_nonrepeating(event);
        }
        let mut marker = 0;
        while marker < self.markers() {
            if let Some(scope) = self.scope(marker)
                && matches!(scope.kind, ScopeKind::Roll)
                && scope.start <= event
                && event < scope.end
            {
                return false;
            }
            marker += 1;
        }
        true
    }

    const fn opposite(scope: SourceScope, first: usize, second: usize) -> bool {
        (scope.start <= first && first < scope.split && scope.split <= second && second < scope.end)
            || (scope.start <= second
                && second < scope.split
                && scope.split <= first
                && first < scope.end)
    }

    const fn compatible(&self, first: usize, second: usize) -> bool {
        if let Self::Compiled(source) = self {
            // PositiveEntryBinaryIndex proves the complete scan returns the
            // same separating row as this checked binary-ancestor index.
            let (before, after) = if first < second {
                (first, second)
            } else {
                (second, first)
            };
            return source.source_separating_route(before, after).is_none();
        }
        let mut marker = 0;
        while marker < self.markers() {
            if let Some(scope) = self.scope(marker)
                && matches!(scope.kind, ScopeKind::Route)
                && Self::opposite(scope, first, second)
            {
                return false;
            }
            marker += 1;
        }
        true
    }

    /// The same exact source conflict is used by construction and by the
    /// complete local receipt check. Runtime exclusion additionally requires
    /// this choice's immutable reset certificate and its committed guard arm.
    pub(crate) const fn incompatible_guard_choice(
        &self,
        guard: usize,
        receipt: usize,
    ) -> Option<(ScopeId, u8)> {
        if guard >= self.len() || receipt >= self.len() || !self.nonrepeating(guard) {
            return None;
        }
        if let Self::Compiled(source) = self {
            let (before, after) = if guard < receipt {
                (guard, receipt)
            } else {
                (receipt, guard)
            };
            let Some((scope, left)) = source.source_separating_route(before, after) else {
                return None;
            };
            return Some((scope, if guard < left.end as usize { 0 } else { 1 }));
        }
        let mut marker = 0;
        while marker < self.markers() {
            if let Some(scope) = self.scope(marker)
                && matches!(scope.kind, ScopeKind::Route)
                && Self::opposite(scope, guard, receipt)
            {
                return Some((scope.id, if guard < scope.split { 0 } else { 1 }));
            }
            marker += 1;
        }
        None
    }

    const fn precedes(&self, first: usize, second: usize, mandatory: bool) -> bool {
        if first >= second {
            return false;
        }
        if let Self::Compiled(source) = self
            && second < source.columns.atom_count()
        {
            // Keep the original scan for out-of-range second events: its
            // answer is not the indexed helper's blanket false. For a valid
            // pair, the singleton context preserves every containing route.
            return source.source_precedes(first, second)
                && (!mandatory
                    || source.source_scope_count() == 0
                    || source.source_routes_required_in_context((second, second + 1), first));
        }
        let mut marker = 0;
        while marker < self.markers() {
            if let Some(scope) = self.scope(marker) {
                if !matches!(scope.kind, ScopeKind::Roll) && Self::opposite(scope, first, second) {
                    return false;
                }
                if mandatory
                    && matches!(scope.kind, ScopeKind::Route)
                    && scope.start <= first
                    && first < scope.end
                    && !(scope.start <= second
                        && second < scope.end
                        && (first < scope.split) == (second < scope.split))
                {
                    return false;
                }
            }
            marker += 1;
        }
        true
    }

    const fn linear_roll_at(&self, head: usize) -> Option<SourceScope> {
        if let Self::Compiled(source) = self {
            // PositiveEntryScopeIteration proves the checked Roll head/parent
            // query and primary-marker window preserve the complete result of
            // both scans below. Keep the stored split, including its sentinel.
            let Some(id) = source.source_single_roll_at(head) else {
                return None;
            };
            let Some((start, split, end)) = source.source_scope_bounds(id) else {
                return None;
            };
            if start != head || start >= end {
                return None;
            }
            let roll = SourceScope {
                id,
                kind: ScopeKind::Roll,
                start,
                split,
                end,
            };
            let mut marker = source.source_markers_at(start).start;
            let finish = source.source_markers_at(end - 1).end;
            while marker < finish {
                if let Some(scope) = self.scope(marker)
                    && !scope.id.same(roll.id)
                    && roll.start <= scope.start
                    && scope.end <= roll.end
                {
                    return None;
                }
                marker += 1;
            }
            return Some(roll);
        }
        let mut selected = None;
        let mut marker = 0;
        while marker < self.markers() {
            if let Some(scope) = self.scope(marker)
                && matches!(scope.kind, ScopeKind::Roll)
                && scope.start <= head
                && head < scope.end
            {
                if selected.is_some() || scope.start != head {
                    return None;
                }
                selected = Some(scope);
            }
            marker += 1;
        }
        let Some(roll) = selected else {
            return None;
        };
        marker = 0;
        while marker < self.markers() {
            if let Some(scope) = self.scope(marker)
                && !scope.id.same(roll.id)
                && roll.start <= scope.start
                && scope.end <= roll.end
            {
                // No chosen branch, independently retained child, or inner
                // roll can remove this positive entry obligation.
                return None;
            }
            marker += 1;
        }
        Some(roll)
    }

    /// A successful witness always contains this exact head-only result.
    /// Hoisting this rejection over the complete candidate scan is proved by
    /// PositiveEntryHeadFilter; no later row is assumed to have a witness.
    pub(crate) const fn has_linear_entry_head(&self, head: usize) -> bool {
        self.linear_roll_at(head).is_some()
    }

    const fn entry_owner(&self, roll: SourceScope, role: u8) -> Option<u16> {
        let mut event = roll.start;
        while event < roll.end {
            let atom = self.atom(event);
            let side = if atom.from == role
                || matches!(atom.payload, EventPayload::Endpoint(key) if key == role)
            {
                0
            } else if atom.to == role {
                1
            } else {
                event += 1;
                continue;
            };
            let Some(actors) = self.actors(event) else {
                return None;
            };
            return Some(actors[side]);
        }
        None
    }

    /// The old body either keeps this resource local without any transfer,
    /// or carries it out and back exactly once. In the latter case, both
    /// directions and the later guard use the same logical carrier Endpoints
    /// at two distinct physical actors. Its last incoming row is then the
    /// body's only receipt of this resource at `home`.
    /// Its mandatory source order is checked explicitly, not inferred from
    /// event ordinals or from the fact that the guard is after this roll.
    const fn linear_guard_path(
        &self,
        roll: SourceScope,
        guard: usize,
        role: u8,
        home: u16,
        away: u16,
    ) -> bool {
        let boundary = self.atom(guard);
        if boundary.from == boundary.to
            || boundary.from == role
            || boundary.to == role
            || !self.precedes(roll.start, guard, true)
        {
            return false;
        }
        let mut transfers = 0;
        let mut event = roll.start;
        while event < roll.end {
            let atom = self.atom(event);
            if matches!(atom.payload, EventPayload::Endpoint(key) if key == role) {
                let Some([sender, receiver]) = self.actors(event) else {
                    return false;
                };
                if !self.precedes(event, guard, true) {
                    return false;
                }
                if transfers == 0 {
                    if sender != home
                        || receiver != away
                        || atom.from != boundary.from
                        || atom.to != boundary.to
                    {
                        return false;
                    }
                } else if transfers == 1 {
                    if sender != away
                        || receiver != home
                        || atom.from != boundary.to
                        || atom.to != boundary.from
                    {
                        return false;
                    }
                } else {
                    return false;
                }
                transfers += 1;
            }
            event += 1;
        }
        transfers == 0 || transfers == 2
    }

    /// A witness is queried for every conflicting pair, not for the source
    /// as a whole. All incoming transfers of G at this actor, including every
    /// source arm, must be the old body's checked final return, a nonrepeating
    /// mandatory predecessor, or in the guard's exact incompatible source arm.
    /// The latter case still needs the complete image and live choice checks.
    /// No body receipt is skipped without the linear round-trip certificate.
    pub(crate) const fn witness(&self, head: usize, later: usize) -> Option<PositiveEntryGuard> {
        if head >= later || later >= self.len() {
            return None;
        }
        let old = self.atom(head);
        let next = self.atom(later);
        if !matches!(old.payload, EventPayload::Wire(_))
            || old.from != next.from
            || old.label != next.label
            || old.payload.selector_bits() != next.payload.selector_bits()
            || !self.compatible(head, later)
            || !self.nonrepeating(later)
        {
            return None;
        }
        let Some(roll) = self.linear_roll_at(head) else {
            return None;
        };
        if later < roll.end {
            return None;
        }
        let Some([actor, _]) = self.actors(head) else {
            return None;
        };
        let Some([next_actor, _]) = self.actors(later) else {
            return None;
        };
        if actor >= 256 || next_actor != actor {
            return None;
        }
        let mut guard = roll.end;
        while guard < later {
            if let EventPayload::Endpoint(role) = self.atom(guard).payload
                && let Some([from, to]) = self.actors(guard)
                && from == actor
                && to < 256
                && to != actor
                && self.nonrepeating(guard)
                && self.precedes(guard, later, true)
                && matches!(self.entry_owner(roll, role), Some(owner) if owner == actor)
                && self.linear_guard_path(roll, guard, role, actor, to)
            {
                let mut permanent = true;
                let mut event = 0;
                while permanent && event < self.len() {
                    if !(roll.start <= event && event < roll.end)
                        && matches!(self.atom(event).payload, EventPayload::Endpoint(key) if key == role)
                    {
                        let Some([_, receiver]) = self.actors(event) else {
                            return None;
                        };
                        if (receiver == actor || receiver >= 256)
                            && self.incompatible_guard_choice(guard, event).is_none()
                            && !(self.nonrepeating(event) && self.precedes(event, guard, true))
                        {
                            permanent = false;
                        }
                    }
                    event += 1;
                }
                if permanent {
                    return Some(PositiveEntryGuard {
                        role,
                        actor: actor as u8,
                        departure: guard,
                    });
                }
            }
            guard += 1;
        }
        None
    }
}
