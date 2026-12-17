//! Immutable counterpart of the construction-only continuation certificate.
use super::CompiledProgramRef;
use crate::global::const_dsl::ScopeId;

impl CompiledProgramRef {
    pub(crate) const fn source_erased_observer_continuation(
        &self,
        scope: ScopeId,
        observer: u8,
        following: usize,
    ) -> bool {
        if !self.has_actor_bindings() || self.actor_decision_count() != 0 {
            return false;
        }
        let Some((first, split, last)) = self.source_route_bounds(scope) else {
            return false;
        };
        if following < last
            || following >= self.columns.atom_count()
            || !self.source_nonrepeating(following)
            || !self.source_precedes(first, following)
            || !self.source_precedes(last - 1, following)
        {
            return false;
        }
        let Some(controller) = self.actor_binding_at(first) else {
            return false;
        };
        let controller = controller[0];
        let Some(incoming) = self.actor_binding_at(following) else {
            return false;
        };
        if controller >= 256
            || controller == observer as u16
            || incoming[0] != controller
            || incoming[1] != observer as u16
        {
            return false;
        }
        let mut left = false;
        let mut right = false;
        let mut event = first;
        while event < last {
            let Some(pair) = self.actor_binding_at(event) else {
                return false;
            };
            if pair[0] == observer as u16 || pair[1] == observer as u16 {
                if event < split {
                    left = true;
                } else {
                    right = true;
                }
            }
            event += 1;
        }
        let (start, end) = match (left, right) {
            (true, false) => (first, split),
            (false, true) => (split, last),
            _ => return false,
        };
        let mut action = start;
        while action < end {
            let Some(pair) = self.actor_binding_at(action) else {
                return false;
            };
            if pair[0] == observer as u16 || pair[1] == observer as u16 {
                let mut receipt = action;
                let mut covered = false;
                while receipt < end {
                    let Some(returned) = self.actor_binding_at(receipt) else {
                        return false;
                    };
                    if returned[0] == observer as u16
                        && returned[1] == controller
                        && (action == receipt || self.source_precedes(action, receipt))
                        && self.source_routes_required_in_context((action, action + 1), receipt)
                        && self.source_precedes(receipt, following)
                    {
                        covered = true;
                        break;
                    }
                    receipt += 1;
                }
                if !covered {
                    return false;
                }
            }
            action += 1;
        }
        true
    }
}
