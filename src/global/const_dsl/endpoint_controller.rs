use super::{
    EffList,
    scope_ranges::{
        parallel_arm_ranges_from_enter, parallel_enter_at, route_arm_ranges_from_first_enter,
        route_enter_at,
    },
};

#[cfg(kani)]
mod kani;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FirstVisibleController {
    Absent,
    Unique(u16),
    Ambiguous,
}

impl FirstVisibleController {
    pub(crate) const fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Absent, candidate) | (candidate, Self::Absent) => candidate,
            (Self::Unique(left), Self::Unique(right)) if left == right => Self::Unique(left),
            (Self::Unique(_), Self::Unique(_)) | (Self::Ambiguous, _) | (_, Self::Ambiguous) => {
                Self::Ambiguous
            }
        }
    }

    pub(crate) const fn unique(self) -> Option<u16> {
        match self {
            Self::Unique(role) => Some(role),
            Self::Absent | Self::Ambiguous => None,
        }
    }
}

pub(crate) const fn first_visible_controller<const E: usize>(
    eff_list: &EffList<E>,
    (start, end): (usize, usize),
    actors: Option<&[crate::g::ActorPair]>,
) -> FirstVisibleController {
    let markers = eff_list.scope_markers();
    if start >= end || start >= eff_list.len() {
        return FirstVisibleController::Absent;
    }
    let route = route_enter_at(markers, start, end, 0);
    let parallel = parallel_enter_at(markers, start, end, 0);
    // Both kinds may start at this offset. Source preorder chooses the
    // outer prefix: a route nested in the left side of a parallel prefix
    // must not hide that parallel prefix's other first sender.
    let route_first = match (route, parallel) {
        (Some(route), Some(parallel)) => {
            markers.at(route).scope_id.local_ordinal()
                < markers.at(parallel).scope_id.local_ordinal()
        }
        (Some(_), None) => true,
        _ => false,
    };
    if route_first && let Some(route_enter) = route {
        let [(arm0_start, arm0_end), (arm1_start, arm1_end)] =
            route_arm_ranges_from_first_enter(markers, route_enter);
        return first_visible_controller(eff_list, (arm0_start, arm0_end), actors).merge(
            first_visible_controller(eff_list, (arm1_start, arm1_end), actors),
        );
    }
    if let Some(par_enter) = parallel {
        let Some((arm0_start, arm0_end, arm1_start, arm1_end)) =
            parallel_arm_ranges_from_enter(markers, par_enter)
        else {
            crate::invariant();
        };
        return first_visible_controller(eff_list, (arm0_start, arm0_end), actors).merge(
            first_visible_controller(eff_list, (arm1_start, arm1_end), actors),
        );
    }

    // Equal actor references retain the same conditional ownership function;
    // an equal set of possible owners would not establish one authority.
    FirstVisibleController::Unique(match actors {
        Some(actors) => actors[start].sender.0,
        None => eff_list.atom_at(start).from as u16,
    })
}
