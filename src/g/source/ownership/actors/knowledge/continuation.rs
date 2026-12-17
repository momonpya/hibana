//! Source-only evidence for an observer absent from a choice arm.
//! No guessed selection, endpoint state, or synthetic message is introduced.
use super::{Checker, Scope, Source};

const fn nonrepeating(source: &Source<'_>, start: usize, event: usize) -> bool {
    if event < start || event >= start + source.event_count() {
        return false;
    }
    match source {
        Source::Send(_) => true,
        Source::Roll(..) => false,
        Source::Seq(left, right, _)
        | Source::Par(left, right, _)
        | Source::Route { left, right, .. } => {
            let split = start + left.event_count();
            if event < split {
                nonrepeating(left, start, event)
            } else {
                nonrepeating(right, split, event)
            }
        }
    }
}

const fn before(source: &Source<'_>, start: usize, first: usize, last: usize) -> bool {
    if first >= last || first < start || last >= start + source.event_count() {
        return false;
    }
    match source {
        Source::Send(_) => false,
        Source::Roll(body, _) => before(body, start, first, last),
        Source::Seq(left, right, _)
        | Source::Par(left, right, _)
        | Source::Route { left, right, .. } => {
            let split = start + left.event_count();
            if last < split {
                before(left, start, first, last)
            } else if first >= split {
                before(right, split, first, last)
            } else {
                matches!(source, Source::Seq(..))
            }
        }
    }
}

// Every route containing `event` must also contain the whole queried range
// in the same arm. This is route-path inclusion, not mere compatibility.
const fn required_in(
    source: &Source<'_>,
    start: usize,
    range: (usize, usize),
    event: usize,
) -> bool {
    if event < start || event >= start + source.event_count() {
        return false;
    }
    match source {
        Source::Send(_) => true,
        Source::Roll(body, _) => required_in(body, start, range, event),
        Source::Seq(left, right, _)
        | Source::Par(left, right, _)
        | Source::Route { left, right, .. } => {
            let split = start + left.event_count();
            let stop = split + right.event_count();
            if matches!(source, Source::Route { .. })
                && !((start <= range.0 && range.1 <= split && event < split)
                    || (split <= range.0 && range.1 <= stop && event >= split))
            {
                return false;
            }
            if event < split {
                required_in(left, start, range, event)
            } else {
                required_in(right, split, range, event)
            }
        }
    }
}

impl<const E: usize, const D: usize> Checker<'_, E, D> {
    const fn fixed_actor_participates(&self, event: usize, actor: u8) -> bool {
        let pair = self.image.events[event];
        pair.sender.0 == actor as u16 || pair.receiver.0 == actor as u16
    }

    const fn continuation_covers(
        &self,
        root: &Source<'_>,
        body: (usize, usize),
        observer: u8,
        controller: u8,
        following: usize,
    ) -> bool {
        let pair = self.image.events[following];
        if !nonrepeating(root, 0, following)
            || pair.sender.0 != controller as u16
            || pair.receiver.0 != observer as u16
            || !before(root, 0, body.0, following)
            || !before(root, 0, body.1 - 1, following)
        {
            return false;
        }
        let mut action = body.0;
        while action < body.1 {
            if self.fixed_actor_participates(action, observer) {
                let mut receipt = action;
                let mut covered = false;
                while receipt < body.1 {
                    let returned = self.image.events[receipt];
                    if returned.sender.0 == observer as u16
                        && returned.receiver.0 == controller as u16
                        && (action == receipt || before(root, 0, action, receipt))
                        && required_in(root, 0, (action, action + 1), receipt)
                        && before(root, 0, receipt, following)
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

    pub(super) const fn erased_actor_continuation(
        &self,
        root: &Source<'_>,
        scope: Scope,
        observer: u8,
        controller: u8,
    ) -> bool {
        if self.image.choice_len != 0 || observer == controller {
            return false;
        }
        let mut first_left = None;
        let mut first_right = None;
        let mut event = scope.start as usize;
        while event < scope.stop as usize {
            if self.fixed_actor_participates(event, observer) {
                if event < scope.split as usize {
                    if first_left.is_none() {
                        first_left = Some(event);
                    }
                } else if first_right.is_none() {
                    first_right = Some(event);
                }
            }
            event += 1;
        }
        let body = match (first_left, first_right) {
            (Some(head), None) if self.image.events[head].sender.0 != observer as u16 => {
                (scope.start as usize, scope.split as usize)
            }
            (None, Some(head)) if self.image.events[head].sender.0 != observer as u16 => {
                (scope.split as usize, scope.stop as usize)
            }
            _ => return false,
        };
        // A real receive on every execution of this containing context must
        // eventually distinguish the suffix. Optional unrelated future arms
        // cannot supply this construction obligation.
        let mut following = scope.stop as usize;
        let mut mandatory = false;
        while following < self.image.event_len {
            if self.fixed_actor_participates(following, observer)
                && before(root, 0, scope.start as usize, following)
                && before(root, 0, scope.stop as usize - 1, following)
            {
                // The actor must not send before it has an actual incoming
                // continuation on that same source path.
                if self.image.events[following].sender.0 == observer as u16 {
                    let mut prior = scope.stop as usize;
                    let mut informed = false;
                    while prior < following {
                        if before(root, 0, prior, following)
                            && required_in(root, 0, (following, following + 1), prior)
                            && self.continuation_covers(root, body, observer, controller, prior)
                        {
                            informed = true;
                            break;
                        }
                        prior += 1;
                    }
                    if !informed {
                        return false;
                    }
                } else if required_in(
                    root,
                    0,
                    (scope.start as usize, scope.stop as usize),
                    following,
                ) && self.continuation_covers(root, body, observer, controller, following)
                {
                    mandatory = true;
                }
            }
            following += 1;
        }
        mandatory
    }
}
