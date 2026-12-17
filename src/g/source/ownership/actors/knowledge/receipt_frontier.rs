//! A finite original-source certificate for an observer absent from one arm.
//! This is a construction fact. Runtime admission retains its separate checks.
use super::{Checker, Scope, Source};

type Bits = [u64; 4];

const fn has(known: &Bits, actor: u16) -> bool {
    actor < 256 && known[actor as usize / 64] & (1u64 << (actor % 64)) != 0
}

const fn insert(known: &mut Bits, actor: u16) {
    known[actor as usize / 64] |= 1u64 << (actor % 64);
}

#[derive(Clone, Copy)]
struct Flow {
    known: Bits,
    valid: bool,
}

#[derive(Clone, Copy)]
struct Query {
    route: Scope,
    observer: u8,
    backward: bool,
    suffix: bool,
    overlap_end: usize,
}

/// Borrowed construction scratch, never a descriptor or progress column.
pub(super) struct Certificate {
    pub(super) nullable_free: bool,
    pub(super) protected_inputs: bool,
    pub(super) active_forward: bool,
    pub(super) backward: bool,
    pub(super) suffix_forward: bool,
    pub(super) mandatory: bool,
    #[cfg(hibana_profile)]
    #[allow(dead_code)]
    pub(super) active_marks: Bits,
    #[cfg(hibana_profile)]
    #[allow(dead_code)]
    pub(super) backward_marks: Bits,
    #[cfg(hibana_profile)]
    #[allow(dead_code)]
    pub(super) suffix_marks: Bits,
}

impl Certificate {
    pub(super) const fn accepts(&self) -> bool {
        self.nullable_free
            && self.protected_inputs
            && self.active_forward
            && self.backward
            && self.suffix_forward
            && self.mandatory
    }
}

const fn nullable_free(source: &Source<'_>) -> bool {
    match source {
        Source::Send(_) => true,
        Source::Seq(left, right, _)
        | Source::Par(left, right, _)
        | Source::Route { left, right, .. } => nullable_free(left) && nullable_free(right),
        Source::Roll(body, _) => !source.roll_allows_empty() && nullable_free(body),
    }
}

/// For an after-query row, exclusion from every overlapping Roll is exactly
/// comparison with this maximum. An empty catalogue contributes zero.
const fn maximum_overlap_end(source: &Source<'_>, start: usize, active: (usize, usize)) -> usize {
    let stop = start + source.event_count();
    if start >= active.1 || active.0 >= stop {
        return 0;
    }
    match source {
        Source::Send(_) => 0,
        Source::Seq(left, right, _)
        | Source::Par(left, right, _)
        | Source::Route { left, right, .. } => {
            let first = maximum_overlap_end(left, start, active);
            let last = maximum_overlap_end(right, start + left.event_count(), active);
            if first > last { first } else { last }
        }
        Source::Roll(body, _) => {
            let inner = maximum_overlap_end(body, start, active);
            if stop > inner { stop } else { inner }
        }
    }
}

/// Each containing original Route or Roll must also contain the output.
/// The caller separately requires strict source order, hence the same Route arm.
const fn protects(source: &Source<'_>, start: usize, receipt: usize, output: usize) -> bool {
    let stop = start + source.event_count();
    if receipt < start || stop <= receipt {
        return true;
    }
    match source {
        Source::Send(_) => true,
        Source::Seq(left, right, _) | Source::Par(left, right, _) => {
            protects(left, start, receipt, output)
                && protects(right, start + left.event_count(), receipt, output)
        }
        Source::Route { left, right, .. } => {
            start <= output
                && output < stop
                && protects(left, start, receipt, output)
                && protects(right, start + left.event_count(), receipt, output)
        }
        Source::Roll(body, _) => {
            start <= output && output < stop && protects(body, start, receipt, output)
        }
    }
}

impl<const E: usize, const D: usize> Checker<'_, E, D> {
    const fn frontier_flow(
        &self,
        root: &Source<'_>,
        source: &Source<'_>,
        start: usize,
        input: Bits,
        query: Query,
    ) -> Flow {
        match source {
            Source::Send(_) => {
                let pair = self.image.events[start];
                let (sender, receiver) = (pair.sender.0, pair.receiver.0);
                if sender >= 256 || receiver >= 256 {
                    return Flow {
                        known: input,
                        valid: false,
                    };
                }
                let required = !query.suffix
                    || (root.before(query.route.start as usize, start)
                        && root.before(query.route.stop as usize - 1, start));
                let propagates = required && (!query.suffix || query.overlap_end <= start);
                let mut known = input;
                let valid;
                if query.backward {
                    if propagates && has(&known, receiver) {
                        insert(&mut known, sender);
                    }
                    valid = !required
                        || (sender != query.observer as u16 && receiver != query.observer as u16)
                        || has(&known, query.observer as u16);
                } else {
                    // The output obligation remains even when propagation is excluded.
                    valid = !required
                        || sender != query.observer as u16
                        || has(&input, query.observer as u16);
                    if propagates && has(&input, sender) {
                        insert(&mut known, receiver);
                    }
                }
                Flow { known, valid }
            }
            Source::Seq(left, right, _) => {
                let split = start + left.event_count();
                let (first, last) = if query.backward {
                    let first = self.frontier_flow(root, right, split, input, query);
                    let last = self.frontier_flow(root, left, start, first.known, query);
                    (first, last)
                } else {
                    let first = self.frontier_flow(root, left, start, input, query);
                    let last = self.frontier_flow(root, right, split, first.known, query);
                    (first, last)
                };
                Flow {
                    known: last.known,
                    valid: first.valid && last.valid,
                }
            }
            Source::Par(left, right, _) | Source::Route { left, right, .. } => {
                let first = self.frontier_flow(root, left, start, input, query);
                let last =
                    self.frontier_flow(root, right, start + left.event_count(), input, query);
                let mut known = [0; 4];
                let mut word = 0;
                while word < known.len() {
                    known[word] = if matches!(source, Source::Par(..)) {
                        first.known[word] | last.known[word]
                    } else {
                        first.known[word] & last.known[word]
                    };
                    word += 1;
                }
                Flow {
                    known,
                    valid: first.valid && last.valid,
                }
            }
            Source::Roll(body, _) => {
                let result = self.frontier_flow(root, body, start, input, query);
                Flow {
                    known: if source.roll_allows_empty() {
                        input
                    } else {
                        result.known
                    },
                    valid: result.valid,
                }
            }
        }
    }

    const fn frontier_protected_inputs(
        &self,
        root: &Source<'_>,
        active: (usize, usize),
        observer: u8,
    ) -> bool {
        let mut output = active.0;
        while output < active.1 {
            if self.image.events[output].sender.0 == observer as u16 {
                let mut receipt = active.0;
                let mut found = false;
                while receipt < output {
                    let pair = self.image.events[receipt];
                    if pair.receiver.0 == observer as u16
                        && pair.sender.0 != pair.receiver.0
                        && root.before(receipt, output)
                        && protects(root, 0, receipt, output)
                    {
                        found = true;
                        break;
                    }
                    receipt += 1;
                }
                if !found {
                    return false;
                }
            }
            output += 1;
        }
        true
    }

    pub(super) const fn receipt_frontier_certificate(
        &self,
        root: &Source<'_>,
        active: &Source<'_>,
        active_start: usize,
        scope: Scope,
        observer: u8,
        controller: u8,
    ) -> Option<Certificate> {
        if self.image.choice_len != 0
            || observer == controller
            || self.image.events[scope.start as usize].sender.0 != controller as u16
        {
            return None;
        }
        let mut first_left = None;
        let mut first_right = None;
        let mut event = scope.start as usize;
        while event < scope.stop as usize {
            let pair = self.image.events[event];
            if pair.sender.0 >= 256 || pair.receiver.0 >= 256 {
                return None;
            }
            if pair.sender.0 == observer as u16 || pair.receiver.0 == observer as u16 {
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
        let bounds = match (first_left, first_right) {
            (Some(head), None) if self.image.events[head].sender.0 != observer as u16 => {
                (scope.start as usize, scope.split as usize)
            }
            (None, Some(head)) if self.image.events[head].sender.0 != observer as u16 => {
                (scope.split as usize, scope.stop as usize)
            }
            _ => return None,
        };
        if active_start != bounds.0 || active.event_count() != bounds.1 - bounds.0 {
            return None;
        }
        let mut seed = [0; 4];
        insert(&mut seed, controller as u16);
        let query = Query {
            route: scope,
            observer,
            backward: false,
            suffix: false,
            overlap_end: maximum_overlap_end(root, 0, bounds),
        };
        let forward = self.frontier_flow(root, active, active_start, seed, query);
        let backward = self.frontier_flow(
            root,
            active,
            active_start,
            seed,
            Query {
                backward: true,
                ..query
            },
        );
        let suffix = self.frontier_flow(
            root,
            root,
            0,
            seed,
            Query {
                suffix: true,
                ..query
            },
        );
        Some(Certificate {
            nullable_free: nullable_free(active),
            protected_inputs: self.frontier_protected_inputs(root, bounds, observer),
            active_forward: forward.valid,
            backward: backward.valid,
            suffix_forward: suffix.valid,
            mandatory: has(&suffix.known, observer as u16),
            #[cfg(hibana_profile)]
            active_marks: forward.known,
            #[cfg(hibana_profile)]
            backward_marks: backward.known,
            #[cfg(hibana_profile)]
            suffix_marks: suffix.known,
        })
    }

    pub(super) const fn receipt_frontier_allows(
        &self,
        root: &Source<'_>,
        active: &Source<'_>,
        active_start: usize,
        scope: Scope,
        observer: u8,
        controller: u8,
    ) -> bool {
        match self.receipt_frontier_certificate(
            root,
            active,
            active_start,
            scope,
            observer,
            controller,
        ) {
            Some(certificate) => certificate.accepts(),
            None => false,
        }
    }
}
