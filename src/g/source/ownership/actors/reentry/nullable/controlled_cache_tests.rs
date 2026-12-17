//! Exact-result controls for the construction-only reverse-scan cache.

use super::super::super::{ActorImage, Arm, EntryOwners, Message, wire_events};
use super::{Body, Checker, Context, EndpointKey, Payload, Scope, Source};

fn key(role: u8) -> EndpointKey {
    EndpointKey { component: 0, role }
}

fn wire(from: u8, to: u8) -> Source<'static> {
    Source::Send(Message {
        from: key(from),
        to: key(to),
        label: 1,
        payload: Payload::Wire { schema: 0 },
    })
}

impl<const E: usize> Checker<'_, E> {
    // Original implementation retained only as a regression oracle. It
    // restarts the reverse search for every queried source event.
    fn reference_sink(
        &self,
        body: &Body<'_>,
        owner: u8,
        target: usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let mut known = [usize::MAX; 256];
        let mut end = body.start + body.source.event_count();
        while target < end {
            end -= 1;
            let event = end;
            match self.present_at(event, path) {
                Ok(true) => (),
                Ok(false) => continue,
                Err(scope) => return Err(scope),
            }
            if self.message_at(event).from.same(self.message_at(event).to) {
                return Ok(false);
            }
            let Some([sender, receiver]) = self.controlled_actors(event) else {
                return Ok(false);
            };
            let next = known[receiver as usize];
            let reached =
                receiver == owner || (next != usize::MAX && self.controlled_hard_edge(event, next));
            if reached {
                known[sender as usize] = event;
            }
            if event == target {
                return Ok(reached);
            }
        }
        Ok(false)
    }

    fn reference_catalogue(
        &self,
        body: &Body<'_>,
        owner: u8,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let mut event = body.start;
        let end = body.start + body.source.event_count();
        while event < end {
            match self.present_at(event, path) {
                Ok(true) => (),
                Ok(false) => {
                    event += 1;
                    continue;
                }
                Err(scope) => return Err(scope),
            }
            if !self.controlled_origin(body, owner, event) {
                return Ok(false);
            }
            match self.reference_sink(body, owner, event, path) {
                Ok(true) => (),
                other => return other,
            }
            event += 1;
        }
        Ok(true)
    }
}

#[test]
fn cached_controlled_catalogue_keeps_selected_unresolved_and_later_first_rows() {
    let left_head = wire(10, 11);
    let left_reply = wire(11, 12);
    let right_head = wire(13, 14);
    let right_reply = wire(14, 15);
    let left = Source::seq(&left_head, &left_reply);
    let right = Source::seq(&right_head, &right_reply);
    let source = Source::route(&left, &right, None);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[0, 1], [1, 0], [0, 2], [2, 0]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        source: &source,
        start: 0,
        key: key(11),
        entry_owners: &EntryOwners::EMPTY,
    };
    let route = Scope {
        start: 0,
        split: 2,
        stop: 4,
    };
    // Right starts at2, so the lowest present row need not be body.start.
    // Returning to Left after Right also checks that cache data is not
    // retained between paths or calls.
    for selected in [None, Some(Arm::Left), Some(Arm::Right), Some(Arm::Left)] {
        let mut choices = [None; 8];
        choices[2] = selected;
        let path = Context::from_source_slots(&choices);
        let expected = if selected.is_some() {
            Ok(true)
        } else {
            Err(route)
        };
        assert_eq!(
            checker.controlled_catalogue(&body, 0, &path, &mut [None; 8]),
            expected,
        );
        for owner in [0, 1, 2, 255] {
            assert_eq!(
                checker.controlled_catalogue(&body, owner, &path, &mut [None; 8]),
                checker.reference_catalogue(&body, owner, &path),
            );
        }
    }
}

#[test]
fn cached_controlled_catalogue_keeps_origin_failure_before_later_unknown() {
    let unrooted = wire(10, 11);
    let passed = wire(11, 12);
    let failed = wire(11, 13);
    let reviews = Source::route(&passed, &failed, None);
    let source = Source::seq(&unrooted, &reviews);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[1, 2], [2, 0], [2, 0]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        source: &source,
        start: 0,
        key: key(11),
        entry_owners: &EntryOwners::EMPTY,
    };
    let path = Context::new(&[]);
    // An unconditional pre-scan would return this unresolved route. The
    // actual catalogue must preserve the original earlier false origin.
    assert_eq!(
        checker.reference_sink(&body, 0, 0, &path),
        Err(Scope {
            start: 1,
            split: 2,
            stop: 3
        }),
    );
    assert_eq!(checker.reference_catalogue(&body, 0, &path), Ok(false));
    assert_eq!(
        checker.controlled_catalogue(&body, 0, &path, &mut [None; 8]),
        Ok(false),
    );
}

#[test]
fn cached_controlled_catalogue_does_not_credit_a_parallel_missing_sink() {
    let request = wire(10, 11);
    let received = wire(11, 12);
    let unacknowledged = wire(11, 13);
    let replies = Source::par(&received, &unacknowledged);
    let source = Source::seq(&request, &replies);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[0, 1], [1, 0], [1, 2]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        source: &source,
        start: 0,
        key: key(11),
        entry_owners: &EntryOwners::EMPTY,
    };
    let path = Context::new(&[]);
    assert!(checker.controlled_origin(&body, 0, 2));
    assert_eq!(checker.reference_sink(&body, 0, 1, &path), Ok(true));
    assert_eq!(checker.reference_sink(&body, 0, 2, &path), Ok(false));
    assert_eq!(checker.reference_catalogue(&body, 0, &path), Ok(false));
    assert_eq!(
        checker.controlled_catalogue(&body, 0, &path, &mut [None; 8]),
        Ok(false),
    );
}

#[test]
fn cached_controlled_queries_keep_heads_and_origins_separate() {
    let first = wire(10, 11);
    let second = wire(12, 13);
    let source = Source::par(&first, &second);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[0, 1], [2, 3]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        source: &source,
        start: 0,
        key: key(11),
        entry_owners: &EntryOwners::EMPTY,
    };
    let mut heads = [None; 8];
    let mut origins = [None; 8];
    // Source row1 is a genuine independent head, but it is not rooted in
    // owner0. A true head must never become a true origin through cache reuse.
    assert!(checker.controlled_head(0, 1));
    assert!(!checker.controlled_origin(&body, 0, 1));
    for _ in 0..2 {
        assert!(checker.controlled_cached_head(0, 1, &mut heads));
        assert!(!checker.controlled_cached_origin(&body, 0, 1, &mut origins));
    }
    assert_eq!(heads[1], Some(true));
    assert_eq!(origins[1], Some(false));
    assert_eq!(heads[0], None);
    assert_eq!(origins[0], None);
}

#[test]
fn cached_controlled_prefix_keeps_parallel_false_and_body_boundaries() {
    let first = wire(10, 11);
    let second = wire(12, 13);
    let final_row = wire(14, 15);
    let independent = Source::par(&first, &second);
    let source = Source::seq(&independent, &final_row);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[0, 1], [2, 3], [4, 5]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        source: &independent,
        start: 0,
        key: key(11),
        entry_owners: &EntryOwners::EMPTY,
    };
    let mut prefixes = [None; 8];
    // The first two rows are parallel. Only the later real sequence row is
    // after the complete body. Repeated false answers remain known answers.
    for after in [0, 1, 2, 3, 7, 8, usize::MAX] {
        for _ in 0..2 {
            assert_eq!(
                checker.controlled_cached_prefix(&body, after, &mut prefixes),
                checker.controlled_prefix(&body, after),
            );
        }
    }
    assert_eq!(prefixes[1], Some(false));
    assert_eq!(prefixes[2], Some(true));
    assert_eq!(prefixes[4], None);

    // Equal ordinals in a different Body do not share compiler scratch.
    // Row2 belongs inside this larger body and is no longer an exterior
    // successor. This checks the reason for fresh wrapper-owned tables.
    let larger = Body {
        source: &source,
        start: 0,
        key: key(11),
        entry_owners: &EntryOwners::EMPTY,
    };
    let mut fresh_prefixes = [None; 8];
    assert!(!checker.controlled_cached_prefix(&larger, 2, &mut fresh_prefixes));
    assert_eq!(fresh_prefixes[2], Some(false));
    assert_eq!(prefixes[2], Some(true));
}

#[test]
fn cached_controlled_presence_keeps_scope_errors_uncached_and_paths_fresh() {
    let left = wire(10, 11);
    let right = wire(12, 13);
    let source = Source::route(&left, &right, None);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[0, 1], [2, 3]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let scope = Scope {
        start: 0,
        split: 1,
        stop: 2,
    };
    let mut presence = [None; 8];
    let unknown = Context::new(&[]);
    assert_eq!(
        checker.controlled_present(0, &unknown, &mut presence),
        Err(scope),
    );
    assert_eq!(presence, [None; 8]);

    let mut left_choices = [None; 8];
    left_choices[1] = Some(Arm::Left);
    let left_path = Context::from_source_slots(&left_choices);
    for event in [0, 1, 0, 1] {
        assert_eq!(
            checker.controlled_present(event, &left_path, &mut presence),
            checker.present_at(event, &left_path),
        );
    }
    assert_eq!(presence[0], Some(true));
    assert_eq!(presence[1], Some(false));
    assert_eq!(presence[2], None);

    let mut right_choices = [None; 8];
    right_choices[1] = Some(Arm::Right);
    let right_path = Context::from_source_slots(&right_choices);
    let mut fresh = [None; 8];
    assert_eq!(
        checker.controlled_present(0, &right_path, &mut fresh),
        Ok(false)
    );
    assert_eq!(
        checker.controlled_present(1, &right_path, &mut fresh),
        Ok(true)
    );
    assert_eq!(presence[0], Some(true));
    assert_eq!(presence[1], Some(false));
    assert_eq!(fresh[0], Some(false));
    assert_eq!(fresh[1], Some(true));
}
