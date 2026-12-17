//! Exact candidate-order and original dense-path controls for ReceiverIndex.

use super::super::{ActorImage, EndpointKey, EntryOwners, Message, Payload, wire_events};
use super::{Arm, Body, Checker, Context, Scope, Source};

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

#[test]
fn concrete_receiver_chains_preserve_every_original_window_and_empty_bucket() {
    let row = wire(10, 11);
    let pair = Source::seq(&row, &row);
    let four = Source::seq(&pair, &pair);
    let source = Source::seq(&four, &pair);
    let receivers = [0u16, 255, 0, 7, 255, 0];
    let bindings = receivers.map(|receiver| [2, receiver]);
    let image = ActorImage::<6, 0>::causal_fixture(&bindings, &[]);
    let messages = wire_events::<6>(&source);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    assert!(checker.constant_actor_count.is_some());
    for receiver in [0u8, 1, 7, 255] {
        for begin in 0..=6 {
            for stop in begin..=6 {
                let mut next = checker.first_receiver_candidate(receiver, begin);
                for event in begin..stop {
                    if receivers[event] == u16::from(receiver) {
                        assert_eq!(next, event);
                        next = checker.next_receiver_candidate(next);
                    }
                }
                assert!(next >= stop);
            }
        }
    }
}

#[test]
fn conditional_receiver_keeps_dense_candidates_and_original_unresolved_scope() {
    let row = wire(10, 11);
    let choice = Source::route(&row, &row, None);
    let source = Source::seq(&choice, &row);
    let scope = Scope {
        start: 0,
        split: 1,
        stop: 2,
    };
    let image =
        ActorImage::<3, 1>::causal_fixture(&[[0, 1], [0, 255], [0, 256]], &[(scope, [1, 255])]);
    let messages = wire_events::<3>(&source);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    assert!(checker.constant_actor_count.is_none());
    for receiver in [0u8, 1, 2, 255] {
        for begin in 0..=3 {
            assert_eq!(checker.first_receiver_candidate(receiver, begin), begin);
        }
        for event in 0..3 {
            assert_eq!(checker.next_receiver_candidate(event), event + 1);
        }
    }
    assert_eq!(checker.side(2, 1, &Context::new(&[])), Err(scope));
    for (arm, receiver) in [(Arm::Left, 1), (Arm::Right, 255)] {
        let mut selected = [None; 3];
        selected[1] = Some(arm);
        assert_eq!(
            checker.side(2, 1, &Context::from_source_slots(&selected)),
            Ok(receiver),
        );
    }
}

#[test]
fn indexed_nullable_origins_keep_dense_true_false_and_first_scope_results() {
    let left_head = wire(10, 11);
    let left_input = wire(11, 9);
    let right_head = wire(12, 13);
    let right_input = wire(13, 9);
    let receipt = wire(9, 10);
    let left = Source::seq(&left_head, &left_input);
    let right = Source::seq(&right_head, &right_input);
    let mut seen = [false; 3];
    for parallel in [false, true] {
        let branches = if parallel {
            Source::par(&left, &right)
        } else {
            Source::route(&left, &right, None)
        };
        let source = Source::seq(&branches, &receipt);
        let messages = wire_events::<5>(&source);
        for first_receiver in [1u16, 2] {
            let image = ActorImage::<5, 0>::causal_fixture(
                &[[0, first_receiver], [1, 3], [0, 2], [2, 3], [3, 0]],
                &[],
            );
            let checker = Checker::wire_fixture(&source, &image, &messages);
            let mut dense = Checker::wire_fixture(&source, &image, &messages);
            dense.constant_actor_count = None;
            let mut owners = EntryOwners::EMPTY;
            owners.insert(key(9), 0);
            let body = Body {
                source: &source,
                start: 0,
                key: key(9),
                entry_owners: &owners,
            };
            for selected in [None, Some(Arm::Left), Some(Arm::Right)] {
                let mut choices = [None; 5];
                choices[2] = selected;
                let path = Context::from_source_slots(&choices);
                let expected = dense.nullable_origins_on_path(&body, &path);
                assert_eq!(checker.nullable_origins_on_path(&body, &path), expected);
                seen[match expected {
                    Ok(true) => 0,
                    Ok(false) => 1,
                    Err(_) => 2,
                }] = true;
            }
        }
    }
    assert_eq!(seen, [true; 3]);
}
