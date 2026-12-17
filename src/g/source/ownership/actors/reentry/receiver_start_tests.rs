//! Read-first cannot use capacity padding or bypass a conditional actor image.
use super::{ActorImage, Checker, EndpointKey, Message, Payload, Scope, Source, wire_events};

fn wire() -> Source<'static> {
    Source::Send(Message {
        from: EndpointKey {
            component: 0,
            role: 1,
        },
        to: EndpointKey {
            component: 0,
            role: 2,
        },
        label: 1,
        payload: Payload::Wire { schema: 0 },
    })
}

#[test]
fn direct_receiver_start_keeps_real_bounds_and_conditional_dense_fallback() {
    let row = wire();
    let pair = Source::seq(&row, &row);
    let source = Source::seq(&pair, &row);
    let messages = wire_events::<8>(&source);
    let image = ActorImage::<8, 0>::causal_fixture(&[[0, 1], [0, 2], [0, 1]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    assert_eq!(checker.events.len(), 3);
    for receiver in 0..=u8::MAX {
        for begin in [0, 1, 2, 3, 4, 7, 8, u16::MAX as usize] {
            assert_eq!(
                checker.first_receiver_candidate(receiver, begin),
                checker.original_first_receiver_candidate(receiver, begin)
            );
        }
    }
    assert_eq!(checker.first_receiver_candidate(1, 2), 2);
    assert_eq!(checker.first_receiver_candidate(0, 3), u16::MAX as usize);
    let scope = Scope {
        start: 0,
        split: 1,
        stop: 2,
    };
    let choice = Source::route(&row, &row, None);
    let conditional = Source::seq(&choice, &row);
    let messages = wire_events::<8>(&conditional);
    let image = ActorImage::<8, 1>::causal_fixture(&[[0, 1], [0, 2], [0, 256]], &[(scope, [1, 2])]);
    let checker = Checker::wire_fixture(&conditional, &image, &messages);
    assert!(checker.constant_actor_count.is_none());
    for receiver in [0, 1, 2, u8::MAX] {
        for begin in [0, 1, 2, 3, 8, u16::MAX as usize, usize::MAX] {
            assert_eq!(checker.first_receiver_candidate(receiver, begin), begin);
            assert_eq!(
                checker.original_first_receiver_candidate(receiver, begin),
                begin
            );
        }
    }
}
