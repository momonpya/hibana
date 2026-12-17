//! Original recursive predicate and unchanged route/order scratch controls.
use super::super::super::{ActorImage, Message, Scratch};
use super::{Checker, EndpointKey, Payload, Source};
use crate::g::source::ownership::compile_actor_image_into;

fn wire(from: u8, to: u8) -> Source<'static> {
    Source::Send(Message {
        from: EndpointKey {
            component: 0,
            role: from,
        },
        to: EndpointKey {
            component: 0,
            role: to,
        },
        label: 1,
        payload: Payload::Wire { schema: 0 },
    })
}

fn check(source: &Source<'_>, expected: &[bool]) {
    let mut facts = Scratch::<64, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    compile_actor_image_into(source, &mut facts, &mut image).unwrap();
    let checker = Checker::<32>::validated(source, &image, &facts);
    assert_eq!(&checker.nonrepeating[..source.event_count()], expected);
    for event in (0..32).chain([32, usize::MAX]) {
        assert_eq!(
            checker.controlled_event_nonrepeating(event),
            Checker::<32>::controlled_nonrepeating(source, 0, event),
            "event={event}"
        );
    }
    assert!(
        checker.nonrepeating[source.event_count()..]
            .iter()
            .all(|bit| !bit)
    );
}

#[test]
fn nonrepeating_index_keeps_all_binary_shapes_and_both_roll_minima() {
    let a = wire(1, 2);
    let b = wire(2, 3);
    let c = wire(3, 4);
    let d = wire(4, 5);
    check(&a, &[true]);
    for minimum in [0, 1] {
        let pair = Source::seq(&a, &b);
        let repeated = Source::roll_with_minimum(&pair, minimum);
        let seq = Source::seq(&c, &repeated);
        let par = Source::par(&seq, &d);
        let route = Source::route(&par, &a, None);
        check(&route, &[true, false, false, true, true]);
        let outer = Source::roll_with_minimum(&route, 1 - minimum);
        check(&outer, &[false; 5]);
    }
}

#[test]
fn nonrepeating_column_does_not_change_existing_route_or_order_indexes() {
    let a = wire(1, 2);
    let b = wire(2, 3);
    let c = wire(3, 4);
    let d = wire(4, 5);
    let pair = Source::par(&a, &b);
    let repeated = Source::roll_with_minimum(&pair, 0);
    let plain_route = Source::route(&pair, &c, None);
    let repeated_route = Source::route(&repeated, &c, None);
    let plain = Source::seq(&d, &plain_route);
    let under_roll = Source::seq(&d, &repeated_route);
    let mut plain_facts = Scratch::<64, 32>::new();
    let mut plain_image = ActorImage::<32, 16>::new();
    compile_actor_image_into(&plain, &mut plain_facts, &mut plain_image).unwrap();
    let plain_checker = Checker::<32>::validated(&plain, &plain_image, &plain_facts);
    let mut repeated_facts = Scratch::<64, 32>::new();
    let mut repeated_image = ActorImage::<32, 16>::new();
    compile_actor_image_into(&under_roll, &mut repeated_facts, &mut repeated_image).unwrap();
    let repeated_checker = Checker::<32>::validated(&under_roll, &repeated_image, &repeated_facts);
    assert_eq!(plain_checker.event_scopes, repeated_checker.event_scopes);
    assert_eq!(plain_checker.scopes, repeated_checker.scopes);
    for before in 0..plain.event_count() {
        for after in 0..plain.event_count() {
            assert_eq!(
                plain_checker.before(before, after),
                repeated_checker.before(before, after)
            );
        }
    }
    assert_eq!(&plain_checker.nonrepeating[..4], &[true; 4]);
    assert_eq!(
        &repeated_checker.nonrepeating[..4],
        &[true, false, false, true]
    );
}
