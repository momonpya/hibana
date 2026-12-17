use super::super::super::{Message, Scratch};
use super::{ActorImage, Checker, EndpointKey, Payload, Source};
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

fn compare(source: &Source<'_>, expected: &[(usize, usize, bool)]) {
    let mut facts = Scratch::<64, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    compile_actor_image_into(source, &mut facts, &mut image).unwrap();
    let checker = Checker::<32>::validated(source, &image, &facts);
    for first in 0..32 {
        for second in (0..32).chain([32, usize::MAX]) {
            assert_eq!(
                checker.before(first, second),
                checker.original_before(first, second)
            );
        }
    }
    for (first, second) in [(32, 32), (usize::MAX, usize::MAX), (usize::MAX, 0)] {
        assert_eq!(
            checker.before(first, second),
            checker.original_before(first, second)
        );
        assert!(!checker.before(first, second));
    }
    for &(first, second, value) in expected {
        assert_eq!(checker.before(first, second), value, "({first},{second})");
    }
    for split in 1..32 {
        let parent = checker.scopes[split].2 as usize;
        assert!(parent == 0 || split < parent);
    }
}

#[test]
fn before_ancestor_early_exit_keeps_nested_split_and_stop_boundaries() {
    let a = wire(1, 2);
    let b = wire(2, 3);
    let c = wire(3, 4);
    let d = wire(4, 5);
    let e = wire(5, 6);
    let first = Source::seq(&a, &b);
    let parallel = Source::par(&first, &c);
    let later = Source::seq(&parallel, &d);
    let route = Source::route(&later, &e, None);
    compare(
        &route,
        &[
            (0, 1, true),
            (0, 2, false),
            (0, 3, true),
            (0, 4, false),
            (0, 5, true),
            (2, 3, true),
            (3, 4, false),
            (1, 1, false),
            (4, 0, false),
        ],
    );
}

#[test]
fn before_ancestor_early_exit_keeps_rolls_and_disjoint_sequential_regions() {
    let a = wire(1, 2);
    let b = wire(2, 3);
    let c = wire(3, 4);
    let d = wire(4, 5);
    for minimum in [0, 1] {
        let first = Source::par(&a, &b);
        let rolled = Source::roll_with_minimum(&first, minimum);
        let later = Source::par(&c, &d);
        let source = Source::seq(&rolled, &later);
        compare(
            &source,
            &[
                (0, 1, false),
                (0, 2, true),
                (1, 2, true),
                (1, 3, true),
                (2, 3, false),
                (0, 4, true),
            ],
        );
    }
}
