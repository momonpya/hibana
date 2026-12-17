//! Independent raw-source bucket and exact original-callback controls.
use super::super::super::{ActorImage, Arm, EntryOwners, Message, Scratch, Selection};
use super::{Body, Checker, Context, ControlledReuse, EndpointKey, Payload, Scope, Source};
use crate::g::source::ownership::compile_actor_image_into;
use std::vec::Vec;

fn key(component: u16, role: u8) -> EndpointKey {
    EndpointKey { component, role }
}

fn send(from: EndpointKey, to: EndpointKey, payload: Payload) -> Source<'static> {
    Source::Send(Message {
        from,
        to,
        label: 1,
        payload,
    })
}

#[test]
fn controlled_transfer_buckets_keep_components_windows_and_actual_restoration() {
    for restores_actual_key in [false, true] {
        let control = |role| key(0, role);
        let actual = key(7, 10);
        let collision = key(u16::MAX, 10);
        let unrelated = key(7, 255);
        let grant_actual = send(control(0), control(1), Payload::Endpoint(actual));
        let grant_collision = send(control(0), control(2), Payload::Endpoint(collision));
        let grant_unrelated = send(control(0), control(3), Payload::Endpoint(unrelated));
        let grants_pair = Source::seq(&grant_actual, &grant_collision);
        let grants = Source::seq(&grants_pair, &grant_unrelated);
        let work = send(actual, control(7), Payload::Wire { schema: 0 });
        let rolled = Source::roll_with_minimum(&work, 0);
        let returned_actual = send(control(1), control(0), Payload::Endpoint(actual));
        let returned_collision = send(control(2), control(0), Payload::Endpoint(collision));
        let returned_unrelated = send(control(3), control(0), Payload::Endpoint(unrelated));
        let returned_pair = Source::seq(&returned_actual, &returned_collision);
        let returned = Source::seq(&returned_pair, &returned_unrelated);
        let restored = send(
            control(0),
            control(if restores_actual_key { 1 } else { 2 }),
            Payload::Endpoint(if restores_actual_key {
                actual
            } else {
                collision
            }),
        );
        let seal = send(control(1), control(8), Payload::Wire { schema: 0 });
        let close = Source::seq(&restored, &seal);
        let suffix = Source::seq(&returned, &close);
        let body_suffix = Source::seq(&rolled, &suffix);
        let source = Source::seq(&grants, &body_suffix);
        let mut facts = Scratch::<32, 16>::new();
        let mut image = ActorImage::<16, 8>::new();
        compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
        let checker = Checker::<16>::validated(&source, &image, &facts);
        let body = Body {
            source: &work,
            start: 3,
            key: actual,
            entry_owners: &EntryOwners::EMPTY,
        };
        for role in 0..256usize {
            for begin in 0..=source.event_count() {
                let expected: Vec<_> = (begin..source.event_count())
                    .filter(|event| {
                        matches!(source.message_at(*event).payload,
                        Payload::Endpoint(value) if value.role as usize == role)
                    })
                    .collect();
                let first = checker.first_role_transfer(role, begin);
                let stop = checker.transfer_offsets[role + 1];
                let indexed: Vec<_> = checker.transfer_events[first..stop]
                    .iter()
                    .map(|event| *event as usize)
                    .collect();
                assert_eq!(indexed, expected, "role={role}, begin={begin}");
            }
        }
        let expected = !restores_actual_key;
        assert_eq!(checker.controlled_no_restore(&body, actual, 1, 4), expected);
        assert_eq!(
            checker.profile_full_transfer_no_restore(&body, actual, 1, 4),
            expected
        );
        let mut heads = [None; 16];
        let mut prefixes = [None; 16];
        let mut old_heads = heads;
        let mut old_prefixes = prefixes;
        let path = Context::new(&[]);
        let result = checker.controlled_heads_before(
            &body,
            1,
            8,
            &path,
            (&mut heads, &mut prefixes, &mut ControlledReuse::new()),
        );
        let original = checker.profile_full_transfer_heads_before(
            &body,
            1,
            8,
            &path,
            &mut old_heads,
            &mut old_prefixes,
        );
        assert_eq!(result, Ok(expected));
        assert_eq!(result, original);
        assert_eq!(heads, old_heads);
        assert_eq!(prefixes, old_prefixes);
    }
}

#[test]
fn controlled_transfer_buckets_keep_the_first_unresolved_closing_scope() {
    let control = |role| key(0, role);
    let actual = key(9, 10);
    let grant = send(control(0), control(1), Payload::Endpoint(actual));
    let work = send(actual, control(7), Payload::Wire { schema: 0 });
    let rolled = Source::roll_with_minimum(&work, 0);
    let left_close = send(actual, control(1), Payload::Wire { schema: 0 });
    let right_close = send(actual, control(1), Payload::Wire { schema: 0 });
    let actual_return = send(control(1), control(0), Payload::Endpoint(actual));
    let left = Source::seq(&left_close, &actual_return);
    let right = Source::seq(&right_close, &actual_return);
    let choice = Source::route(&left, &right, None);
    let seal = send(control(1), control(8), Payload::Wire { schema: 0 });
    let suffix = Source::seq(&choice, &seal);
    let body_suffix = Source::seq(&rolled, &suffix);
    let source = Source::seq(&grant, &body_suffix);
    let mut facts = Scratch::<32, 16>::new();
    let mut image = ActorImage::<16, 8>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checker = Checker::<16>::validated(&source, &image, &facts);
    let body = Body {
        source: &work,
        start: 1,
        key: actual,
        entry_owners: &EntryOwners::EMPTY,
    };
    let scope = Scope {
        start: 2,
        split: 4,
        stop: 6,
    };
    for arm in [None, Some(Arm::Left), Some(Arm::Right)] {
        let selected = arm.map(|arm| Selection { scope, arm });
        let path = Context::new(selected.as_slice());
        let mut heads = [None; 16];
        let mut prefixes = [None; 16];
        let mut old_heads = heads;
        let mut old_prefixes = prefixes;
        let result = checker.controlled_heads_before(
            &body,
            1,
            6,
            &path,
            (&mut heads, &mut prefixes, &mut ControlledReuse::new()),
        );
        let original = checker.profile_full_transfer_heads_before(
            &body,
            1,
            6,
            &path,
            &mut old_heads,
            &mut old_prefixes,
        );
        assert_eq!(result, arm.map_or(Err(scope), |_| Ok(true)));
        assert_eq!(result, original);
        assert_eq!(heads, old_heads);
        assert_eq!(prefixes, old_prefixes);
    }
}
