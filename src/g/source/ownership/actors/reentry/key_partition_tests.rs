use super::super::super::{Message, compile_actor_image_into};
use super::*;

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
fn key_partitions_keep_empty_bands_neutral() {
    let message = send(key(0, 1), key(0, 2), Payload::Wire { schema: 0 });
    let source = Source::roll(&message);
    let mut facts = Scratch::<8, 4>::new();
    let mut image = ActorImage::<4, 0>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checked = Checker::<4>::validated(&source, &image, &facts).compare_key_partitions();
    assert!(checked.symbols < 16);
    assert_eq!(checked.original, None);
    assert!(checked.partitions.iter().all(Option::is_none));
}

#[test]
fn key_partitions_do_not_replace_source_order_with_group_order() {
    let control = |role| key(0, role);
    let first = key(1, 10);
    let second = key(u16::MAX, 10);
    let grant_first = send(control(0), control(1), Payload::Endpoint(first));
    let grant_second = send(control(0), control(2), Payload::Endpoint(second));
    let grants = Source::seq(&grant_first, &grant_second);
    let second_work = send(control(4), second, Payload::Wire { schema: 0 });
    let first_work = send(control(3), first, Payload::Wire { schema: 0 });
    let second_roll = Source::roll(&second_work);
    let first_roll = Source::roll(&first_work);
    let work = Source::seq(&second_roll, &first_roll);
    let prefix = Source::seq(&grants, &work);
    let first_out = send(control(1), control(5), Payload::Endpoint(first));
    let second_out = send(control(2), control(6), Payload::Endpoint(second));
    let suffix = Source::seq(&first_out, &second_out);
    let source = Source::seq(&prefix, &suffix);
    let mut facts = Scratch::<16, 8>::new();
    let mut image = ActorImage::<8, 0>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checker = Checker::<8>::validated(&source, &image, &facts);
    let checked = checker.compare_key_partitions();
    assert!(checked.symbols < 16);
    assert_eq!(checked.original, Some((2, second)));
    assert_eq!(
        checked.partitions.iter().flatten().next(),
        Some(&(3, first))
    );
    assert_eq!(checker.conflict_in((0, 6)), Some((2, second)));
}

#[test]
fn key_partitions_restore_selected_ancestors_after_rejection() {
    let control = |role| key(0, role);
    let resource = key(7, 10);
    let grant = send(control(0), control(1), Payload::Endpoint(resource));
    let left_work = send(control(2), resource, Payload::Wire { schema: 0 });
    let right_work = send(control(3), resource, Payload::Wire { schema: 0 });
    let left_roll = Source::roll(&left_work);
    let right_roll = Source::roll(&right_work);
    let choice = Source::route(&left_roll, &right_roll, None);
    let prefix = Source::seq(&grant, &choice);
    let out = send(control(1), control(4), Payload::Endpoint(resource));
    let source = Source::seq(&prefix, &out);
    let mut facts = Scratch::<16, 8>::new();
    let mut image = ActorImage::<8, 8>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checker = Checker::<8>::validated(&source, &image, &facts);
    let checked = checker.compare_key_partitions();
    assert_eq!(checked.original, Some((1, resource)));
    let mut path = [None; 8];
    assert_eq!(
        checker.nested(&source, 0, &mut path, (0, 4), (0, 1)),
        checked.original
    );
    assert_eq!(path, [None; 8]);
}
