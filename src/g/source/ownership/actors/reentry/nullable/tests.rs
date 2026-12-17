use super::super::super::super::{Message, compile_actor_image_into};
use super::super::{ActorImage, Checker, EndpointKey, Payload, Scratch, Source};

#[path = "controlled_tests.rs"]
mod controlled;

fn key(role: u8) -> EndpointKey {
    EndpointKey { component: 0, role }
}

fn wire(from: u8, to: u8, label: u8) -> Source<'static> {
    Source::Send(Message {
        from: key(from),
        to: key(to),
        label,
        payload: Payload::Wire { schema: 0 },
    })
}

fn loan(from: u8, to: u8, resource: u8, label: u8) -> Source<'static> {
    Source::Send(Message {
        from: key(from),
        to: key(to),
        label,
        payload: Payload::Endpoint(key(resource)),
    })
}

fn conflict(source: &Source<'_>) -> Option<(usize, EndpointKey)> {
    let mut facts = Scratch::<32, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    compile_actor_image_into(source, &mut facts, &mut image).unwrap();
    Checker::<32>::validated(source, &image, &facts).conflict_in((0, source.event_count()))
}

#[test]
fn nullable_distinct_logical_views_use_the_actual_shared_owner() {
    let grant70 = loan(11, 67, 70, 1);
    let grant45 = loan(33, 67, 45, 2);
    let boot = Source::seq(&grant70, &grant45);
    let profile = wire(70, 45, 3);
    let body = Source::roll_with_minimum(&profile, 0);
    let departed = loan(67, 21, 45, 4);
    let returned = loan(21, 67, 45, 5);
    let suffix = Source::seq(&departed, &returned);
    let work = Source::seq(&body, &suffix);
    let source = Source::seq(&boot, &work);
    assert_eq!(conflict(&source), None);
}

#[test]
fn nullable_hidden_foreign_first_send_is_rejected_without_changing_positive_roll() {
    let grant = loan(0, 2, 1, 1);
    let request = wire(0, 1, 2);
    let reply = wire(1, 0, 3);
    let exchange = Source::seq(&request, &reply);
    let departure = loan(2, 3, 1, 4);
    let returned = loan(3, 2, 1, 5);
    let suffix = Source::seq(&departure, &returned);
    let positive = Source::roll(&exchange);
    let positive_work = Source::seq(&positive, &suffix);
    let positive_source = Source::seq(&grant, &positive_work);
    assert_eq!(conflict(&positive_source), None);
    let nullable = Source::roll_with_minimum(&exchange, 0);
    let nullable_work = Source::seq(&nullable, &suffix);
    let nullable_source = Source::seq(&grant, &nullable_work);
    assert_eq!(conflict(&nullable_source), Some((1, key(1))));
}

#[test]
fn nullable_owner_receipt_path_cannot_borrow_a_parallel_siblings_knowledge() {
    let grant = loan(0, 1, 9, 1);
    let head = wire(1, 2, 2);
    let input = wire(2, 9, 3);
    let departure = loan(1, 3, 9, 4);
    let returned = loan(3, 1, 9, 5);
    let suffix = Source::seq(&departure, &returned);
    let ordered = Source::seq(&head, &input);
    let ordered_roll = Source::roll_with_minimum(&ordered, 0);
    let ordered_work = Source::seq(&ordered_roll, &suffix);
    let ordered_source = Source::seq(&grant, &ordered_work);
    assert_eq!(conflict(&ordered_source), None);
    let independent = Source::par(&head, &input);
    let independent_roll = Source::roll_with_minimum(&independent, 0);
    let independent_work = Source::seq(&independent_roll, &suffix);
    let independent_source = Source::seq(&grant, &independent_work);
    assert_eq!(conflict(&independent_source), Some((1, key(9))));
}

#[test]
fn nullable_catalogue_checks_the_other_original_route_arm() {
    let grant = loan(0, 1, 9, 1);
    let head = wire(1, 2, 2);
    let input = wire(2, 9, 3);
    let acknowledged = Source::seq(&head, &input);
    let hidden = wire(3, 9, 4);
    let alternatives = Source::route(&acknowledged, &hidden, None);
    let body = Source::roll_with_minimum(&alternatives, 0);
    let departure = loan(1, 4, 9, 5);
    let returned = loan(4, 1, 9, 6);
    let suffix = Source::seq(&departure, &returned);
    let work = Source::seq(&body, &suffix);
    let source = Source::seq(&grant, &work);
    assert_eq!(conflict(&source), Some((1, key(9))));
}

#[test]
fn nullable_reactive_incoming_loads_have_the_real_guest_owner_path() {
    let grant18 = loan(11, 67, 18, 1);
    let grant45 = loan(33, 67, 45, 2);
    let boot = Source::seq(&grant18, &grant45);
    let head = wire(18, 44, 3);
    let request = wire(44, 45, 4);
    let permit = wire(45, 44, 5);
    let loaded = wire(44, 45, 6);
    let transfer50 = loan(44, 45, 50, 7);
    let return50 = loan(45, 44, 50, 8);
    let complete50 = Source::seq(&transfer50, &return50);
    let after_load = Source::seq(&loaded, &complete50);
    let after_permit = Source::seq(&permit, &after_load);
    let after_request = Source::seq(&request, &after_permit);
    let visit = Source::seq(&head, &after_request);
    let body = Source::roll_with_minimum(&visit, 0);
    let departure = loan(67, 21, 45, 9);
    let returned = loan(21, 67, 45, 10);
    let suffix = Source::seq(&departure, &returned);
    let work = Source::seq(&body, &suffix);
    let source = Source::seq(&boot, &work);
    assert_eq!(conflict(&source), None);
}

#[test]
fn nullable_owner_seed_cannot_disappear_in_a_distinct_inner_optional_visit() {
    let grant = loan(0, 1, 9, 1);
    let head = wire(1, 2, 2);
    let input = wire(2, 9, 3);
    let departure = loan(1, 3, 9, 4);
    let returned = loan(3, 1, 9, 5);
    let suffix = Source::seq(&departure, &returned);
    let required_seed = Source::roll(&head);
    let required_body = Source::seq(&required_seed, &input);
    let required_outer = Source::roll_with_minimum(&required_body, 0);
    let required_work = Source::seq(&required_outer, &suffix);
    let required_source = Source::seq(&grant, &required_work);
    assert_eq!(conflict(&required_source), None);

    let optional_seed = Source::roll_with_minimum(&head, 0);
    let hidden_body = Source::seq(&optional_seed, &input);
    let hidden_outer = Source::roll_with_minimum(&hidden_body, 0);
    let hidden_work = Source::seq(&hidden_outer, &suffix);
    let hidden_source = Source::seq(&grant, &hidden_work);
    assert_eq!(conflict(&hidden_source), Some((1, key(9))));

    // Both points in the same actual inner invocation retain their edge.
    let exchange = Source::seq(&head, &input);
    let paired_inner = Source::roll_with_minimum(&exchange, 0);
    let paired_outer = Source::roll_with_minimum(&paired_inner, 0);
    let paired_work = Source::seq(&paired_outer, &suffix);
    let paired_source = Source::seq(&grant, &paired_work);
    assert_eq!(conflict(&paired_source), None);
}
