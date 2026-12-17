use super::super::super::{Message, compile_actor_image_into};
use super::*;

fn key(component: u16, role: u8) -> EndpointKey {
    EndpointKey { component, role }
}

fn control(role: u8) -> EndpointKey {
    key(0, role)
}

fn send(from: EndpointKey, to: EndpointKey, payload: Payload) -> Source<'static> {
    Source::Send(Message {
        from,
        to,
        label: 1,
        payload,
    })
}

fn inspect<'a>(
    source: &'a Source<'a>,
    repeated: &'a Source<'a>,
    start: usize,
    resource: EndpointKey,
    actor: u8,
    expected_certificate: bool,
    expected_acceptance: bool,
) {
    let mut facts = Scratch::<16, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    compile_actor_image_into(source, &mut facts, &mut image).unwrap();
    let checker = Checker::<32>::validated(source, &image, &facts);
    assert!(checker.constant_actor_count.is_some());
    let mut exact = Checker::<32>::validated(source, &image, &facts);
    exact.constant_actor_count = None;
    let body = Body {
        source: repeated,
        start,
        key: resource,
        entry_owners: &EntryOwners::EMPTY,
    };
    let path = Context::new(&[]);
    assert_eq!(
        checker.structural_guarded_departures(&body, 1, actor, &path),
        expected_certificate,
    );
    assert!(!exact.structural_guarded_departures(&body, 1, actor, &path));
    if expected_certificate {
        assert_eq!(checker.origins(&body, 1, &path), Ok(true));
    }
    for current in [&checker, &exact] {
        assert_eq!(
            current.selected_body(
                &body,
                &mut [None; 32],
                (None, None),
                (start, current.departure_limit(&body)),
            ),
            expected_acceptance,
        );
    }
    assert_eq!(
        checker.conflict_in((0, source.event_count())),
        exact.conflict_in((0, source.event_count())),
    );
}

#[test]
fn fixed_permanent_guards_cover_each_complete_route_and_all_actor_words() {
    for actor in [2, 127, 255] {
        let resource = key(1, 10);
        let guard = key(2, 11);
        let wire = Payload::Wire { schema: 0 };
        let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
        let guard_in = send(control(0), control(actor), Payload::Endpoint(guard));
        let grants = Source::seq(&resource_in, &guard_in);
        let left = send(guard, resource, wire);
        let right_head = send(guard, control(5), wire);
        let right_tail = send(control(5), resource, wire);
        let right = Source::seq(&right_head, &right_tail);
        let work = Source::route(&left, &right, None);
        let roll = Source::roll(&work);
        let guard_out = send(control(actor), control(1), Payload::Endpoint(guard));
        let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
        let suffix = Source::seq(&guard_out, &resource_out);
        let later = Source::seq(&roll, &suffix);
        let source = Source::seq(&grants, &later);
        inspect(&source, &work, 2, resource, actor, true, true);

        let mut facts = Scratch::<16, 32>::new();
        let mut image = ActorImage::<32, 16>::new();
        compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
        let checker = Checker::<32>::validated(&source, &image, &facts);
        let body = Body {
            source: &work,
            start: 2,
            key: resource,
            entry_owners: &EntryOwners::EMPTY,
        };
        let empty = Context::new(&[]);
        assert!(checker.known_prefix_owner(guard, 2, actor, &empty));
        assert!(!checker.known_prefix_owner(guard, 2, 1, &empty));
        let scope = Scope {
            start: 2,
            split: 3,
            stop: 5,
        };
        for arm in [Arm::Left, Arm::Right] {
            let choices = [Selection { scope, arm }];
            let path = Context::new(&choices);
            assert_eq!(checker.guarded_departures(&body, 1, actor, &path), Ok(true));
            assert_eq!(
                checker.guard_covers_departure(
                    (&body, guard),
                    (actor, 1),
                    (5, 6),
                    &mut None,
                    &path
                ),
                Ok(true)
            );
        }
    }
}

#[test]
fn independent_parallel_retirement_does_not_supply_a_guard_edge() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let grants = Source::seq(&resource_in, &guard_in);
    let work = send(guard, resource, Payload::Wire { schema: 0 });
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(1), Payload::Endpoint(guard));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    for parallel in [false, true] {
        let suffix = if parallel {
            Source::par(&guard_out, &resource_out)
        } else {
            Source::seq(&guard_out, &resource_out)
        };
        let later = Source::seq(&roll, &suffix);
        let source = Source::seq(&grants, &later);
        inspect(&source, &work, 2, resource, 2, !parallel, !parallel);
    }
}

#[test]
fn indirect_causal_guards_keep_the_original_exact_fallback() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let wire = Payload::Wire { schema: 0 };
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let grants = Source::seq(&resource_in, &guard_in);
    let work = send(guard, resource, wire);
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(3), Payload::Endpoint(guard));
    let actual_notice = send(control(3), control(1), wire);
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let notice_and_out = Source::seq(&actual_notice, &resource_out);
    let suffix = Source::seq(&guard_out, &notice_and_out);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 2, resource, 2, false, true);
}

#[test]
fn a_possible_real_guard_return_keeps_the_temporary_guard_fallback() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let grants = Source::seq(&resource_in, &guard_in);
    let work = send(guard, resource, Payload::Wire { schema: 0 });
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(1), Payload::Endpoint(guard));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let resource_back = send(control(4), control(1), Payload::Endpoint(resource));
    let guard_back = send(control(1), control(2), Payload::Endpoint(guard));
    let returns = Source::seq(&resource_back, &guard_back);
    let excursion = Source::seq(&resource_out, &returns);
    let suffix = Source::seq(&guard_out, &excursion);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 2, resource, 2, false, true);
}

#[test]
fn raw_prefix_and_possible_return_checks_distinguish_full_component_keys() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let other = key(u16::MAX, 11);
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let other_in = send(control(0), control(3), Payload::Endpoint(other));
    let guard_grants = Source::seq(&guard_in, &other_in);
    let grants = Source::seq(&resource_in, &guard_grants);
    let work = send(guard, resource, Payload::Wire { schema: 0 });
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(1), Payload::Endpoint(guard));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let alias_return = send(control(3), control(2), Payload::Endpoint(other));
    let after = Source::seq(&resource_out, &alias_return);
    let suffix = Source::seq(&guard_out, &after);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 3, resource, 2, true, true);
}

#[test]
fn an_unselected_guard_is_not_promoted_to_known_presence() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let grants = Source::seq(&resource_in, &guard_in);
    let work = send(guard, resource, Payload::Wire { schema: 0 });
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(1), Payload::Endpoint(guard));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let departure = Source::seq(&guard_out, &resource_out);
    let suffix = Source::route(&departure, &departure, None);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 2, resource, 2, false, true);
}

#[test]
fn one_present_transfer_relay_preserves_exact_authority_for_both_initial_actors() {
    for actor in [2, 127, 255] {
        for from_origin in [false, true] {
            let resource = key(1, 10);
            let guard = key(2, 11);
            let relay = key(3, 12);
            let relay_sender = if from_origin { actor } else { 3 };
            let wire = Payload::Wire { schema: 0 };
            let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
            let guard_in = send(control(0), control(actor), Payload::Endpoint(guard));
            let relay_in = send(control(0), control(relay_sender), Payload::Endpoint(relay));
            let other_grants = Source::seq(&guard_in, &relay_in);
            let grants = Source::seq(&resource_in, &other_grants);
            let left = send(guard, resource, wire);
            let right_head = send(guard, control(5), wire);
            let right_tail = send(control(5), resource, wire);
            let right = Source::seq(&right_head, &right_tail);
            let work = Source::route(&left, &right, None);
            let roll = Source::roll(&work);
            let guard_out = send(control(actor), control(3), Payload::Endpoint(guard));
            let relay_out = send(control(relay_sender), control(1), Payload::Endpoint(relay));
            let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
            let relay_and_departure = Source::seq(&relay_out, &resource_out);
            let suffix = Source::seq(&guard_out, &relay_and_departure);
            let later = Source::seq(&roll, &suffix);
            let source = Source::seq(&grants, &later);
            inspect(&source, &work, 3, resource, actor, true, true);
        }
    }
}

#[test]
fn an_unselected_relay_keeps_the_exact_route_fallback() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let relay = key(3, 12);
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let relay_in = send(control(0), control(3), Payload::Endpoint(relay));
    let other_grants = Source::seq(&guard_in, &relay_in);
    let grants = Source::seq(&resource_in, &other_grants);
    let work = send(guard, resource, Payload::Wire { schema: 0 });
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(3), Payload::Endpoint(guard));
    let relay_out = send(control(3), control(1), Payload::Endpoint(relay));
    let chosen_relay = Source::route(&relay_out, &relay_out, None);
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let relay_and_departure = Source::seq(&chosen_relay, &resource_out);
    let suffix = Source::seq(&guard_out, &relay_and_departure);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 3, resource, 2, false, true);

    let mut facts = Scratch::<16, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checker = Checker::<32>::validated(&source, &image, &facts);
    let body = Body {
        source: &work,
        start: 3,
        key: resource,
        entry_owners: &EntryOwners::EMPTY,
    };
    let scope = Scope {
        start: 5,
        split: 6,
        stop: 7,
    };
    for arm in [Arm::Left, Arm::Right] {
        let choices = [Selection { scope, arm }];
        let path = Context::new(&choices);
        assert!(checker.structural_guarded_departures(&body, 1, 2, &path));
        assert_eq!(checker.guarded_departures(&body, 1, 2, &path), Ok(true));
    }
}

#[test]
fn each_relay_edge_requires_real_source_order() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let relay = key(3, 12);
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let relay_in = send(control(0), control(3), Payload::Endpoint(relay));
    let other_grants = Source::seq(&guard_in, &relay_in);
    let grants = Source::seq(&resource_in, &other_grants);
    let work = send(guard, resource, Payload::Wire { schema: 0 });
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(3), Payload::Endpoint(guard));
    let relay_out = send(control(3), control(1), Payload::Endpoint(relay));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    for unordered_edge in 0..3 {
        let relay_and_departure = if unordered_edge == 2 {
            Source::par(&relay_out, &resource_out)
        } else {
            Source::seq(&relay_out, &resource_out)
        };
        let suffix = if unordered_edge == 1 {
            Source::par(&guard_out, &relay_and_departure)
        } else {
            Source::seq(&guard_out, &relay_and_departure)
        };
        let later = Source::seq(&roll, &suffix);
        let source = Source::seq(&grants, &later);
        inspect(
            &source,
            &work,
            3,
            resource,
            2,
            unordered_edge == 0,
            unordered_edge == 0,
        );
    }
}

#[test]
fn longer_causal_paths_keep_the_original_exact_fallback() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let relay = key(3, 12);
    let wire = Payload::Wire { schema: 0 };
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let relay_in = send(control(0), control(5), Payload::Endpoint(relay));
    let other_grants = Source::seq(&guard_in, &relay_in);
    let grants = Source::seq(&resource_in, &other_grants);
    let work = send(guard, resource, wire);
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(3), Payload::Endpoint(guard));
    let actual_notice = send(control(3), control(5), wire);
    let relay_out = send(control(5), control(1), Payload::Endpoint(relay));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let relay_and_departure = Source::seq(&relay_out, &resource_out);
    let notice_and_departure = Source::seq(&actual_notice, &relay_and_departure);
    let suffix = Source::seq(&guard_out, &notice_and_departure);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 3, resource, 2, false, true);
}

#[test]
fn a_relay_does_not_promote_a_temporary_guard_to_permanent() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let relay = key(3, 12);
    let wire = Payload::Wire { schema: 0 };
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let relay_in = send(control(0), control(3), Payload::Endpoint(relay));
    let other_grants = Source::seq(&guard_in, &relay_in);
    let grants = Source::seq(&resource_in, &other_grants);
    let work = send(guard, resource, wire);
    let roll = Source::roll(&work);
    let guard_out = send(control(2), control(3), Payload::Endpoint(guard));
    let relay_out = send(control(3), control(1), Payload::Endpoint(relay));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let resource_back = send(control(4), control(1), Payload::Endpoint(resource));
    let restore_notice = send(control(1), control(3), wire);
    let guard_back = send(control(3), control(2), Payload::Endpoint(guard));
    let restore_guard = Source::seq(&restore_notice, &guard_back);
    let restore_resource = Source::seq(&resource_back, &restore_guard);
    let excursion = Source::seq(&resource_out, &restore_resource);
    let relay_and_departure = Source::seq(&relay_out, &excursion);
    let suffix = Source::seq(&guard_out, &relay_and_departure);
    let later = Source::seq(&roll, &suffix);
    let source = Source::seq(&grants, &later);
    inspect(&source, &work, 3, resource, 2, false, true);
}

#[test]
fn a_conditional_guard_receiver_cannot_turn_a_self_handoff_into_absence() {
    let resource = key(1, 10);
    let guard = key(2, 11);
    let relay = key(3, 12);
    let carrier = key(4, 13);
    let wire = Payload::Wire { schema: 0 };
    let resource_in = send(control(0), control(1), Payload::Endpoint(resource));
    let guard_in = send(control(0), control(2), Payload::Endpoint(guard));
    let carrier_in = send(control(0), control(2), Payload::Endpoint(carrier));
    let relay_in = send(control(0), control(2), Payload::Endpoint(relay));
    let first_grants = Source::seq(&resource_in, &guard_in);
    let other_grants = Source::seq(&carrier_in, &relay_in);
    let grants = Source::seq(&first_grants, &other_grants);
    let unchanged_carrier = send(carrier, control(5), wire);
    let unchanged_relay = send(control(2), control(5), wire);
    let unchanged = Source::seq(&unchanged_carrier, &unchanged_relay);
    let carrier_out = send(control(2), control(3), Payload::Endpoint(carrier));
    let relay_out = send(control(2), control(3), Payload::Endpoint(relay));
    let moved = Source::seq(&carrier_out, &relay_out);
    let choice = Source::route(&unchanged, &moved, None);
    let work = send(guard, resource, wire);
    let roll = Source::roll(&work);
    let guard_out = send(control(2), carrier, Payload::Endpoint(guard));
    let notice = send(carrier, control(1), Payload::Endpoint(relay));
    let resource_out = send(control(1), control(4), Payload::Endpoint(resource));
    let notice_and_departure = Source::seq(&notice, &resource_out);
    let suffix = Source::seq(&guard_out, &notice_and_departure);
    let repeated_and_suffix = Source::seq(&roll, &suffix);
    let chosen_and_repeated = Source::seq(&choice, &repeated_and_suffix);
    let source = Source::seq(&grants, &chosen_and_repeated);

    let mut facts = Scratch::<16, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checker = Checker::<32>::validated(&source, &image, &facts);
    assert_eq!(checker.constant_actor_count, None);
    assert!(checker.events[9].receiver.0 >= ACTOR_COUNT as u16);
    assert_eq!(checker.events[9].receiver.0, checker.events[10].sender.0);
    assert!(!checker.possible_guard_return(guard, 9, 2));
    let body = Body {
        source: &work,
        start: 8,
        key: resource,
        entry_owners: &EntryOwners::EMPTY,
    };
    let scope = Scope {
        start: 4,
        split: 6,
        stop: 8,
    };
    let empty = Context::new(&[]);
    assert!(!checker.permanent_causal_guard(&body, 1, 2, 11, &empty));
    assert!(!checker.structural_guarded_departures(&body, 1, 2, &empty));
    for (arm, accepted, receiver) in [(Arm::Left, false, 2), (Arm::Right, true, 3)] {
        let choices = [Selection { scope, arm }];
        let path = Context::new(&choices);
        assert_eq!(checker.side(9, 1, &path), Ok(receiver));
        assert!(!checker.permanent_causal_guard(&body, 1, 2, 11, &path));
        assert!(!checker.structural_guarded_departures(&body, 1, 2, &path));
        assert_eq!(checker.guarded_departures(&body, 1, 2, &path), Ok(accepted));
        assert_eq!(checker.origins(&body, 1, &path), Ok(accepted));
    }
}
