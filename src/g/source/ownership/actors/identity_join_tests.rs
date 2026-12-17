use super::super::{EndpointKey, compile_actor_image_into};
use super::{
    ActorImage, Arm, At, Atom, Context, Evaluation, Payload, Query, Scope, Scratch, Selection,
    Source,
};

fn control(role: u8) -> EndpointKey {
    EndpointKey { component: 0, role }
}

fn transfer(from: EndpointKey, to: EndpointKey, key: EndpointKey) -> Source<'static> {
    Source::Send(super::super::Message {
        from,
        to,
        label: 1,
        payload: Payload::Endpoint(key),
    })
}

fn idle() -> Source<'static> {
    Source::Send(super::super::Message {
        from: control(4),
        to: control(5),
        label: 2,
        payload: Payload::Wire { schema: 0 },
    })
}

fn actor(result: Evaluation) -> u8 {
    match result {
        Evaluation::Atom(Atom::Actor(actor)) => actor,
        Evaluation::Atom(_) | Evaluation::Choice(_) => {
            panic!("expected a completely determined physical owner")
        }
    }
}

#[test]
fn restoring_and_unchanged_arms_preserve_all_selected_prefix_owners() {
    let key = EndpointKey {
        component: 1,
        role: 10,
    };
    let idle = idle();
    for owner in [0, 1, 127, 255] {
        let borrower = owner ^ 1;
        let issued = transfer(control(7), control(owner), key);
        let loan = transfer(control(owner), control(borrower), key);
        let returned = transfer(control(borrower), control(owner), key);
        let restoring = Source::seq(&loan, &returned);
        for restore_right in [false, true] {
            let route = if restore_right {
                Source::route(&idle, &restoring, None)
            } else {
                Source::route(&restoring, &idle, None)
            };
            let source = Source::seq(&issued, &route);
            let split = 1 + if restore_right { 1 } else { 2 };
            let scope = Scope {
                start: 1,
                split,
                stop: 4,
            };
            let mut facts = Scratch::<16, 8>::new();
            let mut image = ActorImage::<8, 8>::new();
            compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
            for projected in [false, true] {
                let query = Query::from_facts(&source, &facts, facts.event_len + 1);
                let query = if projected {
                    query.with_projected_actors((
                        image.event_actors(),
                        &image.choices[..image.choice_len],
                    ))
                } else {
                    query
                };
                assert_eq!(
                    actor(query.owner(At { key, cut: 4 }, &Context::new(&[]))),
                    owner
                );
                for arm in [Arm::Left, Arm::Right] {
                    let selections = [Selection { scope, arm }];
                    let path = Context::new(&selections);
                    for cut in 0..=4 {
                        let mut expected = 7;
                        for event in 0..cut {
                            let present = event == 0
                                || match arm {
                                    Arm::Left => event < split as usize,
                                    Arm::Right => event >= split as usize,
                                };
                            let message = source.message_at(event);
                            if present
                                && matches!(message.payload, Payload::Endpoint(payload) if payload.same(key))
                            {
                                expected = message.to.role;
                            }
                        }
                        assert_eq!(actor(query.owner(At { key, cut }, &path)), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn an_unchanged_arm_does_not_merge_a_different_owner() {
    let key = EndpointKey {
        component: 1,
        role: 10,
    };
    let idle = idle();
    for owner in [0, 1, 127, 255] {
        let changed = owner ^ 1;
        let issued = transfer(control(7), control(owner), key);
        let moved = transfer(control(owner), control(changed), key);
        let route = Source::route(&idle, &moved, None);
        let source = Source::seq(&issued, &route);
        let scope = Scope {
            start: 1,
            split: 2,
            stop: 3,
        };
        let mut facts = Scratch::<16, 8>::new();
        let mut image = ActorImage::<8, 8>::new();
        compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
        let query = Query::from_facts(&source, &facts, facts.event_len + 1)
            .with_projected_actors((image.event_actors(), &image.choices[..image.choice_len]));
        assert!(
            matches!(query.owner(At { key, cut: 3 }, &Context::new(&[])), Evaluation::Choice(found) if found == scope)
        );
        for (arm, expected) in [(Arm::Left, owner), (Arm::Right, changed)] {
            let selections = [Selection { scope, arm }];
            assert_eq!(
                actor(query.owner(At { key, cut: 3 }, &Context::new(&selections))),
                expected
            );
        }
    }
}

#[test]
fn an_unresolved_prefix_keeps_the_original_route_choice() {
    let key = EndpointKey {
        component: 1,
        role: 10,
    };
    let carrier = EndpointKey {
        component: 2,
        role: 11,
    };
    let left_carrier = transfer(control(7), control(1), carrier);
    let left_resource = transfer(control(7), control(1), key);
    let right_carrier = transfer(control(7), control(2), carrier);
    let right_resource = transfer(control(7), control(2), key);
    let left = Source::seq(&left_carrier, &left_resource);
    let right = Source::seq(&right_carrier, &right_resource);
    let entry_choice = Source::route(&left, &right, None);
    let loan = transfer(carrier, control(3), key);
    let returned = transfer(control(3), control(1), key);
    let restoring = Source::seq(&loan, &returned);
    let idle = idle();
    let route = Source::route(&idle, &restoring, None);
    let source = Source::seq(&entry_choice, &route);
    let entry_scope = Scope {
        start: 0,
        split: 2,
        stop: 4,
    };
    let scope = Scope {
        start: 4,
        split: 5,
        stop: 7,
    };
    let mut facts = Scratch::<16, 8>::new();
    let mut image = ActorImage::<8, 8>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let query = Query::from_facts(&source, &facts, facts.event_len + 1)
        .with_projected_actors((image.event_actors(), &image.choices[..image.choice_len]));
    let initial = Context::new(&[]);
    assert!(
        matches!(query.owner(At { key, cut: 7 }, &initial), Evaluation::Choice(found) if found == scope)
    );
    let same = initial.select(Selection {
        scope: entry_scope,
        arm: Arm::Left,
    });
    assert_eq!(actor(query.owner(At { key, cut: 7 }, &same)), 1);
    let different = initial.select(Selection {
        scope: entry_scope,
        arm: Arm::Right,
    });
    assert!(
        matches!(query.owner(At { key, cut: 7 }, &different), Evaluation::Choice(found) if found == scope)
    );
}

#[test]
fn repeated_identity_routes_keep_component_keys_and_need_no_choice_product() {
    let key = EndpointKey {
        component: 1,
        role: 10,
    };
    let other = EndpointKey {
        component: 2,
        role: 10,
    };
    let issued = transfer(control(7), control(1), key);
    let other_issued = transfer(control(8), control(2), other);
    let prefix = Source::seq(&issued, &other_issued);
    let loan = transfer(control(1), control(3), key);
    let returned = transfer(control(3), control(1), key);
    let restoring = Source::seq(&loan, &returned);
    let idle = idle();
    let one = Source::route(&idle, &restoring, None);
    let two = Source::seq(&one, &one);
    let four = Source::seq(&two, &two);
    let eight = Source::seq(&four, &four);
    let source = Source::seq(&prefix, &eight);
    let mut facts = Scratch::<16, 32>::new();
    let mut image = ActorImage::<32, 32>::new();
    compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let query = Query::from_facts(&source, &facts, facts.event_len + 1)
        .with_projected_actors((image.event_actors(), &image.choices[..image.choice_len]));
    let path = Context::new(&[]);
    assert_eq!(
        actor(query.owner(
            At {
                key,
                cut: source.event_count()
            },
            &path
        )),
        1
    );
    assert_eq!(
        actor(query.owner(
            At {
                key: other,
                cut: source.event_count()
            },
            &path
        )),
        2
    );
}
