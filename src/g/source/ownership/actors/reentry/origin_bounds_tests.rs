use super::super::super::Message;
use super::*;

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

// Independent flood-fill oracle: no union/find, branch merge or bounds code.
fn reachable_components(edges: &[(u8, u8, bool)]) -> [bool; ACTOR_COUNT] {
    let mut marked = [false; ACTOR_COUNT];
    for &(from, to, seed) in edges {
        if seed {
            marked[from as usize] = true;
            marked[to as usize] = true;
        }
    }
    loop {
        let mut changed = false;
        for &(from, to, _) in edges {
            let from = from as usize;
            let to = to as usize;
            if marked[from] || marked[to] {
                changed |= !marked[from] || !marked[to];
                marked[from] = true;
                marked[to] = true;
            }
        }
        if !changed {
            return marked;
        }
    }
}

#[test]
fn all_row_credit_keeps_seq_and_par_permission_distinct() {
    let first = wire(4, 5);
    let last = wire(6, 7);
    for parallel in [false, true] {
        let source = if parallel {
            Source::par(&first, &last)
        } else {
            Source::seq(&first, &last)
        };
        let image = ActorImage::<2, 0>::causal_fixture(&[[0, 127], [127, 255]], &[]);
        let messages = wire_events::<2>(&source);
        let checker = Checker::wire_fixture(&source, &image, &messages);
        let mut exact = Checker::wire_fixture(&source, &image, &messages);
        exact.constant_actor_count = None;
        let body = Body {
            entry_owners: &EntryOwners::EMPTY,
            source: &source,
            start: 0,
            key: key(4),
        };
        let path = Context::new(&[]);
        assert_eq!(checker.origins(&body, 0, &path), Ok(!parallel));
        assert_eq!(
            checker.origins(&body, 0, &path),
            exact.origins(&body, 0, &path)
        );
    }
}

#[test]
fn extra_unneeded_obligations_keep_both_exact_fallback_outcomes() {
    let left = wire(4, 5);
    let right = wire(6, 7);
    let tail = wire(8, 9);
    let choice = Source::route(&left, &right, None);
    let source = Source::seq(&choice, &tail);
    let messages = wire_events::<3>(&source);
    let image = ActorImage::<3, 0>::causal_fixture(&[[0, 1], [1, 2], [2, 3]], &[]);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        entry_owners: &EntryOwners::EMPTY,
        source: &source,
        start: 0,
        key: key(4),
    };
    let path = Context::new(&[]);
    let needed = [3; 3];
    assert!(!matches!(
        checker.permission_prefix(
            (&source, 0),
            &needed,
            (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
            (&body, 0),
            &path,
        ),
        Ok(true)
    ));
    for (owner, expected) in [(0, true), (127, false)] {
        assert_eq!(
            checker.selected_body(
                &body,
                &mut [None; 3],
                (Some(owner), Some(254)),
                (0, checker.departure_limit(&body)),
            ),
            expected,
            "the shortcut cannot turn an inconclusive result into rejection"
        );
    }
    let left = reachable_components(&[(0, 1, true), (2, 3, false)]);
    let right = reachable_components(&[(1, 2, false), (2, 3, false)]);
    assert_ne!(left, right);
    assert!(!left[3] && !right[3]);
}

#[test]
fn all_rows_preserve_every_exact_result_across_65536_finite_cases() {
    let left = wire(4, 5);
    let right = wire(6, 7);
    let tail = wire(8, 9);
    let choice = Source::route(&left, &right, None);
    let scope = Scope {
        start: 0,
        split: 1,
        stop: 2,
    };
    let physical = [0u16, 7, 127, 255];
    let keys = [
        key(4),
        key(6),
        key(8),
        EndpointKey {
            component: 1,
            role: 4,
        },
    ];
    let mut compared = 0;
    let mut settled = 0;
    let mut fallback = 0;
    let mut accepted = 0;
    let mut rejected = 0;
    for parallel in [false, true] {
        let source = if parallel {
            Source::par(&choice, &tail)
        } else {
            Source::seq(&choice, &tail)
        };
        let messages = wire_events::<3>(&source);
        for encoded in 0..4096usize {
            let pairs = core::array::from_fn::<_, 3, _>(|event| {
                [
                    physical[(encoded >> (event * 4)) & 3],
                    physical[(encoded >> (event * 4 + 2)) & 3],
                ]
            });
            let image = ActorImage::<3, 0>::causal_fixture(&pairs, &[]);
            let checker = Checker::wire_fixture(&source, &image, &messages);
            let mut exact = Checker::wire_fixture(&source, &image, &messages);
            exact.constant_actor_count = None;
            for key in keys {
                let body = Body {
                    entry_owners: &EntryOwners::EMPTY,
                    source: &source,
                    start: 0,
                    key,
                };
                let path = Context::new(&[]);
                let mask = [3; 3];
                for (arm, active) in [(Arm::Left, 0), (Arm::Right, 1)] {
                    let edges = [active, 2].map(|event| {
                        (
                            pairs[event][0] as u8,
                            pairs[event][1] as u8,
                            source.message_at(event).uses(key),
                        )
                    });
                    let oracle = reachable_components(&edges);
                    let selected = [Selection { scope, arm }];
                    let selected_path = Context::new(&selected);
                    let mut roots = ACTOR_ROOTS;
                    let mut seeds = [false; ACTOR_COUNT];
                    let mut actual_mask = [0; 3];
                    checker
                        .origins_graph(
                            (&source, 0),
                            key,
                            (&mut roots, &mut seeds),
                            (&mut actual_mask, &mut [0; 3]),
                            &selected_path,
                        )
                        .unwrap();
                    for event in [active, 2] {
                        let sender = pairs[event][0] as u8;
                        let receiver = pairs[event][1] as u8;
                        let root = Checker::<3>::component_root(&mut roots, sender);
                        assert_eq!(seeds[root as usize], oracle[sender as usize]);
                        assert_eq!(oracle[sender as usize], oracle[receiver as usize]);
                        actual_mask[event] = if oracle[sender as usize] { 3 } else { 0 };
                    }
                    for owner in [0, 127] {
                        let all = checker.permission_prefix(
                            (&source, 0),
                            &mask,
                            (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
                            (&body, owner),
                            &selected_path,
                        );
                        if all == Ok(true) {
                            assert_eq!(
                                checker.permission_prefix(
                                    (&source, 0),
                                    &actual_mask,
                                    (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
                                    (&body, owner),
                                    &selected_path,
                                ),
                                Ok(true),
                                "all-row success must survive exact projection"
                            );
                        }
                    }
                }
                for owner in [0, 127] {
                    if matches!(
                        checker.permission_prefix(
                            (&source, 0),
                            &mask,
                            (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
                            (&body, owner),
                            &path,
                        ),
                        Ok(true)
                    ) {
                        settled += 1;
                    } else {
                        fallback += 1;
                    }
                    let current = checker.selected_body(
                        &body,
                        &mut [None; 3],
                        (Some(owner), Some(254)),
                        (0, checker.departure_limit(&body)),
                    );
                    let expected = exact.selected_body(
                        &body,
                        &mut [None; 3],
                        (Some(owner), Some(254)),
                        (0, exact.departure_limit(&body)),
                    );
                    assert_eq!(
                        current, expected,
                        "graph={encoded} parallel={parallel} component={} role={} owner={owner}",
                        key.component, key.role
                    );
                    if expected {
                        accepted += 1;
                    } else {
                        rejected += 1;
                    }
                    compared += 1;
                }
            }
        }
    }
    assert_eq!(compared, 65_536);
    assert!(settled > 0 && fallback > 0 && accepted > 0 && rejected > 0);
}

#[test]
fn conditional_operands_keep_fallback_and_all_u8_actors_are_checked() {
    let leaf = wire(10, 11);
    let choice = Source::route(&leaf, &leaf, None);
    let source = Source::seq(&choice, &leaf);
    let scope = Scope {
        start: 0,
        split: 1,
        stop: 2,
    };
    let messages = wire_events::<3>(&source);
    for side in 0..2 {
        let mut pairs = [[0, 127], [0, 255], [17, 17]];
        pairs[2][side] = 256;
        let image = ActorImage::<3, 1>::causal_fixture(&pairs, &[(scope, [127, 255])]);
        let checker = Checker::wire_fixture(&source, &image, &messages);
        let body = Body {
            entry_owners: &EntryOwners::EMPTY,
            source: &source,
            start: 0,
            key: key(10),
        };
        assert_eq!(checker.constant_actor_count, None);
        for arm in [Arm::Left, Arm::Right] {
            let selected = [Selection { scope, arm }];
            assert!(matches!(
                checker.origins(&body, 0, &Context::new(&selected)),
                Ok(_)
            ));
        }
    }
    let two = Source::seq(&leaf, &leaf);
    let four = Source::seq(&two, &two);
    let eight = Source::seq(&four, &four);
    let sixteen = Source::seq(&eight, &eight);
    let thirty_two = Source::seq(&sixteen, &sixteen);
    let sixty_four = Source::seq(&thirty_two, &thirty_two);
    let source = Source::seq(&sixty_four, &sixty_four);
    let pairs =
        core::array::from_fn::<_, 128, _>(|event| [(2 * event) as u16, (2 * event + 1) as u16]);
    let image = ActorImage::<128, 0>::causal_fixture(&pairs, &[]);
    let messages = wire_events::<128>(&source);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let body = Body {
        entry_owners: &EntryOwners::EMPTY,
        source: &source,
        start: 0,
        key: key(10),
    };
    assert_eq!(checker.constant_actor_count, Some(256));
    let mut roots = ACTOR_ROOTS;
    let mut seeds = [false; ACTOR_COUNT];
    checker
        .origins_graph(
            (&source, 0),
            key(10),
            (&mut roots, &mut seeds),
            (&mut [0; 128], &mut [0; 128]),
            &Context::new(&[]),
        )
        .unwrap();
    for actor in 0..=255u8 {
        let root = Checker::<128>::component_root(&mut roots, actor);
        assert!(seeds[root as usize]);
    }
    assert_eq!(checker.origins(&body, 0, &Context::new(&[])), Ok(false));
}

#[test]
fn an_actual_endpoint_payload_keeps_full_resource_key_permission() {
    let resource = EndpointKey {
        component: 1,
        role: 200,
    };
    let source = Source::Send(Message {
        from: key(0),
        to: key(1),
        label: 7,
        payload: Payload::Endpoint(resource),
    });
    let mut facts = Scratch::<8, 1>::new();
    let mut image = ActorImage::<1, 0>::new();
    super::super::super::compile_actor_image_into(&source, &mut facts, &mut image).unwrap();
    let checker = Checker::<1>::validated(&source, &image, &facts);
    for (queried, expected) in [(resource, false), (key(200), true)] {
        let body = Body {
            entry_owners: &EntryOwners::EMPTY,
            source: &source,
            start: 0,
            key: queried,
        };
        let mut roots = ACTOR_ROOTS;
        let mut seeds = [false; ACTOR_COUNT];
        checker
            .origins_graph(
                (&source, 0),
                queried,
                (&mut roots, &mut seeds),
                (&mut [0; 1], &mut [0; 1]),
                &Context::new(&[]),
            )
            .unwrap();
        assert_eq!(
            seeds[Checker::<1>::component_root(&mut roots, 0) as usize],
            !expected
        );
        assert_eq!(checker.origins(&body, 1, &Context::new(&[])), Ok(expected));
    }
}

#[test]
fn identical_coowned_permission_does_not_need_identical_route_seed_membership() {
    let left = wire(4, 5);
    let right = wire(6, 7);
    let source = Source::route(&left, &right, None);
    let image = ActorImage::<2, 0>::causal_fixture(&[[0, 1], [0, 1]], &[]);
    let messages = wire_events::<2>(&source);
    let checker = Checker::wire_fixture(&source, &image, &messages);
    let mut exact = Checker::wire_fixture(&source, &image, &messages);
    exact.constant_actor_count = None;
    let body = Body {
        entry_owners: &EntryOwners::EMPTY,
        source: &source,
        start: 0,
        key: key(4),
    };
    let path = Context::new(&[]);
    let scope = Scope {
        start: 0,
        split: 1,
        stop: 2,
    };
    assert_eq!(exact.origins(&body, 0, &path), Err(scope));
    assert_eq!(
        checker.permission_prefix(
            (&source, 0),
            &[3; 2],
            (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
            (&body, 0),
            &path,
        ),
        Ok(true)
    );
    assert_eq!(checker.origins(&body, 0, &path), Ok(true));
    for current in [&checker, &exact] {
        assert!(current.selected_body(
            &body,
            &mut [None; 2],
            (Some(0), Some(1)),
            (0, current.departure_limit(&body)),
        ));
    }
}

#[test]
fn unequal_route_credit_keeps_only_actual_common_authority() {
    let left = wire(4, 5);
    let right = wire(4, 6);
    let tail = wire(7, 8);
    let choice = Source::route(&left, &right, None);
    let source = Source::seq(&choice, &tail);
    let messages = wire_events::<3>(&source);
    for (tail_sender, queried, expected) in [(0, key(4), true), (1, key(7), false)] {
        let image = ActorImage::<3, 0>::causal_fixture(&[[0, 1], [0, 2], [tail_sender, 3]], &[]);
        let checker = Checker::wire_fixture(&source, &image, &messages);
        let mut exact = Checker::wire_fixture(&source, &image, &messages);
        exact.constant_actor_count = None;
        let body = Body {
            entry_owners: &EntryOwners::EMPTY,
            source: &source,
            start: 0,
            key: queried,
        };
        let path = Context::new(&[]);
        assert!(matches!(
            checker.permission_prefix(
                (&source, 0),
                &[3; 3],
                (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
                (&body, 0),
                &path,
            ),
            Err(_)
        ));
        assert_eq!(
            checker.common_permission_prefix(
                (&source, 0),
                (&body, 0),
                (&mut [0; ACTOR_WORDS], &mut [0; ACTOR_WORDS]),
                &path,
            ),
            expected,
        );
        for current in [&checker, &exact] {
            assert_eq!(
                current.selected_body(
                    &body,
                    &mut [None; 3],
                    (Some(0), Some(254)),
                    (0, current.departure_limit(&body)),
                ),
                expected
            );
        }
    }
}
