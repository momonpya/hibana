//! Real Endpoint calls for route heads followed by one common loan/return.
//! The head sink is a distinct logical view held by the same physical owner.
//! No source progress or route selection is written by these regressions.

use super::*;
use crate::runtime::resolver::{DecisionArm, ResolverError, ResolverRef};
use core::cell::Cell;
use std::{
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    task::Wake,
};

type HeadLoan<'r> = g::Msg<32, Endpoint<'r, 12>>;
type HeadRequest = g::Send<1, 12, Head>;
type LoanCycle = g::Seq<
    g::Send<1, 4, Loan<'static>>,
    g::Seq<g::Send<10, 2, Use>, g::Seq<g::Send<2, 10, Reply>, g::Send<4, 1, Loan<'static>>>>,
>;
type AlternativeHeads = g::Seq<g::Resolve<g::Route<HeadRequest, HeadRequest>, 173>, LoanCycle>;
type FamilySteps<C> = g::Seq<
    g::Send<0, 1, Loan<'static>>,
    g::Seq<
        g::Send<0, 1, SeedLoan<'static>>,
        g::Seq<
            g::Send<0, 1, HeadLoan<'static>>,
            g::Seq<
                g::Roll<Body, 0>,
                g::Seq<
                    g::Roll<C>,
                    g::Seq<
                        g::Send<1, 0, Loan<'static>>,
                        g::Seq<g::Send<1, 0, SeedLoan<'static>>, g::Send<1, 0, HeadLoan<'static>>>,
                    >,
                >,
            >,
        >,
    >,
>;

struct WakeCount(AtomicUsize);

impl Wake for WakeCount {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

// Same public projections, bootstrap transfers and actual affine values as
// the parent fixture, with one extra owned sink for the co-owned head.
fn with_heads<C: g::ProgramShape>(
    resolved: bool,
    initial: Option<DecisionArm>,
    run: impl for<'r> FnOnce(Fixture<'r>, Endpoint<'r, 12>, &TestTransport, &Cell<Option<DecisionArm>>),
) {
    let source = g::Program::<FamilySteps<C>>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p10 = crate::runtime::program::project::<10>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let choice = Cell::new(initial);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    if resolved {
        rv.set_resolver(
            &p1,
            ResolverRef::<173>::decision_state(&choice, |choice| {
                choice.get().ok_or_else(ResolverError::unavailable)
            }),
        )
        .unwrap();
    }
    let session = SessionId::new(1773);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let peer = rv.enter(session, &p2).unwrap();
    let observer = rv.enter(session, &p3).unwrap();
    let borrower = rv.enter(session, &p4).unwrap();
    let resource = rv.enter(session, &p10).unwrap();
    let seed = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    ready(issuer.send::<Loan>(resource)).unwrap();
    let resource = ready(owner.recv::<Loan>()).unwrap();
    ready(issuer.send::<SeedLoan>(seed)).unwrap();
    let seed = ready(owner.recv::<SeedLoan>()).unwrap();
    ready(issuer.send::<HeadLoan>(sink)).unwrap();
    let sink = ready(owner.recv::<HeadLoan>()).unwrap();
    assert!(network.queue_is_empty());
    run(
        Fixture {
            issuer,
            owner,
            peer,
            observer,
            borrower,
            resource,
            seed,
        },
        sink,
        &network,
        &choice,
    );
}

fn retire_sink<'r>(
    issuer: &mut Endpoint<'r, 0>,
    owner: &mut Endpoint<'r, 1>,
    sink: Endpoint<'r, 12>,
) {
    ready(owner.send::<HeadLoan>(sink)).unwrap();
    let _sink = ready(issuer.recv::<HeadLoan>()).unwrap();
}

#[test]
fn nullable_alternative_heads_keep_one_original_waiter_until_the_common_actual_return() {
    for selected in [DecisionArm::Left, DecisionArm::Right] {
        with_heads::<AlternativeHeads>(
            true,
            Some(selected),
            |Fixture {
                 mut issuer,
                 mut owner,
                 mut peer,
                 mut observer,
                 mut borrower,
                 mut resource,
                 mut seed,
             },
             mut sink,
             network,
             _| {
                kernel(&owner, 1, |kernel| {
                    let start = event(kernel, 11, 2, 40);
                    let body = kernel
                        .context
                        .program
                        .source_roll_containing(start, start + 1)
                        .unwrap();
                    assert!(kernel.progress.cursor.nullable_body_quiet(body));
                    assert!(
                        !kernel
                            .progress
                            .cursor
                            .nullable_body_complete(body, &mut |scope| kernel
                                .selected_arm_for_scope(scope))
                    );
                });
                {
                    let mut listener = pin!(resource.offer_incoming());
                    assert!(
                        listener
                            .as_mut()
                            .poll(&mut Context::from_waker(Waker::noop()))
                            .is_pending()
                    );
                    ready(owner.send::<Head>(&1)).unwrap();
                    assert_eq!(ready(sink.recv::<Head>()).unwrap(), 1);
                }
                kernel(&owner, 1, |kernel| {
                    let departure = event(kernel, 1, 4, 30);
                    let interval = kernel.nullable_interval(departure).unwrap();
                    let heads: std::vec::Vec<_> = (interval.first..interval.departure)
                        .filter(|&head| kernel.nullable_interval_has_head(interval, head))
                        .collect();
                    assert_eq!(heads.len(), 2);
                    for (arm, head) in heads.into_iter().enumerate() {
                        assert_eq!(kernel.nullable_concrete_actors(head), Some([1, 1]));
                        assert_eq!(
                            kernel.nullable_source_row_done(head, RoleLocalDirection::Send),
                            arm == selected.index() as usize
                        );
                    }
                    assert!(kernel.nullable_interval_active(interval));
                });
                let wakes = Arc::new(WakeCount(AtomicUsize::new(0)));
                let waker = Waker::from(wakes.clone());
                let mut cx = Context::from_waker(&waker);
                {
                    let mut first = pin!(seed.send::<Seed>(&7));
                    assert!(first.as_mut().poll(&mut cx).is_pending());
                    ready(owner.send::<Loan>(resource)).unwrap();
                    let mut borrowed = borrowed(&mut borrower);
                    ready(borrowed.send::<Use>(&9)).unwrap();
                    assert_eq!(ready(peer.recv::<Use>()).unwrap(), 9);
                    ready(peer.send::<Reply>(&9)).unwrap();
                    assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 9);
                    ready(borrower.send::<Loan>(borrowed)).unwrap();
                    assert!(
                        first.as_mut().poll(&mut cx).is_pending(),
                        "a queued return is not its owner's receipt"
                    );
                    let before = wakes.0.load(Ordering::Relaxed);
                    resource = ready(owner.recv::<Loan>()).unwrap();
                    assert!(
                        wakes.0.load(Ordering::Relaxed) > before,
                        "the actual receipt must wake the same held waiter"
                    );
                    assert!(matches!(first.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
                }
                assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 7);
                loaded(&mut resource, &mut peer, 11);
                tail(&mut resource, &mut peer, &mut observer, 13);
                retire(&mut issuer, &mut owner, resource, seed);
                retire_sink(&mut issuer, &mut owner, sink);
                assert!(network.queue_is_empty());
            },
        );
    }
}

#[test]
fn nullable_final_unused_endpoint_preserves_the_actual_unreceived_suffix() {
    with_heads::<AlternativeHeads>(
        true,
        Some(DecisionArm::Right),
        |Fixture {
             mut issuer,
             mut owner,
             mut peer,
             mut observer,
             mut borrower,
             mut resource,
             mut seed,
         },
         mut sink,
         network,
         _| {
            ready(owner.send::<Head>(&1)).unwrap();
            assert_eq!(ready(sink.recv::<Head>()).unwrap(), 1);
            resource = continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 2);
            ready(seed.send::<Seed>(&3)).unwrap();
            assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 3);
            loaded(&mut resource, &mut peer, 4);
            ready(peer.send::<Suffix>(&5)).unwrap();
            ready(resource.send::<Tail>(&6)).unwrap();
            assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 6);
            kernel(&observer, 3, |kernel| {
                let suffix = event(kernel, 2, 3, 44);
                assert!(!kernel.nullable_source_row_done(suffix, RoleLocalDirection::Recv));
            });
            assert!(!network.queue_is_empty());
            retire(&mut issuer, &mut owner, resource, seed);
            retire_sink(&mut issuer, &mut owner, sink);
            kernel(&observer, 3, |kernel| {
                let suffix = event(kernel, 2, 3, 44);
                assert!(!kernel.nullable_source_row_done(suffix, RoleLocalDirection::Recv));
            });
            assert!(!network.queue_is_empty());
            assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 5);
            kernel(&observer, 3, |kernel| {
                let suffix = event(kernel, 2, 3, 44);
                assert!(kernel.nullable_source_row_done(suffix, RoleLocalDirection::Recv));
            });
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_alternative_heads_retain_the_partial_and_staged_input_cut() {
    for selected in [DecisionArm::Left, DecisionArm::Right] {
        with_heads::<AlternativeHeads>(
            true,
            Some(selected),
            |Fixture {
                 mut issuer,
                 mut owner,
                 mut peer,
                 mut observer,
                 mut borrower,
                 mut resource,
                 mut seed,
             },
             mut sink,
             network,
             _| {
                let mut cx = Context::from_waker(Waker::noop());
                ready(seed.send::<Seed>(&1)).unwrap();
                assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 1);
                {
                    let mut head = pin!(owner.send::<Head>(&2));
                    assert!(head.as_mut().poll(&mut cx).is_pending());
                    ready(peer.send::<Request>(&3)).unwrap();
                    assert_eq!(ready(resource.recv::<Request>()).unwrap(), 3);
                    ready(resource.send::<Permit>(&4)).unwrap();
                    assert_eq!(ready(peer.recv::<Permit>()).unwrap(), 4);
                    assert!(head.as_mut().poll(&mut cx).is_pending());
                    ready(peer.send::<Loaded>(&5)).unwrap();
                    let incoming = ready(resource.offer_incoming()).unwrap();
                    assert!(
                        head.as_mut().poll(&mut cx).is_pending(),
                        "staged ingress is not actual input receipt"
                    );
                    assert_eq!(ready(incoming.recv::<Loaded>()).unwrap(), 5);
                    assert!(matches!(head.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
                }
                assert_eq!(ready(sink.recv::<Head>()).unwrap(), 2);
                ready(owner.send::<Loan>(resource)).unwrap();
                let mut borrowed = borrowed(&mut borrower);
                ready(peer.send::<Suffix>(&6)).unwrap();
                assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 6);
                ready(borrowed.send::<Use>(&7)).unwrap();
                assert_eq!(ready(peer.recv::<Use>()).unwrap(), 7);
                ready(peer.send::<Reply>(&8)).unwrap();
                assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 8);
                ready(borrower.send::<Loan>(borrowed)).unwrap();
                resource = ready(owner.recv::<Loan>()).unwrap();
                ready(resource.send::<Tail>(&9)).unwrap();
                assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 9);
                retire(&mut issuer, &mut owner, resource, seed);
                retire_sink(&mut issuer, &mut owner, sink);
                assert!(network.queue_is_empty());
            },
        );
    }
}

#[test]
fn nullable_unpublished_other_head_cannot_reuse_the_previous_return() {
    for selected in [DecisionArm::Left, DecisionArm::Right] {
        with_heads::<AlternativeHeads>(
            true,
            Some(selected),
            |Fixture {
                 mut issuer,
                 mut owner,
                 mut peer,
                 mut observer,
                 mut borrower,
                 mut resource,
                 mut seed,
             },
             mut sink,
             network,
             choice| {
                let mut cx = Context::from_waker(Waker::noop());
                ready(owner.send::<Head>(&1)).unwrap();
                assert_eq!(ready(sink.recv::<Head>()).unwrap(), 1);
                resource =
                    continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 2);
                choice.set(Some(if selected == DecisionArm::Left {
                    DecisionArm::Right
                } else {
                    DecisionArm::Left
                }));
                network.pause_send(1);
                {
                    let mut second = pin!(owner.send::<Head>(&3));
                    assert!(second.as_mut().poll(&mut cx).is_pending());
                    assert!(network.paused_send_is_waiting(1));
                    network.resume_send();
                    park_accepted(&seed, 1);
                    kernel(&seed, 11, |kernel| {
                        let departure = event(kernel, 1, 4, 30);
                        let returned = event(kernel, 4, 1, 30);
                        assert!(
                            kernel.nullable_source_row_done(returned, RoleLocalDirection::Recv)
                        );
                        assert!(kernel.nullable_interval_active(
                            kernel.nullable_interval(departure).unwrap()
                        ));
                    });
                    {
                        let mut first = pin!(seed.send::<Seed>(&4));
                        assert!(
                            first.as_mut().poll(&mut cx).is_pending(),
                            "accepted alternative head reserves its new invocation before publication"
                        );
                        publish_accepted(&resource, 1);
                        assert!(
                            first.as_mut().poll(&mut cx).is_pending(),
                            "publishing the new head cannot reuse the old return"
                        );
                        assert_eq!(ready(sink.recv::<Head>()).unwrap(), 3);
                    }
                    // publish_accepted already ran this real send's completion
                    // half. Observe that publication and the new return reset;
                    // the helper contract requires dropping this frontend,
                    // not polling its completed kernel state a second time.
                    kernel(&resource, 1, |kernel| {
                        assert!(matches!(
                            kernel.operation.pending_io,
                            PendingIo::Send(SendState::Done)
                        ));
                        let departure = event(kernel, 1, 4, 30);
                        let interval = kernel.nullable_interval(departure).unwrap();
                        let selected_head = (interval.first..interval.departure)
                            .filter(|&head| kernel.nullable_interval_has_head(interval, head))
                            .nth(choice.get().unwrap().index() as usize)
                            .unwrap();
                        assert!(
                            kernel
                                .nullable_source_row_done(selected_head, RoleLocalDirection::Send)
                        );
                        assert!(
                            !kernel.nullable_source_row_done(
                                interval.returned,
                                RoleLocalDirection::Recv
                            )
                        );
                        assert!(kernel.nullable_interval_active(interval));
                    });
                }
                resource =
                    continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 5);
                ready(seed.send::<Seed>(&6)).unwrap();
                assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 6);
                loaded(&mut resource, &mut peer, 7);
                tail(&mut resource, &mut peer, &mut observer, 8);
                retire(&mut issuer, &mut owner, resource, seed);
                retire_sink(&mut issuer, &mut owner, sink);
                assert!(network.queue_is_empty());
            },
        );
    }
}

#[test]
fn nullable_alternative_head_does_not_use_a_previous_body_after_unpublished_reentry() {
    for selected in [DecisionArm::Left, DecisionArm::Right] {
        with_heads::<AlternativeHeads>(
            true,
            Some(selected),
            |Fixture {
                 mut issuer,
                 mut owner,
                 mut peer,
                 mut observer,
                 mut borrower,
                 mut resource,
                 mut seed,
             },
             mut sink,
             network,
             _| {
                let mut cx = Context::from_waker(Waker::noop());
                ready(seed.send::<Seed>(&1)).unwrap();
                assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 1);
                loaded(&mut resource, &mut peer, 2);
                tail(&mut resource, &mut peer, &mut observer, 3);
                network.pause_send(11);
                {
                    let mut fresh = pin!(seed.send::<Seed>(&4));
                    assert!(fresh.as_mut().poll(&mut cx).is_pending());
                    assert!(network.paused_send_is_waiting(11));
                    network.resume_send();
                    park_accepted(&owner, 11);
                    assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 4);
                    let mut head = pin!(owner.send::<Head>(&5));
                    assert!(
                        head.as_mut().poll(&mut cx).is_pending(),
                        "old completion cannot drain an accepted new body"
                    );
                    publish_accepted(&resource, 11);
                    assert!(head.as_mut().poll(&mut cx).is_pending());
                    loaded(&mut resource, &mut peer, 6);
                    assert!(matches!(head.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
                }
                assert_eq!(ready(sink.recv::<Head>()).unwrap(), 5);
                resource =
                    continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 7);
                tail(&mut resource, &mut peer, &mut observer, 8);
                retire(&mut issuer, &mut owner, resource, seed);
                retire_sink(&mut issuer, &mut owner, sink);
                assert!(network.queue_is_empty());
            },
        );
    }
}

#[test]
fn nullable_parallel_heads_do_not_form_an_alternative_interval() {
    type ParallelHeads = g::Seq<g::Par<HeadRequest, g::Send<1, 2, Suffix>>, LoanCycle>;
    with_heads::<ParallelHeads>(false, None, |mut fixture, _sink, network, _| {
        kernel(&fixture.owner, 1, |kernel| {
            let departure = event(kernel, 1, 4, 30);
            assert!(kernel.nullable_interval(departure).is_none());
        });
        let mut head = pin!(fixture.owner.send::<Head>(&1));
        assert!(
            head.as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert!(network.queue_is_empty());
    });
}

#[test]
fn nullable_unknown_unsupported_head_cannot_borrow_another_arms_certificate() {
    type AlternativeLoan<'r> = g::Msg<33, Endpoint<'r, 11>>;
    type EndpointHead =
        g::Seq<g::Send<1, 12, AlternativeLoan<'static>>, g::Send<12, 1, AlternativeLoan<'static>>>;
    type Unsupported = g::Seq<g::Resolve<g::Route<HeadRequest, EndpointHead>, 173>, LoanCycle>;
    with_heads::<Unsupported>(true, None, |mut fixture, _sink, network, _| {
        kernel(&fixture.owner, 1, |kernel| {
            let departure = event(kernel, 1, 4, 30);
            assert!(
                kernel.nullable_interval(departure).is_none(),
                "every source alternative needs its own admissible wire head"
            );
        });
        let mut head = pin!(fixture.owner.send::<Head>(&1));
        match head.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(Err(error)) => assert!(error.is_unavailable(), "{error:?}"),
            Poll::Ready(Ok(())) => panic!("an unknown resolver must not authorize a head"),
            Poll::Pending => {}
        }
        assert!(network.queue_is_empty());
    });
}
