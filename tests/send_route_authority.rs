mod common;
#[path = "support/coowned_wait_negatives.rs"]
mod coowned_wait_negatives;
#[path = "../examples/support/in_process.rs"]
pub mod in_process;
#[path = "support/pending_cancel.rs"]
mod pending_cancel_support;

use core::{
    cell::Cell,
    future::Future,
    pin::pin,
    task::{Context, Poll},
};

use common::TestTransport;
use hibana::{
    g::{self, Msg},
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::{RoleProgram, project},
        resolver::{DecisionArm, ResolverError, ResolverRef},
        tap,
    },
};
use pending_cancel_support::PendingCancelTransport;

const SAME_LABEL: u8 = 55;
const DROP_ROUTE_RESOLVER: u16 = 0x98;
const DEEP_ROUTE_RESOLVER_0: u16 = 0x99;
const DEEP_ROUTE_RESOLVER_1: u16 = 0x9a;
const DEEP_ROUTE_RESOLVER_2: u16 = 0x9b;
const DEEP_ROUTE_RESOLVER_3: u16 = 0x9c;
const DEEP_ROUTE_RESOLVER_4: u16 = 0x9d;
static LEFT_ARM: DecisionArm = DecisionArm::Left;

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_parallel_borrow_rejects_a_siblings_send_before_calling_any_resolver()
-> core::result::Result<(), hibana::EndpointError> {
    use core::cell::Cell;
    type A = Msg<210, ()>;
    type B = Msg<211, ()>;
    type C = Msg<212, ()>;
    type D = Msg<213, ()>;
    let global = g::par(
        g::route(g::send::<0, 1, A>(), g::send::<0, 1, B>()).resolve::<0>(),
        g::route(g::send::<0, 1, C>(), g::send::<0, 1, D>()).resolve::<1>(),
    )
    .roll();
    let sender_program = project::<0>(&global);
    let receiver_program = project::<1>(&global);
    {
        for visit in 0..2 {
            for borrow_right in [false, true] {
                let calls = [Cell::new(0usize), Cell::new(0usize)];
                let network = TestTransport::new();
                let [mut slab0, mut slab1] = [[0; 32 * 1024]; 2];
                let mut s0 = SessionKitStorage::uninit();
                let mut s1 = SessionKitStorage::uninit();
                let rv0 = s0.init().rendezvous(&mut slab0, network.clone()).unwrap();
                let rv1 = s1.init().rendezvous(&mut slab1, network.clone()).unwrap();
                rv0.set_resolver(
                    &sender_program,
                    ResolverRef::<0>::decision_state(&calls, |calls| {
                        calls[0].set(calls[0].get() + 1);
                        Ok(DecisionArm::Left)
                    }),
                )
                .unwrap();
                rv0.set_resolver(
                    &sender_program,
                    ResolverRef::<1>::decision_state(&calls, |calls| {
                        calls[1].set(calls[1].get() + 1);
                        Ok(DecisionArm::Left)
                    }),
                )
                .unwrap();
                let sid = SessionId::new(9290);
                let mut sender = rv0.enter(sid, &sender_program).unwrap();
                let mut receiver = rv1.enter(sid, &receiver_program).unwrap();
                if visit == 1 {
                    let [mut a, mut b] = sender.par().unwrap();
                    let [mut c, mut d] = receiver.par().unwrap();
                    (async {
                        async {
                            async { (a.send::<A>(&())).await };

                            async { (b.send::<C>(&())).await };

                            async { (c.recv::<A>()).await };

                            async { (d.recv::<C>()).await };
                        }
                        .await
                    })
                    .await
                    .unwrap();
                }
                assert_eq!([calls[0].get(), calls[1].get()], [visit, visit]);
                let [mut a, mut b] = sender.par().unwrap();
                let rejected = (async {
                    if borrow_right {
                        b.send::<A>(&()).await
                    } else {
                        a.send::<C>(&()).await
                    }
                })
                .await;
                assert!(rejected.is_err());
                assert_eq!(
                    [calls[0].get(), calls[1].get()],
                    [visit, visit],
                    "an out-of-scope call must not invoke either resolver"
                );
                assert!(network.queue_is_empty());
            }
        }
    };

    Ok(())
}

fn choose_arm(arm: &DecisionArm) -> Result<DecisionArm, ResolverError> {
    Ok(*arm)
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn coowned_source_heads_share_callbacks_without_sharing_operations()
-> Result<(), hibana::EndpointError> {
    type FirstFile<'r> = Msg<1, hibana::Endpoint<'r, 9>>;
    type SecondFile<'r> = Msg<2, hibana::Endpoint<'r, 10>>;
    type First = Msg<3, u32>;
    type Second = Msg<4, u32>;
    type NoticeFirst = Msg<5, ()>;
    type NoticeSecond = Msg<6, ()>;
    type FirstAck = Msg<7, ()>;
    type SecondAck = Msg<8, ()>;
    const CHOOSE: u16 = 8202;
    let source = g::seq(
        g::par(g::send::<0, 2, FirstFile>(), g::send::<1, 2, SecondFile>()),
        g::seq(
            g::route(
                g::seq(
                    g::seq(g::send::<9, 0, First>(), g::send::<0, 2, FirstAck>()),
                    g::seq(g::send::<2, 1, NoticeFirst>(), g::send::<1, 2, SecondAck>()),
                ),
                g::seq(
                    g::seq(g::send::<10, 1, Second>(), g::send::<1, 2, SecondAck>()),
                    g::seq(g::send::<2, 0, NoticeSecond>(), g::send::<0, 2, FirstAck>()),
                ),
            )
            .resolve::<CHOOSE>()
            .roll(),
            g::par(g::send::<2, 0, FirstFile>(), g::send::<2, 1, SecondFile>()),
        ),
    );
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let p9 = project::<9>(&source);
    let p10 = project::<10>(&source);
    for (registration_view, reject_non_head) in [(9, false), (10, false), (9, true), (10, true)] {
        let decision = (Cell::new(DecisionArm::Left), Cell::new(0usize));
        let transport = TestTransport::new();
        let mut slab = [0; 128 * 1024];
        let mut storage = SessionKitStorage::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, transport.clone())
            .unwrap();
        let resolver = ResolverRef::<CHOOSE>::decision_state(&decision, |state| {
            state.1.set(state.1.get() + 1);
            Ok(state.0.get())
        });
        if registration_view == 9 {
            rv.set_resolver(&p9, resolver).unwrap();
        } else {
            rv.set_resolver(&p10, resolver).unwrap();
        }
        let session = SessionId::new(8202 + registration_view);
        let mut first = rv.enter(session, &p0).unwrap();
        let first_file = rv.enter(session, &p9).unwrap();
        let mut second = rv.enter(session, &p1).unwrap();
        let second_file = rv.enter(session, &p10).unwrap();
        let mut service = rv.enter(session, &p2).unwrap();
        async {
            async { first.send::<FirstFile>(first_file).await };
            async { second.send::<SecondFile>(second_file).await };
            Ok(())
        }
        .await?;
        let (mut first_file, mut second_file) = async {
            let [mut a, mut b] = service.par()?;
            async { a.recv::<FirstFile>().await };
            async { b.recv::<SecondFile>().await };
        }
        .await?;
        if reject_non_head {
            // A rejected protocol misuse may fault its session. Check the
            // non-head in its own fixture, before any resolver or wire output.
            assert!(service.send::<First>(&99).await.is_err());
            assert_eq!(decision.1.get(), 0);
            assert!(transport.queue_is_empty());
            continue;
        }
        for (visit, right) in [false, true, false, true, true, false]
            .into_iter()
            .enumerate()
        {
            decision.0.set(if right {
                DecisionArm::Right
            } else {
                DecisionArm::Left
            });
            if right {
                let calls_before = decision.1.get();
                if visit == 0 {
                    let mut waiting = pin!(first_file.send::<First>(&99));
                    let mut cx = Context::from_waker(std::task::Waker::noop());
                    assert!(matches!(waiting.as_mut().poll(&mut cx), Poll::Pending));
                } else {
                    let error = first_file.send::<First>(&99).await.unwrap_err();
                    assert!(error.is_unavailable(), "{error:?}");
                }
                assert_eq!(decision.1.get(), calls_before + 1);
                let mut refused = pin!(first_file.offer());
                let mut cx = Context::from_waker(std::task::Waker::noop());
                assert!(
                    !matches!(refused.as_mut().poll(&mut cx), Poll::Ready(Ok(_))),
                    "view9 must not publish view10's selected operation"
                );
            } else {
                let calls_before = decision.1.get();
                if visit == 0 {
                    let mut waiting = pin!(second_file.send::<Second>(&99));
                    let mut cx = Context::from_waker(std::task::Waker::noop());
                    assert!(matches!(waiting.as_mut().poll(&mut cx), Poll::Pending));
                } else {
                    let error = second_file.send::<Second>(&99).await.unwrap_err();
                    assert!(error.is_unavailable(), "{error:?}");
                }
                assert_eq!(decision.1.get(), calls_before + 1);
                let mut refused = pin!(second_file.offer());
                let mut cx = Context::from_waker(std::task::Waker::noop());
                assert!(
                    !matches!(refused.as_mut().poll(&mut cx), Poll::Ready(Ok(_))),
                    "view10 must not publish view9's selected operation"
                );
            }
            assert!(transport.queue_is_empty());
            let value = visit as u32 + 73;
            async {
                async {
                    if right {
                        second_file.send::<Second>(&value).await?;
                        service.recv::<SecondAck>().await?;
                        service.send::<NoticeSecond>(&()).await?;
                        service.recv::<FirstAck>().await?;
                    } else {
                        first_file.send::<First>(&value).await?;
                        service.recv::<FirstAck>().await?;
                        service.send::<NoticeFirst>(&()).await?;
                        service.recv::<SecondAck>().await?;
                    }
                    Ok(())
                };
                async {
                    if right {
                        first.recv::<NoticeSecond>().await?;
                    } else {
                        assert_eq!(first.recv::<First>().await?, value);
                    }
                    first.send::<FirstAck>(&()).await?;
                    Ok(())
                };
                async {
                    if right {
                        assert_eq!(second.recv::<Second>().await?, value);
                    } else {
                        second.recv::<NoticeFirst>().await?;
                    }
                    second.send::<SecondAck>(&()).await?;
                    Ok(())
                };
                Ok(())
            }
            .await?;
            assert!(transport.queue_is_empty());
        }
        let [mut a, mut b] = service.par()?;
        async {
            async { a.send::<FirstFile>(first_file).await };
            async { b.send::<SecondFile>(second_file).await };
            async { first.recv::<FirstFile>().await.map(drop) };
            async { second.recv::<SecondFile>().await.map(drop) };
            Ok(())
        }
        .await?;
        assert!(transport.queue_is_empty());
    }
    Ok(())
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_fresh_coowned_wire_head_retains_its_future_while_the_other_view_advances()
-> Result<(), hibana::EndpointError> {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    struct CountWake(AtomicUsize);
    impl std::task::Wake for CountWake {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    type Loan9<'r> = Msg<11, hibana::Endpoint<'r, 9>>;
    type Loan10<'r> = Msg<12, hibana::Endpoint<'r, 10>>;
    type First = Msg<13, u32>;
    type Second = Msg<14, u32>;
    type FirstAck = Msg<15, ()>;
    type SecondAck = Msg<16, ()>;
    const CHOOSE: u16 = 8203;
    let source = g::seq(
        g::par(g::send::<0, 2, Loan9>(), g::send::<0, 2, Loan10>()),
        g::seq(
            g::route(
                g::seq(g::send::<9, 0, First>(), g::send::<0, 2, FirstAck>()),
                g::seq(g::send::<10, 0, Second>(), g::send::<0, 2, SecondAck>()),
            )
            .resolve::<CHOOSE>()
            .roll(),
            g::par(g::send::<2, 0, Loan9>(), g::send::<2, 0, Loan10>()),
        ),
    );
    let p0 = project::<0>(&source);
    let p2 = project::<2>(&source);
    let p9 = project::<9>(&source);
    let p10 = project::<10>(&source);
    let decision = Cell::new(DecisionArm::Left);
    let transport = TestTransport::new();
    let mut slab = [0; 128 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p10,
        ResolverRef::<CHOOSE>::decision_state(&decision, |value| Ok(value.get())),
    )
    .unwrap();
    let sid = SessionId::new(8203);
    let mut owner = rv.enter(sid, &p0).unwrap();
    let mut service = rv.enter(sid, &p2).unwrap();
    let file9 = rv.enter(sid, &p9).unwrap();
    let file10 = rv.enter(sid, &p10).unwrap();
    {
        let [mut first, mut second] = owner.par()?;
        async {
            async { first.send::<Loan9>(file9).await };
            async { second.send::<Loan10>(file10).await };
            Ok(())
        }
        .await?;
    }
    let (mut file9, mut file10) = async {
        let [mut first, mut second] = service.par()?;
        async { first.recv::<Loan9>().await };
        async { second.recv::<Loan10>().await };
    }
    .await?;
    let value = 7315u32;
    let wake = Arc::new(CountWake(AtomicUsize::new(0)));
    let waker = std::task::Waker::from(wake.clone());
    let mut cx = Context::from_waker(&waker);
    {
        let mut pending = pin!(file10.send::<Second>(&value));
        assert!(matches!(pending.as_mut().poll(&mut cx), Poll::Pending));
        assert!(matches!(pending.as_mut().poll(&mut cx), Poll::Pending));
        assert!(
            transport.queue_is_empty(),
            "waiting must not initialize transport"
        );
        let before_wake = wake.0.load(Ordering::SeqCst);
        file9.send::<First>(&17).await?;
        assert!(
            wake.0.load(Ordering::SeqCst) > before_wake,
            "a committed different head must wake the retained live operation"
        );
        assert!(
            matches!(pending.as_mut().poll(&mut cx), Poll::Pending),
            "the original future must remain pending before the first arm's reply"
        );
        assert_eq!(owner.recv::<First>().await?, 17);
        assert!(matches!(pending.as_mut().poll(&mut cx), Poll::Pending));
        owner.send::<FirstAck>(&()).await?;
        assert!(matches!(pending.as_mut().poll(&mut cx), Poll::Pending));
        service.recv::<FirstAck>().await?;
        decision.set(DecisionArm::Right);
        pending.as_mut().await?;
    }
    assert_eq!(
        owner.recv::<Second>().await?,
        value,
        "same future must retain its exact input"
    );
    owner.send::<SecondAck>(&()).await?;
    service.recv::<SecondAck>().await?;
    {
        let [mut first, mut second] = service.par()?;
        async {
            async { first.send::<Loan9>(file9).await };
            async { second.send::<Loan10>(file10).await };
            Ok(())
        }
        .await?;
    }
    {
        let [mut first, mut second] = owner.par()?;
        async {
            async { first.recv::<Loan9>().await.map(drop) };
            async { second.recv::<Loan10>().await.map(drop) };
            Ok(())
        }
        .await?;
    }
    assert!(transport.queue_is_empty());
    Ok(())
}

fn same_label_outbound_program<const ROLE: u8>() -> RoleProgram<ROLE> {
    let left = g::send::<0, 1, Msg<SAME_LABEL, u32>>();
    let right = g::send::<0, 1, Msg<SAME_LABEL, u64>>();
    project(&g::route(left, right).resolve::<DROP_ROUTE_RESOLVER>())
}

fn five_nested_resolver_program<const ROLE: u8>() -> RoleProgram<ROLE> {
    project(
        &g::route(
            g::route(
                g::route(
                    g::route(
                        g::route(
                            g::send::<0, 1, Msg<56, u8>>(),
                            g::send::<0, 1, Msg<62, u8>>(),
                        )
                        .resolve::<DEEP_ROUTE_RESOLVER_4>(),
                        g::send::<0, 1, Msg<58, u8>>(),
                    )
                    .resolve::<DEEP_ROUTE_RESOLVER_3>(),
                    g::send::<0, 1, Msg<59, u8>>(),
                )
                .resolve::<DEEP_ROUTE_RESOLVER_2>(),
                g::send::<0, 1, Msg<60, u8>>(),
            )
            .resolve::<DEEP_ROUTE_RESOLVER_1>(),
            g::send::<0, 1, Msg<61, u8>>(),
        )
        .resolve::<DEEP_ROUTE_RESOLVER_0>(),
    )
}

fn resolver_audits(events: &[tap::TapEvent]) -> Vec<tap::TapEvent> {
    events
        .iter()
        .copied()
        .filter(|event| event.id() == tap::RESOLVER_AUDIT)
        .collect()
}

fn resolver_id(event: tap::TapEvent) -> u32 {
    event.arg1() & 0xffff
}

fn route_site(event: tap::TapEvent) -> u32 {
    event.arg1() >> 16
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn five_nested_resolved_send_uses_route_rows_without_fixed_proof_cap() {
    let mut slab = [0; 32 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let cluster = storage.init();
    {
        let transport = TestTransport::new();
        let sid = SessionId::new(0x0009_2701);
        let events = {
            let rv = cluster
                .rendezvous(&mut slab, transport)
                .expect("register rendezvous");
            let role0 = five_nested_resolver_program::<0>();
            let role1 = five_nested_resolver_program::<1>();
            rv.set_resolver(
                &role0,
                ResolverRef::<DEEP_ROUTE_RESOLVER_0>::decision_state(&LEFT_ARM, choose_arm),
            )
            .expect("install outermost route resolver");
            rv.set_resolver(
                &role0,
                ResolverRef::<DEEP_ROUTE_RESOLVER_1>::decision_state(&LEFT_ARM, choose_arm),
            )
            .expect("install nested route resolver 1");
            rv.set_resolver(
                &role0,
                ResolverRef::<DEEP_ROUTE_RESOLVER_2>::decision_state(&LEFT_ARM, choose_arm),
            )
            .expect("install nested route resolver 2");
            rv.set_resolver(
                &role0,
                ResolverRef::<DEEP_ROUTE_RESOLVER_3>::decision_state(&LEFT_ARM, choose_arm),
            )
            .expect("install nested route resolver 3");
            rv.set_resolver(
                &role0,
                ResolverRef::<DEEP_ROUTE_RESOLVER_4>::decision_state(&LEFT_ARM, choose_arm),
            )
            .expect("install innermost route resolver");
            let mut origin = rv.enter(sid, &role0).expect("attach origin");
            let mut peer = rv.enter(sid, &role1).expect("attach peer");

            {
                origin
                    .send::<Msg<56, u8>>(&56)
                    .await
                    .expect("five nested resolved send");
                let branch = peer.offer().await.expect("offer deep route");
                assert_eq!(
                    branch
                        .recv::<Msg<56, u8>>()
                        .await
                        .expect("deep nested recv"),
                    56
                );
            }

            rv.tap().collect::<Vec<_>>()
        };

        let mut ids = resolver_audits(&events)
            .into_iter()
            .map(resolver_id)
            .collect::<Vec<_>>();
        ids.sort_unstable();
        assert_eq!(
            ids,
            [
                DEEP_ROUTE_RESOLVER_0 as u32,
                DEEP_ROUTE_RESOLVER_1 as u32,
                DEEP_ROUTE_RESOLVER_2 as u32,
                DEEP_ROUTE_RESOLVER_3 as u32,
                DEEP_ROUTE_RESOLVER_4 as u32,
            ],
            "five nested route decisions must audit exactly once each: {events:?}"
        );
        let mut sites = resolver_audits(&events)
            .into_iter()
            .map(route_site)
            .collect::<Vec<_>>();
        sites.sort_unstable();
        sites.dedup();
        assert_eq!(
            sites.len(),
            5,
            "five nested route decisions must retain distinct route sites: {events:?}"
        );
    }
}

#[test]
fn dropping_pending_resolved_send_records_the_call_without_committing_progress() {
    let calls = Cell::new(0);
    let mut slab = [0; 32 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let cluster = storage.init();
    {
        let transport = PendingCancelTransport::new();
        let cancel_count = transport.cancel_count();
        let transport_view = transport.clone();
        let sid = SessionId::new(0x0009_2702);
        {
            let rv = cluster
                .rendezvous(&mut slab, transport)
                .expect("register rendezvous");
            let role0 = same_label_outbound_program::<0>();
            let role1 = same_label_outbound_program::<1>();
            rv.set_resolver(
                &role0,
                ResolverRef::<DROP_ROUTE_RESOLVER>::decision_state(&calls, |calls| {
                    calls.set(calls.get() + 1);
                    Ok(DecisionArm::Left)
                }),
            )
            .expect("install drop resolver");
            let mut origin = rv.enter(sid, &role0).expect("attach origin");
            let peer = rv.enter(sid, &role1).expect("attach peer");

            {
                let value = 2702u32;
                let mut send = pin!(origin.send::<Msg<SAME_LABEL, u32>>(&value));
                let waker = core::task::Waker::noop();
                let mut cx = Context::from_waker(waker);
                assert!(matches!(send.as_mut().poll(&mut cx), Poll::Pending));
            }

            let after_drop = rv.tap().collect::<Vec<_>>();
            assert_eq!(calls.get(), 1, "first poll may decide the route once");
            assert_eq!(cancel_count.get(), 1, "pending send drop must cancel once");
            assert!(
                transport_view.queue_is_empty(),
                "cancelled pending send must not leave a staged frame"
            );
            assert!(
                after_drop.iter().all(|event| {
                    !matches!(
                        event.id(),
                        tap::ROUTE_ARM_SELECTION
                            | tap::SCOPE_REENTRY
                            | tap::ENDPOINT_SEND
                            | tap::ENDPOINT_RECV
                            | tap::ENDPOINT_SESSION
                    )
                }),
                "dropping after transport pending must not commit progress: {after_drop:?}"
            );
            let audits = resolver_audits(&after_drop);
            assert_eq!(
                audits.len(),
                calls.get(),
                "each actual call remains observable after cancellation"
            );
            assert_eq!(resolver_id(audits[0]), u32::from(DROP_ROUTE_RESOLVER));
            assert_eq!(route_site(audits[0]), 0);
            assert_eq!(audits[0].arg0(), sid.raw());
            assert_eq!(
                audits[0].causal_key(),
                0,
                "origin actor selected the left arm"
            );
            drop(peer);
        }
    }
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn every_parallel_entry_checks_its_containing_resolver_before_sending()
-> core::result::Result<(), hibana::EndpointError> {
    type LeftFirst = Msg<201, ()>;
    type LeftParallel = Msg<202, ()>;
    type RightFirst = Msg<203, ()>;
    type RightParallel = Msg<204, ()>;
    let global = g::route(
        g::par(
            g::send::<0, 1, LeftFirst>(),
            g::send::<0, 2, LeftParallel>(),
        ),
        g::par(
            g::send::<0, 1, RightFirst>(),
            g::send::<0, 2, RightParallel>(),
        ),
    )
    .resolve::<317>();
    let owner_program = project::<0>(&global);
    let receiver_program = project::<2>(&global);
    let first_program = project::<1>(&global);
    {
        for choice in [DecisionArm::Left, DecisionArm::Right] {
            for requested_right in [false, true] {
                for first_entry in [false, true] {
                    let network = TestTransport::new();
                    let mut slab = [0; 32 * 1024];
                    let mut storage = SessionKitStorage::uninit();
                    let rv = storage
                        .init()
                        .rendezvous(&mut slab, network.clone())
                        .unwrap();
                    rv.set_resolver(
                        &owner_program,
                        ResolverRef::<317>::decision_state(&choice, choose_arm),
                    )
                    .unwrap();
                    let sid = SessionId::new(9278);
                    let mut owner = rv.enter(sid, &owner_program).unwrap();
                    let mut receiver = rv.enter(sid, &receiver_program).unwrap();
                    let mut first_receiver = rv.enter(sid, &first_program).unwrap();
                    let result = if first_entry {
                        if requested_right {
                            owner.send::<RightFirst>(&()).await
                        } else {
                            owner.send::<LeftFirst>(&()).await
                        }
                    } else if requested_right {
                        owner.send::<RightParallel>(&()).await
                    } else {
                        owner.send::<LeftParallel>(&()).await
                    };
                    let expected = requested_right == (choice == DecisionArm::Right);
                    assert_eq!(
                        result.is_ok(),
                        expected,
                        "{choice:?} right={requested_right} first={first_entry}: {result:?}"
                    );
                    if expected && first_entry {
                        if requested_right {
                            first_receiver.recv::<RightFirst>().await.unwrap();
                        } else {
                            first_receiver.recv::<LeftFirst>().await.unwrap();
                        }
                    } else if expected {
                        if requested_right {
                            receiver.recv::<RightParallel>().await.unwrap();
                        } else {
                            receiver.recv::<LeftParallel>().await.unwrap();
                        }
                    }
                    assert!(
                        network.queue_is_empty(),
                        "a rejected send must not enqueue a frame"
                    );
                }
            }
        }
    };

    Ok(())
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn resolved_parents_can_commit_message_selected_children()
-> core::result::Result<(), hibana::EndpointError> {
    type A = Msg<211, ()>;
    type B = Msg<212, ()>;
    type C = Msg<213, ()>;
    type D = Msg<214, ()>;
    let global = g::route(
        g::route(g::send::<0, 1, A>(), g::send::<0, 1, B>()),
        g::route(g::send::<0, 1, C>(), g::send::<0, 1, D>()),
    )
    .resolve::<318>();
    let owner_program = project::<0>(&global);
    let receiver_program = project::<1>(&global);
    {
        for choice in [DecisionArm::Left, DecisionArm::Right] {
            for right_child in [false, true] {
                let network = TestTransport::new();
                let mut slab = [0; 32 * 1024];
                let mut storage = SessionKitStorage::uninit();
                let rv = storage
                    .init()
                    .rendezvous(&mut slab, network.clone())
                    .unwrap();
                rv.set_resolver(
                    &owner_program,
                    ResolverRef::<318>::decision_state(&choice, choose_arm),
                )
                .unwrap();
                let sid = SessionId::new(9279);
                let mut owner = rv.enter(sid, &owner_program).unwrap();
                let mut receiver = rv.enter(sid, &receiver_program).unwrap();
                match (choice, right_child) {
                    (DecisionArm::Left, false) => {
                        owner.send::<A>(&()).await.unwrap();
                        receiver.recv::<A>().await.unwrap();
                    }
                    (DecisionArm::Left, true) => {
                        owner.send::<B>(&()).await.unwrap();
                        receiver.recv::<B>().await.unwrap();
                    }
                    (DecisionArm::Right, false) => {
                        owner.send::<C>(&()).await.unwrap();
                        receiver.recv::<C>().await.unwrap();
                    }
                    (DecisionArm::Right, true) => {
                        owner.send::<D>(&()).await.unwrap();
                        receiver.recv::<D>().await.unwrap();
                    }
                }
                assert!(network.queue_is_empty());
                let events = rv.tap().collect::<Vec<_>>();
                assert_eq!(
                    resolver_audits(&events).len(),
                    1,
                    "only the parent has a resolver"
                );
            }
        }
    };

    Ok(())
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn an_inner_roll_retains_its_enclosing_choice_until_the_outer_reentry()
-> core::result::Result<(), hibana::EndpointError> {
    {
        use core::cell::Cell;
        type Again = Msg<221, ()>;
        type Other = Msg<222, ()>;
        let global = g::route(g::send::<0, 1, Again>().roll(), g::send::<0, 1, Other>())
            .resolve::<319>()
            .roll();
        let p0 = project::<0>(&global);
        let p1 = project::<1>(&global);
        let calls = Cell::new(0);
        let network = TestTransport::new();
        let mut slab = [0; 32 * 1024];
        let mut storage = SessionKitStorage::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, network.clone())
            .unwrap();
        rv.set_resolver(
            &p0,
            ResolverRef::<319>::decision_state(&calls, |calls| {
                let count = calls.get();
                calls.set(count + 1);
                Ok(if count == 0 {
                    DecisionArm::Left
                } else {
                    DecisionArm::Right
                })
            }),
        )
        .unwrap();
        let sid = SessionId::new(9280);
        let mut sender = rv.enter(sid, &p0).unwrap();
        let mut receiver = rv.enter(sid, &p1).unwrap();
        sender.send::<Again>(&()).await.unwrap();
        receiver.recv::<Again>().await.unwrap();
        sender
            .send::<Again>(&())
            .await
            .expect("the inner visit retains the outer decision");
        receiver.recv::<Again>().await.unwrap();
        assert_eq!(calls.get(), 1);
        sender.send::<Other>(&()).await.unwrap();
        receiver.recv::<Other>().await.unwrap();
        assert_eq!(calls.get(), 2);
        assert!(network.queue_is_empty());
    };

    Ok(())
}
