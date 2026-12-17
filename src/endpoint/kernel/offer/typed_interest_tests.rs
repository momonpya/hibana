use core::{future::Future, task::Poll};

use crate::{
    g,
    runtime::{SessionKitStorage, ids::SessionId, program::project},
    test_support::transport::TestTransport,
};

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn typed_interest_waits_for_the_source_and_keeps_unrelated_outputs_unselected()
-> core::result::Result<(), hibana::EndpointError> {
    for cancel_preview in [false, true] {
        type Need = g::Msg<10, u8>;
        type Wanted = g::Msg<11, u8>;
        type Other = g::Msg<12, u8>;
        type WrongSchema = g::Msg<11, u16>;
        type WrongLabel = g::Msg<13, u8>;
        let global = g::par(
            g::send::<0, 2, Other>(),
            g::seq(g::send::<2, 0, Need>(), g::send::<0, 1, Wanted>()),
        );
        let p0 = project::<0>(&global);
        let p1 = project::<1>(&global);
        let p2 = project::<2>(&global);
        let network = TestTransport::new();
        let mut slab0 = [0; 65536];
        let mut slab1 = [0; 65536];
        let mut slab2 = [0; 65536];
        let mut s0 = SessionKitStorage::uninit();
        let mut s1 = SessionKitStorage::uninit();
        let mut s2 = SessionKitStorage::uninit();
        let rv0 = s0.init().rendezvous(&mut slab0, network.clone()).unwrap();
        let rv1 = s1.init().rendezvous(&mut slab1, network.clone()).unwrap();
        let rv2 = s2.init().rendezvous(&mut slab2, network.clone()).unwrap();
        let sid = SessionId::new(1976);
        let mut owner = rv0.enter(sid, &p0).unwrap();
        let mut receiver = rv1.enter(sid, &p1).unwrap();
        let mut peer = rv2.enter(sid, &p2).unwrap();
        {
            let mut offer = core::pin::pin!(owner.offer_with_send::<Wanted>());
            core::future::poll_fn(|cx| {
                assert!(offer.as_mut().poll(cx).is_pending());
                Poll::Ready(())
            })
            .await;
        }
        assert!(network.queue_is_empty());
        peer.send::<Need>(&41).await?;
        let input = owner.offer_with_send::<Wanted>().await?;
        assert_eq!(input.label(), 10);
        assert_eq!(input.recv::<Need>().await?, 41);
        {
            // The real Wanted is now source-enabled. Same label with the
            // wrong payload schema must not select it or the Other output.
            let mut offer = core::pin::pin!(owner.offer_with_send::<WrongSchema>());
            core::future::poll_fn(|cx| {
                assert!(offer.as_mut().poll(cx).is_pending());
                Poll::Ready(())
            })
            .await;
        }
        {
            let mut offer = core::pin::pin!(owner.offer_with_send::<WrongLabel>());
            core::future::poll_fn(|cx| {
                assert!(offer.as_mut().poll(cx).is_pending());
                Poll::Ready(())
            })
            .await;
        }
        if cancel_preview {
            let preview = owner.offer_with_send::<Wanted>().await?;
            assert_eq!(preview.label(), 11);
            assert!(network.queue_is_empty());
            drop(preview);
        }
        let preview = owner.offer_with_send::<Wanted>().await?;
        assert_eq!(preview.label(), 11);
        assert!(network.queue_is_empty());
        preview.send::<Wanted>(&85).await?;
        assert_eq!(receiver.recv::<Wanted>().await?, 85);
        owner.send::<Other>(&97).await?;
        assert_eq!(peer.recv::<Other>().await?, 97);
        assert!(network.queue_is_empty());
    }
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn typed_ordinary_wire_interest_does_not_override_an_actual_parallel_input()
-> core::result::Result<(), hibana::EndpointError> {
    type Input = g::Msg<20, u8>;
    type Output = g::Msg<21, u8>;
    let global = g::par(g::send::<0, 1, Output>(), g::send::<2, 0, Input>());
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let p2 = project::<2>(&global);
    let network = TestTransport::new();
    let mut slab0 = [0; 65536];
    let mut slab1 = [0; 65536];
    let mut slab2 = [0; 65536];
    let mut s0 = SessionKitStorage::uninit();
    let mut s1 = SessionKitStorage::uninit();
    let mut s2 = SessionKitStorage::uninit();
    let rv0 = s0.init().rendezvous(&mut slab0, network.clone()).unwrap();
    let rv1 = s1.init().rendezvous(&mut slab1, network.clone()).unwrap();
    let rv2 = s2.init().rendezvous(&mut slab2, network.clone()).unwrap();
    let sid = SessionId::new(1977);
    let mut owner = rv0.enter(sid, &p0).unwrap();
    let mut receiver = rv1.enter(sid, &p1).unwrap();
    let mut peer = rv2.enter(sid, &p2).unwrap();
    peer.send::<Input>(&29).await?;
    let input = owner.offer_with_send::<Output>().await?;
    assert_eq!(input.label(), 20);
    assert_eq!(input.recv::<Input>().await?, 29);
    let output = owner.offer_with_send::<Output>().await?;
    assert_eq!(output.label(), 21);
    assert!(network.queue_is_empty());
    output.send::<Output>(&53).await?;
    assert_eq!(receiver.recv::<Output>().await?, 53);
    assert!(network.queue_is_empty());
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn finite_send_set_preserves_source_order_and_preview_cancellation()
-> core::result::Result<(), hibana::EndpointError> {
    type Need = g::Msg<30, u8>;
    type First = g::Msg<31, u8>;
    type Second = g::Msg<32, u16>;
    type Other = g::Msg<33, u8>;
    type WrongFirst = g::Msg<31, u16>;
    type WrongSecond = g::Msg<32, u8>;
    let global = g::par(
        g::send::<0, 2, Other>(),
        g::seq(
            g::send::<2, 0, Need>(),
            g::seq(g::send::<0, 1, First>(), g::send::<0, 1, Second>()),
        ),
    );
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let p2 = project::<2>(&global);
    let network = TestTransport::new();
    let mut slab0 = [0; 65536];
    let mut slab1 = [0; 65536];
    let mut slab2 = [0; 65536];
    let mut s0 = SessionKitStorage::uninit();
    let mut s1 = SessionKitStorage::uninit();
    let mut s2 = SessionKitStorage::uninit();
    let rv0 = s0.init().rendezvous(&mut slab0, network.clone()).unwrap();
    let rv1 = s1.init().rendezvous(&mut slab1, network.clone()).unwrap();
    let rv2 = s2.init().rendezvous(&mut slab2, network.clone()).unwrap();
    let sid = SessionId::new(1978);
    let mut owner = rv0.enter(sid, &p0).unwrap();
    let mut receiver = rv1.enter(sid, &p1).unwrap();
    let mut peer = rv2.enter(sid, &p2).unwrap();
    {
        let mut blocked = core::pin::pin!(owner.offer_with_send::<(First, Second)>());
        core::future::poll_fn(|cx| {
            assert!(blocked.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        })
        .await;
    }
    assert!(network.queue_is_empty());
    peer.send::<Need>(&17).await?;
    let input = owner.offer_with_send::<(First, Second)>().await?;
    assert_eq!(input.recv::<Need>().await?, 17);
    {
        let mut wrong = core::pin::pin!(owner.offer_with_send::<(WrongFirst, WrongSecond)>());
        core::future::poll_fn(|cx| {
            assert!(wrong.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        })
        .await;
    }
    let cancelled = owner.offer_with_send::<(First, Second)>().await?;
    assert_eq!(cancelled.label(), 31);
    assert!(network.queue_is_empty());
    drop(cancelled);
    owner
        .offer_with_send::<(First, Second)>()
        .await?
        .send::<First>(&43)
        .await?;
    assert_eq!(receiver.recv::<First>().await?, 43);
    let cancelled = owner.offer_with_send::<(First, Second)>().await?;
    assert_eq!(cancelled.label(), 32);
    assert!(network.queue_is_empty());
    drop(cancelled);
    owner
        .offer_with_send::<(First, Second)>()
        .await?
        .send::<Second>(&1025)
        .await?;
    assert_eq!(receiver.recv::<Second>().await?, 1025);
    owner.send::<Other>(&97).await?;
    assert_eq!(peer.recv::<Other>().await?, 97);
    assert!(network.queue_is_empty());
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn finite_send_set_keeps_actual_incoming_priority_and_parallel_outputs()
-> core::result::Result<(), hibana::EndpointError> {
    type Input = g::Msg<40, u8>;
    type First = g::Msg<41, u8>;
    type Second = g::Msg<42, u16>;
    let global = g::par(
        g::par(g::send::<0, 1, First>(), g::send::<0, 1, Second>()),
        g::send::<2, 0, Input>(),
    );
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let p2 = project::<2>(&global);
    let network = TestTransport::new();
    let mut slab0 = [0; 65536];
    let mut slab1 = [0; 65536];
    let mut slab2 = [0; 65536];
    let mut s0 = SessionKitStorage::uninit();
    let mut s1 = SessionKitStorage::uninit();
    let mut s2 = SessionKitStorage::uninit();
    let rv0 = s0.init().rendezvous(&mut slab0, network.clone()).unwrap();
    let rv1 = s1.init().rendezvous(&mut slab1, network.clone()).unwrap();
    let rv2 = s2.init().rendezvous(&mut slab2, network.clone()).unwrap();
    let sid = SessionId::new(1979);
    let mut owner = rv0.enter(sid, &p0).unwrap();
    let mut receiver = rv1.enter(sid, &p1).unwrap();
    let mut peer = rv2.enter(sid, &p2).unwrap();
    peer.send::<Input>(&7).await?;
    let input = owner.offer_with_send::<(First, Second)>().await?;
    assert_eq!(input.label(), 40);
    assert_eq!(input.recv::<Input>().await?, 7);
    let mut observed = [0; 2];
    for label in &mut observed {
        let output = owner.offer_with_send::<(First, Second)>().await?;
        *label = output.label();
        assert!(network.queue_is_empty());
        match output.label() {
            41 => {
                output.send::<First>(&59).await?;
                assert_eq!(receiver.recv::<First>().await?, 59);
            }
            42 => {
                output.send::<Second>(&4097).await?;
                assert_eq!(receiver.recv::<Second>().await?, 4097);
            }
            label => panic!("unlisted output {label}"),
        }
    }
    observed.sort_unstable();
    assert_eq!(observed, [41, 42]);
    assert!(network.queue_is_empty());
    Ok(())
}
// Concrete Endpoint conformance checks for the original CVD shape. These are
// generic library examples, not a substitute global for auditing the app.
#[test]
fn finite_send_set_observes_selected_partial_or_zero_closure() {
    use core::{
        pin::pin,
        task::{Context, Waker},
    };
    fn ready<T>(future: impl Future<Output = T>) -> T {
        let mut future = pin!(future);
        match future
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(value) => value,
            Poll::Pending => panic!("actual selected-route operation unexpectedly pending"),
        }
    }
    type Growth = g::Msg<50, u8>;
    type Exit = g::Msg<51, i32>;
    type ZeroExit = g::Msg<52, i32>;
    type Completion = g::Msg<194, u64>;
    type Forward = g::Msg<244, i32>;
    type Result = g::Msg<61, u64>;
    type Closed = g::Msg<243, i32>;
    type SinkLoan<'r> = g::Msg<59, crate::Endpoint<'r, 2>>;
    let body = g::seq(
        g::route(
            g::seq(
                g::send::<1, 0, Growth>(),
                g::par(
                    g::send::<0, 2, Completion>(),
                    g::seq(
                        g::send::<1, 0, Exit>(),
                        g::seq(g::send::<0, 3, Forward>(), g::send::<0, 2, Result>()),
                    ),
                ),
            ),
            g::seq(g::send::<1, 0, ZeroExit>(), g::send::<0, 3, Forward>()),
        ),
        g::send::<0, 3, Closed>(),
    );
    let source = g::seq(
        g::send::<4, 0, SinkLoan>(),
        g::seq(body, g::send::<0, 4, SinkLoan>()),
    );
    for partial in [false, true] {
        let network = TestTransport::new();
        let mut slab = [0; 65536];
        let mut storage = SessionKitStorage::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, network.clone())
            .unwrap();
        let sid = SessionId::new(if partial { 1997 } else { 1996 });
        let mut owner = rv.enter(sid, &project::<0>(&source)).unwrap();
        let mut producer = rv.enter(sid, &project::<1>(&source)).unwrap();
        let mut issuer = rv.enter(sid, &project::<4>(&source)).unwrap();
        let sink = rv.enter(sid, &project::<2>(&source)).unwrap();
        let mut monitor = rv.enter(sid, &project::<3>(&source)).unwrap();
        ready(issuer.send::<SinkLoan>(sink)).unwrap();
        let mut results = ready(owner.recv::<SinkLoan>()).unwrap();
        if partial {
            ready(producer.send::<Growth>(&7)).unwrap();
            assert_eq!(ready(owner.recv::<Growth>()).unwrap(), 7);
            ready(producer.send::<Exit>(&23)).unwrap();
            assert_eq!(ready(owner.recv::<Exit>()).unwrap(), 23);
        } else {
            ready(producer.send::<ZeroExit>(&23)).unwrap();
            assert_eq!(ready(owner.recv::<ZeroExit>()).unwrap(), 23);
        }
        ready(owner.send::<Forward>(&23)).unwrap();
        assert_eq!(ready(monitor.recv::<Forward>()).unwrap(), 23);
        if partial {
            {
                // Selecting a route does not turn its later ordinary result
                // into a newly selectable route head. No result is requested
                // while the actual physical Reply is still outstanding.
                let mut waiting = pin!(owner.offer_with_send::<Closed>());
                assert!(
                    waiting
                        .as_mut()
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_pending()
                );
            }
            assert!(network.queue_is_empty());
            ready(owner.send::<Completion>(&0x1234)).unwrap();
            // Keep the real completion receive delayed. Sender commit is the
            // original event; no extra receive acknowledgement is introduced.
            {
                let mut waiting = pin!(owner.offer_with_send::<Closed>());
                assert!(
                    waiting
                        .as_mut()
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_pending()
                );
            }
            let preview = ready(owner.offer_with_send::<(Closed, Result)>()).unwrap();
            assert_eq!(preview.label(), 61);
            drop(preview);
            let result = ready(owner.offer_with_send::<(Closed, Result)>()).unwrap();
            assert_eq!(result.label(), 61);
            ready(result.send::<Result>(&0x1234)).unwrap();
            assert_eq!(ready(results.recv::<Completion>()).unwrap(), 0x1234);
            assert_eq!(ready(results.recv::<Result>()).unwrap(), 0x1234);
        }
        let closed = ready(owner.offer_with_send::<(Closed, Result)>()).unwrap();
        assert_eq!(closed.label(), 243);
        ready(closed.send::<Closed>(&23)).unwrap();
        assert_eq!(ready(monitor.recv::<Closed>()).unwrap(), 23);
        ready(owner.send::<SinkLoan>(results)).unwrap();
        let _returned = ready(issuer.recv::<SinkLoan>()).unwrap();
        assert!(network.queue_is_empty());
    }
}

#[test]
fn original_next_growth_receive_waits_for_the_actual_coowned_completion() {
    use core::{
        pin::pin,
        task::{Context, Waker},
    };
    fn ready<T>(future: impl Future<Output = T>) -> T {
        let mut future = pin!(future);
        match future
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(value) => value,
            Poll::Pending => panic!("actual growth operation unexpectedly pending"),
        }
    }
    type Growth = g::Msg<53, u8>;
    type Completion = g::Msg<194, u64>;
    type Independent = g::Msg<54, u8>;
    type Exit = g::Msg<55, i32>;
    type HeadLoan<'r> = g::Msg<56, crate::Endpoint<'r, 10>>;
    type ServiceLoan<'r> = g::Msg<57, crate::Endpoint<'r, 11>>;
    type SinkLoan<'r> = g::Msg<58, crate::Endpoint<'r, 12>>;
    let visit = g::seq(
        g::send::<10, 11, Growth>(),
        g::par(
            g::send::<11, 12, Completion>(),
            g::send::<10, 3, Independent>(),
        ),
    );
    let source = g::seq(
        g::send::<4, 0, HeadLoan>(),
        g::seq(
            g::send::<4, 0, ServiceLoan>(),
            g::seq(
                g::send::<4, 0, SinkLoan>(),
                g::seq(
                    visit.roll(),
                    g::seq(
                        g::send::<10, 11, Exit>(),
                        g::seq(
                            g::send::<0, 4, HeadLoan>(),
                            g::seq(g::send::<0, 4, ServiceLoan>(), g::send::<0, 4, SinkLoan>()),
                        ),
                    ),
                ),
            ),
        ),
    );
    let network = TestTransport::new();
    let mut slab = [0; 131072];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(1998);
    let mut coordinator = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut issuer = rv.enter(sid, &project::<4>(&source)).unwrap();
    let mut peer = rv.enter(sid, &project::<3>(&source)).unwrap();
    let head = rv.enter(sid, &project::<10>(&source)).unwrap();
    let service = rv.enter(sid, &project::<11>(&source)).unwrap();
    let sink = rv.enter(sid, &project::<12>(&source)).unwrap();
    ready(issuer.send::<HeadLoan>(head)).unwrap();
    let mut producer = ready(coordinator.recv::<HeadLoan>()).unwrap();
    ready(issuer.send::<ServiceLoan>(service)).unwrap();
    let mut owner = ready(coordinator.recv::<ServiceLoan>()).unwrap();
    ready(issuer.send::<SinkLoan>(sink)).unwrap();
    let mut results = ready(coordinator.recv::<SinkLoan>()).unwrap();
    ready(producer.send::<Growth>(&11)).unwrap();
    assert_eq!(ready(owner.recv::<Growth>()).unwrap(), 11);
    ready(producer.send::<Independent>(&21)).unwrap();
    assert_eq!(ready(peer.recv::<Independent>()).unwrap(), 21);
    {
        // This is the same pinned next-G send across both actual194 cuts.
        // All three received Endpoint carriers really belong to actor0.
        // A transport enqueue alone is not a receiver-side physical effect.
        let mut next_growth = pin!(producer.send::<Growth>(&12));
        let mut published = match next_growth
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(())) => true,
            Poll::Pending => false,
            Poll::Ready(Err(error)) => panic!("G2 transport failed: {error:?}"),
        };
        std::println!("coowned G2 send before194={published}");
        {
            let mut receiver = pin!(owner.offer_incoming());
            assert!(
                receiver
                    .as_mut()
                    .poll(&mut Context::from_waker(Waker::noop()))
                    .is_pending(),
                "G2 became available to the physical effect receiver before original194"
            );
        }
        ready(owner.send::<Completion>(&0x1111)).unwrap();
        if !published {
            published = match next_growth
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
            {
                Poll::Ready(Ok(())) => true,
                Poll::Pending => false,
                Poll::Ready(Err(error)) => panic!("G2 transport after194send failed: {error:?}"),
            };
        }
        std::println!("coowned G2 send after194send/before194recv={published}");
        assert_eq!(ready(results.recv::<Completion>()).unwrap(), 0x1111);
        if !published {
            match next_growth
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
            {
                Poll::Ready(Ok(())) => {}
                other => panic!("G2 did not follow original complete194: {other:?}"),
            }
        }
        assert_eq!(ready(owner.recv::<Growth>()).unwrap(), 12);
    }
    ready(producer.send::<Independent>(&22)).unwrap();
    assert_eq!(ready(peer.recv::<Independent>()).unwrap(), 22);
    ready(owner.send::<Completion>(&0x2222)).unwrap();
    assert_eq!(ready(results.recv::<Completion>()).unwrap(), 0x2222);
    ready(producer.send::<Exit>(&0)).unwrap();
    assert_eq!(ready(owner.recv::<Exit>()).unwrap(), 0);
    ready(coordinator.send::<HeadLoan>(producer)).unwrap();
    let _head = ready(issuer.recv::<HeadLoan>()).unwrap();
    ready(coordinator.send::<ServiceLoan>(owner)).unwrap();
    let _service = ready(issuer.recv::<ServiceLoan>()).unwrap();
    ready(coordinator.send::<SinkLoan>(results)).unwrap();
    let _sink = ready(issuer.recv::<SinkLoan>()).unwrap();
    assert!(network.queue_is_empty());
}
