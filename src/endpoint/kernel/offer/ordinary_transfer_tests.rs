use core::{future::Future, task::Poll};

use crate::{
    Endpoint, g,
    runtime::{SessionKitStorage, ids::SessionId, program::project},
    test_support::transport::TestTransport,
};

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn ordinary_transfer_preview_keeps_the_real_value_until_typed_send()
-> core::result::Result<(), hibana::EndpointError> {
    for cancel in [false, true] {
        type Loan<'r> = g::Msg<47, Endpoint<'r, 3>>;
        type Data = g::Msg<61, u8>;
        type Returned<'r> = g::Msg<48, Endpoint<'r, 3>>;
        let global = g::seq(
            g::send::<0, 1, Loan>(),
            g::seq(g::send::<3, 2, Data>(), g::send::<1, 0, Returned>()),
        );
        let p0 = project::<0>(&global);
        let p1 = project::<1>(&global);
        let p2 = project::<2>(&global);
        let p3 = project::<3>(&global);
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
        let sid = SessionId::new(1971);
        let mut owner = rv0.enter(sid, &p0).unwrap();
        let mut worker = rv1.enter(sid, &p1).unwrap();
        let mut peer = rv2.enter(sid, &p2).unwrap();
        let db = rv0.enter(sid, &p3).unwrap();
        crate::test_support::in_process::timeout(core::time::Duration::from_secs(1), async {
            async {
                async {
                    if cancel {
                        let preview = owner.offer().await?;
                        assert_eq!(preview.label(), 47);
                        assert!(network.queue_is_empty());
                        // This tests preview cancellation, not application flow.
                        drop(preview);
                    }
                    let preview = owner.offer().await?;
                    assert_eq!(preview.label(), 47);
                    assert!(network.queue_is_empty());
                    preview.send::<Loan>(db).await?;
                    let _db = owner.recv::<Returned>().await?;
                    Ok::<_, crate::EndpointError>(())
                };
                async {
                    let mut db = worker.recv::<Loan>().await?;
                    db.send::<Data>(&37).await?;
                    worker.offer().await?.send::<Returned>(db).await
                };
                async {
                    assert_eq!(peer.recv::<Data>().await?, 37);
                    Ok::<_, crate::EndpointError>(())
                };
            }
            .await
        })
        .await
        .expect("ordinary transfer round trip stalled")?;
        assert!(network.queue_is_empty());
    }
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn ordinary_transfer_still_waits_for_its_original_positive_prefix()
-> core::result::Result<(), hibana::EndpointError> {
    type Work = g::Msg<10, ()>;
    type Done = g::Msg<11, ()>;
    type Loan<'r> = g::Msg<47, Endpoint<'r, 3>>;
    let global = g::seq(
        g::seq(g::send::<3, 2, Work>(), g::send::<2, 3, Done>()).roll(),
        g::send::<0, 1, Loan>(),
    );
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let p2 = project::<2>(&global);
    let p3 = project::<3>(&global);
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
    let sid = SessionId::new(1972);
    let mut owner = rv0.enter(sid, &p0).unwrap();
    let mut worker = rv1.enter(sid, &p1).unwrap();
    let mut peer = rv2.enter(sid, &p2).unwrap();
    let mut db = rv0.enter(sid, &p3).unwrap();
    {
        let mut offer = core::pin::pin!(owner.offer());
        core::future::poll_fn(|cx| {
            assert!(offer.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        })
        .await;
    }
    assert!(network.queue_is_empty());
    crate::test_support::in_process::timeout(core::time::Duration::from_secs(1), async {
        async {
            async {
                db.send::<Work>(&()).await?;
                db.recv::<Done>().await?;
                owner.offer().await?.send::<Loan>(db).await
            };
            async {
                peer.recv::<Work>().await?;
                peer.send::<Done>(&()).await
            };
            async {
                let _db = worker.recv::<Loan>().await?;
                Ok::<_, crate::EndpointError>(())
            };
        }
        .await
    })
    .await
    .expect("completed positive prefix did not enable transfer")?;
    assert!(network.queue_is_empty());
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn incoming_mode_and_actual_frames_keep_priority_over_an_independent_transfer()
-> core::result::Result<(), hibana::EndpointError> {
    for incoming_only in [false, true] {
        type Input = g::Msg<24, u8>;
        type Loan<'r> = g::Msg<47, Endpoint<'r, 3>>;
        let global = g::par(g::send::<0, 1, Loan>(), g::send::<2, 0, Input>());
        let p0 = project::<0>(&global);
        let p1 = project::<1>(&global);
        let p2 = project::<2>(&global);
        let p3 = project::<3>(&global);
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
        let sid = SessionId::new(1973);
        let mut owner = rv0.enter(sid, &p0).unwrap();
        let mut worker = rv1.enter(sid, &p1).unwrap();
        let mut peer = rv2.enter(sid, &p2).unwrap();
        let db = rv0.enter(sid, &p3).unwrap();
        if incoming_only {
            let mut offer = core::pin::pin!(owner.offer_incoming());
            core::future::poll_fn(|cx| {
                assert!(offer.as_mut().poll(cx).is_pending());
                Poll::Ready(())
            })
            .await;
        }
        peer.send::<Input>(&91).await?;
        let input = if incoming_only {
            owner.offer_incoming().await?
        } else {
            owner.offer().await?
        };
        assert_eq!(input.label(), 24);
        assert_eq!(input.recv::<Input>().await?, 91);
        let preview = owner.offer().await?;
        assert_eq!(preview.label(), 47);
        assert!(network.queue_is_empty());
        preview.send::<Loan>(db).await?;
        let _db = worker.recv::<Loan>().await?;
        assert!(network.queue_is_empty());
    }
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn ordinary_wire_output_does_not_become_an_unframed_offer()
-> core::result::Result<(), hibana::EndpointError> {
    type Wire = g::Msg<47, u8>;
    let global = g::send::<0, 1, Wire>();
    let p0 = project::<0>(&global);
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let mut owner = rv.enter(SessionId::new(1974), &p0).unwrap();
    assert!(owner.offer().await.is_err());
    assert!(network.queue_is_empty());
    Ok(())
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn matching_label_cannot_replace_the_actual_endpoint_payload()
-> core::result::Result<(), hibana::EndpointError> {
    type Loan<'r> = g::Msg<47, Endpoint<'r, 3>>;
    type Wrong = g::Msg<47, u8>;
    let global = g::send::<0, 1, Loan>();
    let p0 = project::<0>(&global);
    let p3 = project::<3>(&global);
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(1975);
    let mut owner = rv.enter(sid, &p0).unwrap();
    let _db = rv.enter(sid, &p3).unwrap();
    let preview = owner.offer().await?;
    assert_eq!(preview.label(), 47);
    assert!(preview.send::<Wrong>(&7).await.is_err());
    assert!(network.queue_is_empty());
    Ok(())
}
