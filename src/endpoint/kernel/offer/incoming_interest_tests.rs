use crate::{
    Endpoint, g,
    runtime::{SessionKitStorage, ids::SessionId, program::project, tap},
    test_support::transport::TestTransport,
};
use core::{
    cell::Cell,
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use std::{
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    task::Wake,
};

fn ready<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("fixture operation unexpectedly pending"),
    }
}

#[derive(Default)]
struct WakeCount(AtomicUsize);
impl Wake for WakeCount {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn excluded_original_input_survives_pending_cancel_and_independent_wake() {
    type Held = g::Msg<80, u32>;
    type Datum = g::Msg<81, i32>;
    let source = g::par(g::send::<1, 0, Held>(), g::send::<2, 0, Datum>());
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let sends = Cell::new(0);
    let receives = Cell::new(0);
    let capture = |event: tap::TapEvent| {
        if event.id() == tap::ENDPOINT_SEND {
            sends.set(sends.get() + 1);
        }
        if event.id() == tap::ENDPOINT_RECV {
            receives.set(receives.get() + 1);
        }
    };
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    let sid = SessionId::new(1980);
    let mut receiver = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut first = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut second = rv.enter(sid, &project::<2>(&source)).unwrap();
    ready(first.send::<Held>(&0x1234abcd)).unwrap();
    let original = network.accepted_frame(0, 0);
    {
        let mut cancelled = pin!(receiver.offer_incoming_except::<(Held,)>());
        assert!(
            cancelled
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert_eq!((sends.get(), receives.get()), (1, 0));
        let retained = network.accepted_frame(0, 0);
        assert_eq!(retained.witness, original.witness);
        assert_eq!(retained.payload(), original.payload());
    }
    let wake = Arc::new(WakeCount::default());
    let waker = Waker::from(wake.clone());
    {
        let future = receiver.offer_incoming_except::<(Held,)>();
        assert!(core::mem::size_of_val(&future) <= 2 * core::mem::size_of::<usize>());
        let mut original_wait = pin!(future);
        assert!(
            original_wait
                .as_mut()
                .poll(&mut Context::from_waker(&waker))
                .is_pending()
        );
        ready(second.send::<Datum>(&-37)).unwrap();
        assert!(
            wake.0.load(Ordering::SeqCst) > 0,
            "included lane must wake the original future"
        );
        let branch = match original_wait
            .as_mut()
            .poll(&mut Context::from_waker(&waker))
        {
            Poll::Ready(Ok(branch)) => branch,
            _ => panic!("original narrowed wait did not resume"),
        };
        assert_eq!(branch.label(), 81);
        assert_eq!(ready(branch.recv::<Datum>()).unwrap(), -37);
    }
    assert_eq!((sends.get(), receives.get()), (2, 1));
    let retained = network.accepted_frame(0, 0);
    assert_eq!(retained.witness, original.witness);
    assert_eq!(retained.header.bytes(), original.header.bytes());
    assert_eq!(retained.payload(), original.payload());
    // Empty tuple and ordinary preview cancellation preserve the actual frame.
    drop(ready(receiver.offer_incoming_except::<()>()).unwrap());
    assert_eq!(receives.get(), 1);
    assert_eq!(ready(receiver.recv::<Held>()).unwrap(), 0x1234abcd);
    assert_eq!((sends.get(), receives.get()), (2, 2));
    assert!(network.queue_is_empty());
}

#[test]
fn exact_label_and_schema_both_narrow_without_hiding_other_contracts() {
    type Held = g::Msg<84, u8>;
    type SameLabel = g::Msg<84, u16>;
    type SameSchema = g::Msg<85, u8>;
    let source = g::par(
        g::send::<1, 0, Held>(),
        g::par(g::send::<2, 0, SameLabel>(), g::send::<3, 0, SameSchema>()),
    );
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(1981);
    let mut receiver = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut one = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut two = rv.enter(sid, &project::<2>(&source)).unwrap();
    let mut three = rv.enter(sid, &project::<3>(&source)).unwrap();
    ready(one.send::<Held>(&9)).unwrap();
    ready(two.send::<SameLabel>(&700)).unwrap();
    ready(three.send::<SameSchema>(&11)).unwrap();
    let first = ready(receiver.offer_incoming_except::<(Held, Held)>()).unwrap();
    if first.label() == 84 {
        assert_eq!(ready(first.recv::<SameLabel>()).unwrap(), 700);
        assert_eq!(
            ready(
                ready(receiver.offer_incoming_except::<(Held,)>())
                    .unwrap()
                    .recv::<SameSchema>()
            )
            .unwrap(),
            11
        );
    } else {
        assert_eq!(first.label(), 85);
        assert_eq!(ready(first.recv::<SameSchema>()).unwrap(), 11);
        assert_eq!(
            ready(
                ready(receiver.offer_incoming_except::<(Held,)>())
                    .unwrap()
                    .recv::<SameLabel>()
            )
            .unwrap(),
            700
        );
    }
    assert_eq!(ready(receiver.recv::<Held>()).unwrap(), 9);
    assert!(network.queue_is_empty());
}

#[test]
fn excluded_route_head_is_retained_while_an_independent_eof_arrives() {
    type Held = g::Msg<86, u8>;
    type Alternative = g::Msg<87, u8>;
    type Ack = g::Msg<88, u8>;
    type Eof = g::Msg<89, i32>;
    let source = g::par(
        g::route(
            g::seq(g::send::<1, 0, Held>(), g::send::<0, 1, Ack>()),
            g::seq(g::send::<1, 0, Alternative>(), g::send::<0, 1, Ack>()),
        ),
        g::send::<2, 0, Eof>(),
    );
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let committed = Cell::new(0);
    let capture = |event: tap::TapEvent| {
        if event.id() == tap::ENDPOINT_RECV {
            committed.set(committed.get() + 1);
        }
    };
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    let sid = SessionId::new(1982);
    let mut receiver = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut source_peer = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut eof_peer = rv.enter(sid, &project::<2>(&source)).unwrap();
    ready(source_peer.send::<Held>(&19)).unwrap();
    let original = network.accepted_frame(0, 0);
    {
        let mut pending = pin!(receiver.offer_incoming_except::<(Held,)>());
        assert!(
            pending
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert_eq!(committed.get(), 0);
        ready(eof_peer.send::<Eof>(&0)).unwrap();
        let branch = match pending
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(branch)) => branch,
            _ => panic!("real EOF was hidden by excluded route input"),
        };
        assert_eq!(branch.label(), 89);
        assert_eq!(ready(branch.recv::<Eof>()).unwrap(), 0);
    }
    assert_eq!(committed.get(), 1);
    assert_eq!(network.accepted_frame(0, 0).witness, original.witness);
    assert_eq!(
        ready(ready(receiver.offer_incoming()).unwrap().recv::<Held>()).unwrap(),
        19
    );
    ready(receiver.send::<Ack>(&31)).unwrap();
    assert_eq!(ready(source_peer.recv::<Ack>()).unwrap(), 31);
    assert_eq!(committed.get(), 3);
    assert!(network.queue_is_empty());
}

#[test]
fn excluded_endpoint_payload_keeps_the_actual_resource_and_distinguishes_its_identity() {
    type Loan<'r> = g::Msg<47, Endpoint<'r, 3>>;
    type DifferentResource<'r> = g::Msg<47, Endpoint<'r, 4>>;
    type Data = g::Msg<90, u8>;
    type Returned<'r> = g::Msg<48, Endpoint<'r, 3>>;
    let source = g::seq(
        g::send::<0, 1, Loan>(),
        g::seq(g::send::<3, 2, Data>(), g::send::<1, 0, Returned>()),
    );
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(1983);
    let mut issuer = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut receiver = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut peer = rv.enter(sid, &project::<2>(&source)).unwrap();
    let resource = rv.enter(sid, &project::<3>(&source)).unwrap();
    ready(issuer.send::<Loan>(resource)).unwrap();
    let original = network.accepted_frame(1, 0);
    {
        let mut pending = pin!(receiver.offer_incoming_except::<(Loan,)>());
        assert!(
            pending
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
    }
    assert_eq!(network.accepted_frame(1, 0).witness, original.witness);
    let mut resource = ready(
        ready(receiver.offer_incoming_except::<(DifferentResource,)>())
            .unwrap()
            .recv::<Loan>(),
    )
    .unwrap();
    ready(resource.send::<Data>(&43)).unwrap();
    assert_eq!(ready(peer.recv::<Data>()).unwrap(), 43);
    ready(receiver.send::<Returned>(resource)).unwrap();
    let _same_resource = ready(issuer.recv::<Returned>()).unwrap();
    assert!(network.queue_is_empty());
}

#[test]
fn genuine_parallel_borrows_do_not_expand_their_interest_region() {
    type Held = g::Msg<92, u32>;
    type Other = g::Msg<93, u32>;
    let source = g::par(g::send::<1, 0, Held>(), g::send::<2, 0, Other>());
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(1984);
    let mut receiver = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut one = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut two = rv.enter(sid, &project::<2>(&source)).unwrap();
    let [mut first, mut second] = receiver.par().unwrap();
    ready(one.send::<Held>(&47)).unwrap();
    ready(two.send::<Other>(&53)).unwrap();
    {
        let mut excluded = pin!(first.offer_incoming_except::<(Held,)>());
        assert!(
            excluded
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert_eq!(
            ready(
                ready(second.offer_incoming_except::<(Held,)>())
                    .unwrap()
                    .recv::<Other>()
            )
            .unwrap(),
            53
        );
        assert!(
            excluded
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
    }
    assert_eq!(
        ready(
            ready(first.offer_incoming_except::<()>())
                .unwrap()
                .recv::<Held>()
        )
        .unwrap(),
        47
    );
    assert!(network.queue_is_empty());
}

#[test]
fn narrowing_does_not_select_an_output_or_waive_a_real_predecessor() {
    type Need = g::Msg<94, ()>;
    type Input = g::Msg<95, u8>;
    type Irrelevant = g::Msg<96, u8>;
    let source = g::seq(g::send::<0, 1, Need>(), g::send::<1, 0, Input>());
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(1985);
    let mut receiver = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut peer = rv.enter(sid, &project::<1>(&source)).unwrap();
    {
        let mut pending = pin!(receiver.offer_incoming_except::<(Irrelevant,)>());
        assert!(
            pending
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert!(network.queue_is_empty());
    }
    ready(receiver.send::<Need>(&())).unwrap();
    {
        let mut pending = pin!(receiver.offer_incoming_except::<(Irrelevant,)>());
        assert!(
            pending
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        ready(peer.recv::<Need>()).unwrap();
        ready(peer.send::<Input>(&59)).unwrap();
        let branch = match pending
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(branch)) => branch,
            _ => panic!("actual predecessor and input did not resume the original wait"),
        };
        assert_eq!(ready(branch.recv::<Input>()).unwrap(), 59);
    }
    assert!(network.queue_is_empty());
}

#[test]
fn incompatible_parked_route_preview_is_not_unselected_by_narrowing() {
    type First = g::Msg<97, u8>;
    type Other = g::Msg<98, u8>;
    let source = g::route(g::send::<1, 0, First>(), g::send::<1, 0, Other>());
    let network = TestTransport::new();
    let mut slab = [0; 65536];
    let receives = Cell::new(0);
    let capture = |event: tap::TapEvent| {
        if event.id() == tap::ENDPOINT_RECV {
            receives.set(receives.get() + 1);
        }
    };
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    let sid = SessionId::new(1986);
    let mut receiver = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut peer = rv.enter(sid, &project::<1>(&source)).unwrap();
    ready(peer.send::<First>(&61)).unwrap();
    let preview = ready(receiver.offer_incoming()).unwrap();
    assert_eq!(preview.label(), 97);
    drop(preview);
    assert_eq!(receives.get(), 0);
    let error = match ready(receiver.offer_incoming_except::<(First,)>()) {
        Err(error) => error,
        Ok(_) => panic!("already materialized choice was silently unselected"),
    };
    assert_eq!(
        std::format!("{error:?}"),
        "EndpointError { operation: \"offer\", kind: PhaseInvariant }"
    );
    assert_eq!(receives.get(), 0);
    assert!(!error.is_unavailable());
    // Deliberately terminal negative; no completed-session claim.
}

#[test]
fn sealed_tuple_interest_has_no_per_future_storage_cost() {
    use crate::endpoint::futures::{IncomingExceptInterest, OfferFuture};
    type Many = (
        g::Msg<1, u8>,
        g::Msg<2, u16>,
        g::Msg<3, [u8; 32]>,
        g::Msg<4, i32>,
        g::Msg<5, ()>,
        g::Msg<6, Endpoint<'static, 7>>,
    );
    assert_eq!(
        core::mem::size_of::<OfferFuture<'static, 'static, 0>>(),
        core::mem::size_of::<OfferFuture<'static, 'static, 0, IncomingExceptInterest<Many>>>()
    );
    assert!(
        core::mem::size_of::<OfferFuture<'static, 'static, 0, IncomingExceptInterest<Many>>>()
            <= 2 * core::mem::size_of::<usize>()
    );
}
