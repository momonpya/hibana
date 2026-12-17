mod common;

use common::TestTransport;
use core::{
    cell::Cell,
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use hibana::{
    Endpoint, g,
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::{Projectable, project},
        tap,
    },
};
use std::{
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    task::Wake,
};

type Packet = g::Msg<120, u32>;
type Read = g::Msg<121, u32>;
type Reply = g::Msg<122, u32>;
type ReaderClosed = g::Msg<123, i32>;
type ProducerClosed = g::Msg<124, i32>;
type Loan<'r> = g::Msg<47, Endpoint<'r, 2>>;

fn source() -> impl Projectable + Copy {
    let input = g::seq(g::send::<1, 2, Packet>(), g::send::<1, 2, ProducerClosed>());
    let read = g::seq(g::send::<0, 2, Read>(), g::send::<2, 0, Reply>());
    g::par(input, g::route(read, g::send::<0, 2, ReaderClosed>()))
}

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

fn wait_for_packet(cancel_first: bool, drop_preview: bool) {
    let source = source();
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let committed = Cell::new(0usize);
    let capture = |event: tap::TapEvent| {
        if matches!(event.id(), tap::ENDPOINT_SEND | tap::ENDPOINT_RECV) {
            committed.set(committed.get() + 1);
        }
    };
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    let sid = SessionId::new(15900);
    let mut reader = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut producer = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut data = rv.enter(sid, &project::<2>(&source)).unwrap();
    ready(reader.send::<Read>(&4)).unwrap();
    assert_eq!(
        ready(ready(data.offer_incoming()).unwrap().recv::<Read>()).unwrap(),
        4
    );
    let before = committed.get();
    if cancel_first {
        let mut abandoned = pin!(data.offer_incoming());
        assert!(
            abandoned
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert_eq!(committed.get(), before);
    }
    let wake = Arc::new(WakeCount::default());
    let waker = Waker::from(wake.clone());
    let packet = {
        let offer = data.offer_incoming();
        assert!(core::mem::size_of_val(&offer) <= 2 * core::mem::size_of::<usize>());
        let mut original = pin!(offer);
        assert!(
            original
                .as_mut()
                .poll(&mut Context::from_waker(&waker))
                .is_pending()
        );
        assert_eq!(committed.get(), before);
        ready(producer.send::<Packet>(&91)).unwrap();
        assert!(wake.0.load(Ordering::SeqCst) > 0);
        let branch = match original.as_mut().poll(&mut Context::from_waker(&waker)) {
            Poll::Ready(Ok(branch)) => branch,
            _ => panic!("the original incoming offer did not resume"),
        };
        assert_eq!(branch.label(), 120);
        if drop_preview {
            drop(branch);
            None
        } else {
            Some(ready(branch.recv::<Packet>()).unwrap())
        }
    };
    let packet = packet.unwrap_or_else(|| {
        let branch = ready(data.offer_incoming()).unwrap();
        assert_eq!(branch.label(), 120);
        ready(branch.recv::<Packet>()).unwrap()
    });
    assert_eq!(packet, 91);
    ready(data.send::<Reply>(&packet)).unwrap();
    assert_eq!(ready(reader.recv::<Reply>()).unwrap(), 91);
    ready(producer.send::<ProducerClosed>(&17)).unwrap();
    assert_eq!(
        ready(
            ready(data.offer_incoming())
                .unwrap()
                .recv::<ProducerClosed>()
        )
        .unwrap(),
        17
    );
    assert!(network.queue_is_empty());
}

#[test]
fn original_incoming_future_waits_past_an_outgoing_reply_and_wakes() {
    wait_for_packet(false, false);
}

#[test]
fn cancelling_an_empty_incoming_offer_preserves_the_original_endpoint() {
    wait_for_packet(true, false);
}

#[test]
fn dropping_an_incoming_preview_preserves_its_actual_frame() {
    wait_for_packet(false, true);
    wait_for_packet(true, true);
}

#[test]
fn incoming_offer_moves_the_original_endpoint_and_returns_it_once() {
    let source = g::seq(
        g::send::<0, 1, Loan>(),
        g::seq(g::send::<2, 0, Packet>(), g::send::<1, 0, Loan>()),
    );
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(15901);
    let mut issuer = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut borrower = rv.enter(sid, &project::<1>(&source)).unwrap();
    let view = rv.enter(sid, &project::<2>(&source)).unwrap();
    let mut view = {
        let mut original = pin!(borrower.offer_incoming());
        assert!(
            original
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        ready(issuer.send::<Loan>(view)).unwrap();
        let branch = match original
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(branch)) => branch,
            _ => panic!("loan did not wake its original incoming offer"),
        };
        ready(branch.recv::<Loan>()).unwrap()
    };
    ready(view.send::<Packet>(&63)).unwrap();
    assert_eq!(ready(issuer.recv::<Packet>()).unwrap(), 63);
    ready(borrower.send::<Loan>(view)).unwrap();
    let returned = ready(ready(issuer.offer_incoming()).unwrap().recv::<Loan>()).unwrap();
    drop(returned);
    assert!(network.queue_is_empty());
}

#[test]
fn parallel_fragments_keep_their_own_incoming_waits() {
    let source = g::par(g::send::<0, 2, Packet>(), g::send::<1, 2, Reply>());
    let network = TestTransport::new();
    let mut slab = [0; 32 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(15902);
    let mut first = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut second = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut data = rv.enter(sid, &project::<2>(&source)).unwrap();
    let [mut first_input, mut second_input] = data.par().unwrap();
    let mut original = pin!(first_input.offer_incoming());
    assert!(
        original
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
            .is_pending()
    );
    ready(second.send::<Reply>(&8)).unwrap();
    assert_eq!(
        ready(
            ready(second_input.offer_incoming())
                .unwrap()
                .recv::<Reply>()
        )
        .unwrap(),
        8
    );
    ready(first.send::<Packet>(&7)).unwrap();
    let branch = match original
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(Ok(branch)) => branch,
        _ => panic!("independent fragment did not resume"),
    };
    assert_eq!(ready(branch.recv::<Packet>()).unwrap(), 7);
    assert!(network.queue_is_empty());
}

#[test]
fn a_parked_outgoing_preview_is_not_reinterpreted_as_an_input() {
    let source = source();
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(15903);
    let mut reader = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut data = rv.enter(sid, &project::<2>(&source)).unwrap();
    let _producer = rv.enter(sid, &project::<1>(&source)).unwrap();
    ready(reader.send::<Read>(&4)).unwrap();
    ready(ready(data.offer_incoming()).unwrap().recv::<Read>()).unwrap();
    let outgoing = ready(data.offer()).unwrap();
    assert_eq!(outgoing.label(), 122);
    drop(outgoing);
    let rejected = match ready(data.offer_incoming()) {
        Ok(_) => panic!("outgoing preview was returned as an incoming frame"),
        Err(error) => error,
    };
    assert!(format!("{rejected:?}").contains("PhaseInvariant"));
    assert!(!rejected.is_unavailable());
    assert!(ready(data.send::<Reply>(&91)).is_err());
    assert!(network.queue_is_empty());
}

#[test]
fn an_incoming_preview_keeps_the_existing_label_check() {
    let source = g::send::<0, 1, Packet>();
    let network = TestTransport::new();
    let mut slab = [0; 32 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage.init().rendezvous(&mut slab, network).unwrap();
    let sid = SessionId::new(15904);
    let mut sender = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut receiver = rv.enter(sid, &project::<1>(&source)).unwrap();
    ready(sender.send::<Packet>(&44)).unwrap();
    let branch = ready(receiver.offer_incoming()).unwrap();
    let rejected = ready(branch.recv::<Reply>()).unwrap_err();
    assert!(!rejected.is_unavailable());
    assert!(format!("{rejected:?}").contains("LabelMismatch"));
}

#[test]
fn an_input_and_output_can_share_the_same_public_message_type() {
    let source = g::par(
        g::send::<1, 2, Packet>(),
        g::route(
            g::seq(g::send::<0, 2, Read>(), g::send::<2, 0, Packet>()),
            g::send::<0, 2, ReaderClosed>(),
        ),
    );
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(15905);
    let mut reader = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut producer = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut data = rv.enter(sid, &project::<2>(&source)).unwrap();
    ready(reader.send::<Read>(&4)).unwrap();
    ready(ready(data.offer_incoming()).unwrap().recv::<Read>()).unwrap();
    let value = {
        let mut original = pin!(data.offer_incoming());
        assert!(
            original
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        ready(producer.send::<Packet>(&37)).unwrap();
        let branch = match original
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(branch)) => branch,
            _ => panic!("shared-label input was hidden by its outgoing operation"),
        };
        ready(branch.recv::<Packet>()).unwrap()
    };
    ready(data.send::<Packet>(&value)).unwrap();
    assert_eq!(ready(reader.recv::<Packet>()).unwrap(), 37);
    assert!(network.queue_is_empty());
}
