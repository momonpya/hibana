//! Public regression module for tests/route_branch_receive_continuation.rs.
//! The measured prefix is the standalone sparse04 reproduction; this version
//! also completes the independent source siblings and reader-close before exit.

use super::common::TestTransport;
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

type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
type Read = g::Msg<195, u32>;
type Reply = g::Msg<61, u32>;
type Close = g::Msg<197, i32>;
type IndependentInput = g::Msg<200, ()>;
type IndependentOutput = g::Msg<201, ()>;

fn source<const DATA_OWNER: u8>() -> impl Projectable + Copy {
    let read = g::seq(g::send::<2, 3, Read>(), g::send::<3, 2, Reply>());
    let close = g::send::<2, 3, Close>();
    let public = g::route(g::seq(read.roll(), close), close);
    g::seq(
        g::send::<0, 1, Loan<2>>(),
        g::seq(
            g::send::<0, DATA_OWNER, Loan<3>>(),
            g::par(
                g::send::<2, 5, IndependentInput>(),
                g::par(g::send::<5, 3, IndependentOutput>(), public),
            ),
        ),
    )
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

fn ready<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("expected this fixture's actual input to be available"),
    }
}

fn run<const DATA_OWNER: u8>(next_offer: bool) -> usize {
    let source = source::<DATA_OWNER>();
    assert_eq!(g::diagnose(&source), None);
    let network = TestTransport::new();
    let mut slab = vec![0; 128 * 1024];
    let actual_read_lane = Cell::new(None);
    let capture = |event: tap::TapEvent| {
        if event.id() == tap::ENDPOINT_SEND && event.arg1() >> 24 == 2 && event.arg1() & 0xffff == 4
        {
            actual_read_lane.set(Some((event.arg1() >> 16) as u8));
        }
    };
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    let sid = SessionId::new(15800 + u32::from(DATA_OWNER) * 2 + u32::from(next_offer));
    let mut issuer = rv.enter(sid, &project::<0>(&source)).unwrap();
    let mut owner = rv.enter(sid, &project::<1>(&source)).unwrap();
    let mut peer = rv.enter(sid, &project::<5>(&source)).unwrap();
    let mut other = if DATA_OWNER != 1 {
        Some(rv.enter(sid, &project::<DATA_OWNER>(&source)).unwrap())
    } else {
        None
    };
    let reader = rv.enter(sid, &project::<2>(&source)).unwrap();
    ready(issuer.send::<Loan<2>>(reader)).unwrap();
    let mut reader = ready(owner.recv::<Loan<2>>()).unwrap();
    let data = rv.enter(sid, &project::<3>(&source)).unwrap();
    ready(issuer.send::<Loan<3>>(data)).unwrap();
    let mut data = if let Some(other) = other.as_mut() {
        ready(other.recv::<Loan<3>>()).unwrap()
    } else {
        ready(owner.recv::<Loan<3>>()).unwrap()
    };

    let [mut independent, mut reader] = reader.par().unwrap();
    let reader_wakes = Arc::new(WakeCount::default());
    let reader_waker = Waker::from(reader_wakes.clone());
    let data_wakes = Arc::new(WakeCount::default());
    let data_waker = Waker::from(data_wakes);
    ready(reader.send::<Read>(&4)).unwrap();
    assert_eq!(actual_read_lane.get(), Some(2));
    let notified = {
        let mut original_receive = pin!(reader.recv::<Reply>());
        assert!(
            original_receive
                .as_mut()
                .poll(&mut Context::from_waker(&reader_waker))
                .is_pending()
        );
        let branch = ready(data.offer()).unwrap();
        assert_eq!(branch.label(), 195);
        assert_eq!(ready(branch.recv::<Read>()).unwrap(), 4);
        ready(data.send::<Reply>(&11)).unwrap();
        // No replacement Future and no manual repoll occurred before this
        // count. The same actor's source prerequisite must wake the read slot.
        let notified = reader_wakes.0.load(Ordering::SeqCst);
        let received = if next_offer {
            let mut original_offer = pin!(data.offer());
            assert!(
                original_offer
                    .as_mut()
                    .poll(&mut Context::from_waker(&data_waker))
                    .is_pending()
            );
            original_receive
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
        } else {
            original_receive
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
        };
        assert!(matches!(received, Poll::Ready(Ok(11))));
        notified
    };
    ready(reader.send::<Close>(&0)).unwrap();
    assert_eq!(ready(data.recv::<Close>()).unwrap(), 0);
    ready(independent.send::<IndependentInput>(&())).unwrap();
    ready(peer.recv::<IndependentInput>()).unwrap();
    ready(peer.send::<IndependentOutput>(&())).unwrap();
    ready(data.recv::<IndependentOutput>()).unwrap();
    assert!(network.queue_is_empty());
    notified
}

#[test]
fn co_resident_read_fragments_are_woken_past_missing_wire_lanes() {
    let counts = [
        run::<1>(false),
        run::<1>(true),
        run::<4>(false),
        run::<4>(true),
    ];
    assert_eq!(counts, [1, 1, 1, 1]);
}
