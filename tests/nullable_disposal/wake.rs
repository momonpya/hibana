//! Public wake-sensitive completed-disposal regression.
//! The two positive children use the same foreign carrier in two nullable
//! bodies. All actual child work completes, but the second body's original
//! restoration remains in the first body's future catalogue while that
//! carrier is still owned. Genuine completed disposal removes that authority.

use super::{
    Context, Endpoint, Future, Poll, SessionId, SessionKitStorage, TestTransport, Waker, g, pin,
    ready,
};
use std::{
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    task::Wake,
};

type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
type Start = g::Msg<100, u32>;
type Work = g::Msg<101, u32>;
type Reply = g::Msg<102, u32>;
type Receipt = g::Msg<103, u32>;
type LaterStart = g::Msg<110, u32>;
type LaterWork = g::Msg<111, u32>;
type LaterReply = g::Msg<112, u32>;
type LaterReceipt = g::Msg<113, u32>;
type Stop = g::Msg<120, u32>;

#[derive(Default)]
struct WakeCount(AtomicUsize);

impl Wake for WakeCount {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn completed_disposal_wakes_the_same_parked_terminal_send() {
    let first = g::seq(
        g::send::<11, 2, Start>(),
        g::seq(
            g::send::<1, 2, Loan<13>>(),
            g::seq(
                g::seq(g::send::<13, 1, Work>(), g::send::<1, 13, Reply>()).roll(),
                g::seq(g::send::<2, 1, Loan<13>>(), g::send::<2, 1, Receipt>()),
            ),
        ),
    );
    let later = g::seq(
        g::send::<15, 2, LaterStart>(),
        g::seq(
            g::send::<1, 2, Loan<13>>(),
            g::seq(
                g::seq(
                    g::send::<13, 1, LaterWork>(),
                    g::send::<1, 13, LaterReply>(),
                )
                .roll(),
                g::seq(g::send::<2, 1, Loan<13>>(), g::send::<2, 1, LaterReceipt>()),
            ),
        ),
    );
    let source = g::seq(
        g::send::<0, 1, Loan<11>>(),
        g::seq(
            g::send::<0, 1, Loan<15>>(),
            g::seq(
                g::send::<0, 1, Loan<13>>(),
                g::seq(
                    first.roll().allow_empty(),
                    g::seq(
                        later.roll().allow_empty(),
                        g::seq(
                            g::send::<1, 0, Loan<11>>(),
                            g::seq(g::send::<1, 0, Loan<15>>(), g::send::<1, 3, Stop>()),
                        ),
                    ),
                ),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let p15 = crate::runtime::program::project::<15>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rendezvous = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2061);
    let mut issuer = rendezvous.enter(session, &p0).unwrap();
    let mut owner = rendezvous.enter(session, &p1).unwrap();
    let mut foreign = rendezvous.enter(session, &p2).unwrap();
    let mut consumer = rendezvous.enter(session, &p3).unwrap();
    let head = rendezvous.enter(session, &p11).unwrap();
    let later_head = rendezvous.enter(session, &p15).unwrap();
    let resource = rendezvous.enter(session, &p13).unwrap();

    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let mut head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<15>>(later_head)).unwrap();
    let mut later_head = ready(owner.recv::<Loan<15>>()).unwrap();
    ready(issuer.send::<Loan<13>>(resource)).unwrap();
    let resource = ready(owner.recv::<Loan<13>>()).unwrap();

    ready(head.send::<Start>(&1)).unwrap();
    assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 1);
    ready(owner.send::<Loan<13>>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    ready(resource.send::<Work>(&2)).unwrap();
    assert_eq!(ready(owner.recv::<Work>()).unwrap(), 2);
    ready(owner.send::<Reply>(&3)).unwrap();
    assert_eq!(ready(resource.recv::<Reply>()).unwrap(), 3);
    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    let resource = ready(owner.recv::<Loan<13>>()).unwrap();
    ready(foreign.send::<Receipt>(&4)).unwrap();
    assert_eq!(ready(owner.recv::<Receipt>()).unwrap(), 4);

    // Complete the later actual visit before retiring either outer head.
    // Its foreign positive child deliberately prevents the separate
    // owner-rooted leaf optimization from proving future non-restoration.
    ready(later_head.send::<LaterStart>(&5)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 5);
    ready(owner.send::<Loan<13>>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    ready(resource.send::<LaterWork>(&6)).unwrap();
    assert_eq!(ready(owner.recv::<LaterWork>()).unwrap(), 6);
    ready(owner.send::<LaterReply>(&7)).unwrap();
    assert_eq!(ready(resource.recv::<LaterReply>()).unwrap(), 7);
    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    let resource = ready(owner.recv::<Loan<13>>()).unwrap();
    ready(foreign.send::<LaterReceipt>(&8)).unwrap();
    assert_eq!(ready(owner.recv::<LaterReceipt>()).unwrap(), 8);

    ready(owner.send::<Loan<11>>(head)).unwrap();
    let returned_head = ready(issuer.recv::<Loan<11>>()).unwrap();
    ready(owner.send::<Loan<15>>(later_head)).unwrap();
    let returned_later_head = ready(issuer.recv::<Loan<15>>()).unwrap();
    assert!(network.queue_is_empty());

    let wakes = Arc::new(WakeCount::default());
    let waker = Waker::from(wakes.clone());
    {
        let mut stop = pin!(owner.send::<Stop>(&9));
        assert!(
            stop.as_mut()
                .poll(&mut Context::from_waker(&waker))
                .is_pending(),
            "the retained carrier's future restoration must leave this exact Stop parked",
        );
        assert_eq!(
            wakes.0.load(Ordering::SeqCst),
            0,
            "an unchanged Pending operation must not wake itself",
        );
        assert!(network.queue_is_empty(), "the parked Stop was not accepted");

        drop(resource);
        assert!(
            wakes.0.load(Ordering::SeqCst) > 0,
            "completed disposal must notify the already-registered waiter",
        );
        let result = stop.as_mut().poll(&mut Context::from_waker(&waker));
        assert!(
            matches!(result, Poll::Ready(Ok(()))),
            "one poll after the real wake must finish without a Drop fault: {result:?}",
        );
    }
    assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
    assert!(network.queue_is_empty());
    drop(returned_later_head);
    drop(returned_head);
}
