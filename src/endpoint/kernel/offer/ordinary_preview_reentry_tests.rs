//! Public-Endpoint regression for ordinary transfer after a repeated choice.
//! The selected route history remains committed when the next preview is read.

use core::{
    future::Future,
    task::{Context, Poll, Waker},
};

use crate::{
    Endpoint, g,
    runtime::{SessionKitStorage, ids::SessionId, program::project},
    test_support::transport::TestTransport,
};

fn ready<F: Future>(future: F) -> F::Output {
    let mut future = core::pin::pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("the completed source prefix must enable this operation"),
    }
}

fn pending<F: Future>(future: F) {
    let mut future = core::pin::pin!(future);
    assert!(
        future
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
            .is_pending()
    );
}

fn completed_choice_transfer(arms: &[bool], cancel_preview: bool) {
    type LeftWork = g::Msg<10, u8>;
    type LeftDone = g::Msg<11, u8>;
    type RightWork = g::Msg<12, u8>;
    type RightDone = g::Msg<13, u8>;
    type Loan<'r> = g::Msg<47, Endpoint<'r, 3>>;
    let global = g::seq(
        g::route(
            g::seq(g::send::<3, 2, LeftWork>(), g::send::<2, 3, LeftDone>()),
            g::seq(g::send::<3, 2, RightWork>(), g::send::<2, 3, RightDone>()),
        )
        .roll(),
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
    let sid = SessionId::new(1991);
    let mut owner = rv0.enter(sid, &p0).unwrap();
    let mut receiver = rv1.enter(sid, &p1).unwrap();
    let mut peer = rv2.enter(sid, &p2).unwrap();
    let mut resource = rv0.enter(sid, &p3).unwrap();

    // No positive visit has completed; an ordinary preview grants no transfer.
    pending(owner.offer());
    assert!(network.queue_is_empty());
    for (visit, &right) in arms.iter().enumerate() {
        let payload = u8::try_from(visit).unwrap();
        if right {
            ready(resource.send::<RightWork>(&payload)).unwrap();
            assert_eq!(ready(peer.recv::<RightWork>()).unwrap(), payload);
        } else {
            ready(resource.send::<LeftWork>(&payload)).unwrap();
            assert_eq!(ready(peer.recv::<LeftWork>()).unwrap(), payload);
        }
        // A selected but unfinished visit cannot be replaced by old history.
        pending(owner.offer());
        assert!(network.queue_is_empty());
        if right {
            ready(peer.send::<RightDone>(&payload)).unwrap();
            assert_eq!(ready(resource.recv::<RightDone>()).unwrap(), payload);
        } else {
            ready(peer.send::<LeftDone>(&payload)).unwrap();
            assert_eq!(ready(resource.recv::<LeftDone>()).unwrap(), payload);
        }
    }
    assert!(!arms.is_empty());
    assert!(network.queue_is_empty());
    if cancel_preview {
        let preview = ready(owner.offer()).expect("completed repeated choice permits preview");
        assert_eq!(preview.label(), 47);
        assert!(network.queue_is_empty());
        drop(preview);
    }
    let preview = ready(owner.offer()).expect("completed repeated choice permits preview");
    assert_eq!(preview.label(), 47);
    assert!(
        network.queue_is_empty(),
        "a preview must not transmit the resource"
    );
    ready(preview.send::<Loan>(resource)).unwrap();
    let _resource = ready(receiver.recv::<Loan>()).unwrap();
    assert!(network.queue_is_empty());
}

#[test]
fn ordinary_transfer_preview_preserves_completed_left_choice() {
    completed_choice_transfer(&[false], false);
}

#[test]
fn ordinary_transfer_preview_preserves_completed_right_choice() {
    completed_choice_transfer(&[true], false);
}

#[test]
fn ordinary_transfer_preview_preserves_repeated_choice_and_cancellation() {
    completed_choice_transfer(&[false, true, false], true);
    completed_choice_transfer(&[true, false, true], true);
}
