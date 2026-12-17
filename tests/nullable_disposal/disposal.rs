//! Public-call regression candidate for the completed-view custody boundary.
//! Not yet compiled or adopted. Each scheduled operation is polled once;
//! an unexpected Pending fails instead of being hidden by repeated polling.

use super::{
    Context, Endpoint, Future, Poll, SessionId, SessionKitStorage, TestTransport, Waker, g, pin,
    ready,
};

type HeadLoan<'r> = g::Msg<100, Endpoint<'r, 11>>;
type ResourceLoan<'r> = g::Msg<101, Endpoint<'r, 13>>;
type Start = g::Msg<102, u32>;
type Work = g::Msg<103, u32>;
type Reply = g::Msg<104, u32>;
type Receipt = g::Msg<105, u32>;
type Stop = g::Msg<106, u32>;

fn finish_after_returned_resource(discard_completed_resource: bool) {
    let child = g::seq(g::send::<13, 1, Work>(), g::send::<1, 13, Reply>());
    let body = g::seq(
        g::send::<11, 2, Start>(),
        g::seq(
            g::send::<1, 2, ResourceLoan>(),
            g::seq(
                child.roll(),
                g::seq(g::send::<2, 1, ResourceLoan>(), g::send::<2, 1, Receipt>()),
            ),
        ),
    );
    let source = g::seq(
        g::send::<0, 1, HeadLoan>(),
        g::seq(
            g::send::<0, 1, ResourceLoan>(),
            g::seq(
                body.roll().allow_empty(),
                g::seq(g::send::<1, 0, HeadLoan>(), g::send::<1, 3, Stop>()),
            ),
        ),
    );
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rendezvous = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2051);
    let mut issuer = rendezvous.enter(session, &p0).unwrap();
    let mut owner = rendezvous.enter(session, &p1).unwrap();
    let mut foreign = rendezvous.enter(session, &p2).unwrap();
    let mut consumer = rendezvous.enter(session, &p3).unwrap();
    let head = rendezvous.enter(session, &p11).unwrap();
    let resource = rendezvous.enter(session, &p13).unwrap();

    ready(issuer.send::<HeadLoan>(head)).unwrap();
    let mut head = ready(owner.recv::<HeadLoan>()).unwrap();
    ready(issuer.send::<ResourceLoan>(resource)).unwrap();
    let resource = ready(owner.recv::<ResourceLoan>()).unwrap();
    ready(head.send::<Start>(&7)).unwrap();
    assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 7);
    ready(owner.send::<ResourceLoan>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<ResourceLoan>()).unwrap();
    ready(resource.send::<Work>(&8)).unwrap();
    assert_eq!(ready(owner.recv::<Work>()).unwrap(), 8);
    ready(owner.send::<Reply>(&9)).unwrap();
    assert_eq!(ready(resource.recv::<Reply>()).unwrap(), 9);
    ready(foreign.send::<ResourceLoan>(resource)).unwrap();
    let resource = ready(owner.recv::<ResourceLoan>()).unwrap();
    ready(foreign.send::<Receipt>(&10)).unwrap();
    assert_eq!(ready(owner.recv::<Receipt>()).unwrap(), 10);
    ready(owner.send::<HeadLoan>(head)).unwrap();
    let returned_head = ready(issuer.recv::<HeadLoan>()).unwrap();
    let retained = if discard_completed_resource {
        drop(resource);
        None
    } else {
        Some(resource)
    };
    assert!(network.queue_is_empty());
    {
        let mut stop = pin!(owner.send::<Stop>(&11));
        let result = stop.as_mut().poll(&mut Context::from_waker(Waker::noop()));
        assert!(
            matches!(result, Poll::Ready(Ok(()))),
            "the completed foreign child cannot regain the returned resource; discard={discard_completed_resource}, stop={result:?}",
        );
    }
    assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 11);
    assert!(network.queue_is_empty());
    drop(retained);
    drop(returned_head);
}

#[test]
fn nullable_terminal_retained_resource_closes_the_foreign_child() {
    finish_after_returned_resource(false);
}

#[test]
fn nullable_terminal_completed_resource_drop_preserves_progress() {
    finish_after_returned_resource(true);
}
