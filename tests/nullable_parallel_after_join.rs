//! Public regressions for nullable prefixes before a later parallel borrow.
//! All progress is produced by actual public Endpoint operations.

use core::{
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use hibana::{
    g,
    runtime::{SessionKitStorage, ids::SessionId, program::project},
};

mod common;
use common::TestTransport;

fn ready<F: Future>(name: &str, future: F) -> F::Output {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("{name}: the actual scheduled public operation is pending"),
    }
}

fn request_cycle_then_join_and_parallel_returns(visit: bool) {
    type Work = g::Msg<70, u32>;
    type Ack = g::Msg<71, u32>;
    type Ready = g::Msg<72, u32>;
    type Joined = g::Msg<73, u32>;
    type LeftReturn = g::Msg<74, u32>;
    type RightReturn = g::Msg<75, u32>;

    let source = g::seq(
        g::par(
            g::seq(g::send::<0, 1, Work>(), g::send::<1, 0, Ack>())
                .roll()
                .allow_empty(),
            g::send::<2, 0, Ready>(),
        ),
        g::seq(
            g::send::<2, 0, Joined>(),
            g::par(
                g::send::<0, 1, LeftReturn>(),
                g::send::<0, 2, RightReturn>(),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(if visit { 2711 } else { 2710 });
    let mut owner = rv.enter(session, &p0).unwrap();
    let mut peer = rv.enter(session, &p1).unwrap();
    let mut finalizer = rv.enter(session, &p2).unwrap();

    if visit {
        ready("owner Work send", owner.send::<Work>(&7)).unwrap();
        assert_eq!(ready("peer Work recv", peer.recv::<Work>()).unwrap(), 7);
        ready("peer Ack send", peer.send::<Ack>(&11)).unwrap();
        assert_eq!(ready("owner Ack recv", owner.recv::<Ack>()).unwrap(), 11);
    }
    ready("finalizer Ready send", finalizer.send::<Ready>(&13)).unwrap();
    assert_eq!(
        ready("owner Ready recv", owner.recv::<Ready>()).unwrap(),
        13
    );
    ready("finalizer Joined send", finalizer.send::<Joined>(&19)).unwrap();
    assert_eq!(
        ready("owner Joined recv", owner.recv::<Joined>()).unwrap(),
        19
    );
    assert!(network.queue_is_empty());

    let before = rv.tap().checkpoint().expect("small observed prefix");
    let [mut left, mut right] = owner.par().unwrap_or_else(|error| {
        panic!("post-join return split after actual_visit={visit}: {error:?}")
    });
    assert_eq!(rv.tap().checkpoint(), Some(before));
    assert!(network.queue_is_empty());

    ready("left return send", left.send::<LeftReturn>(&17)).unwrap();
    ready("right return send", right.send::<RightReturn>(&29)).unwrap();
    assert_eq!(
        ready("peer left return recv", peer.recv::<LeftReturn>()).unwrap(),
        17
    );
    assert_eq!(
        ready(
            "finalizer right return recv",
            finalizer.recv::<RightReturn>()
        )
        .unwrap(),
        29
    );
    drop((left, right));
    assert!(network.queue_is_empty());
    println!(
        "NULLABLE_PAR_PROBE actual_visits={} returned_left=17 returned_right=29 queue_empty=true",
        usize::from(visit)
    );
}

#[test]
fn zero_visit_request_cycle_then_join_and_parallel_returns() {
    request_cycle_then_join_and_parallel_returns(false);
}

#[test]
fn one_completed_request_cycle_then_join_and_parallel_returns() {
    request_cycle_then_join_and_parallel_returns(true);
}

#[test]
fn guard_mandatory_body_is_required_before_later_parallel_fragment() {
    type Work = g::Msg<70, u32>;
    type Ack = g::Msg<71, u32>;
    type Joined = g::Msg<73, u32>;
    type LeftReturn = g::Msg<74, u32>;
    type RightReturn = g::Msg<75, u32>;
    let source = g::seq(
        g::seq(g::send::<0, 1, Work>(), g::send::<1, 0, Ack>()).roll(),
        g::seq(
            g::send::<2, 0, Joined>(),
            g::par(
                g::send::<0, 1, LeftReturn>(),
                g::send::<0, 2, RightReturn>(),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2720);
    let mut owner = rv.enter(session, &p0).unwrap();
    let mut peer = rv.enter(session, &p1).unwrap();
    let mut finalizer = rv.enter(session, &p2).unwrap();
    let before = rv.tap().checkpoint().unwrap();
    assert!(
        owner.par::<2>().is_err(),
        "the minimum-one body is still required"
    );
    assert_eq!(rv.tap().checkpoint(), Some(before));
    ready("mandatory Work send", owner.send::<Work>(&7)).unwrap();
    assert_eq!(
        ready("mandatory Work recv", peer.recv::<Work>()).unwrap(),
        7
    );
    ready("mandatory Ack send", peer.send::<Ack>(&11)).unwrap();
    assert_eq!(
        ready("mandatory Ack recv", owner.recv::<Ack>()).unwrap(),
        11
    );
    ready("mandatory Joined send", finalizer.send::<Joined>(&19)).unwrap();
    assert_eq!(
        ready("mandatory Joined recv", owner.recv::<Joined>()).unwrap(),
        19
    );
    let [mut left, mut right] = owner.par().unwrap();
    ready("mandatory left return", left.send::<LeftReturn>(&17)).unwrap();
    ready("mandatory right return", right.send::<RightReturn>(&29)).unwrap();
    assert_eq!(
        ready("mandatory left recv", peer.recv::<LeftReturn>()).unwrap(),
        17
    );
    assert_eq!(
        ready("mandatory right recv", finalizer.recv::<RightReturn>()).unwrap(),
        29
    );
    drop((left, right));
    assert!(network.queue_is_empty());
}

#[test]
fn guard_partial_optional_invocation_cannot_become_zero() {
    type Work = g::Msg<70, u32>;
    type Ack = g::Msg<71, u32>;
    type Joined = g::Msg<73, u32>;
    type LeftReturn = g::Msg<74, u32>;
    type RightReturn = g::Msg<75, u32>;
    let source = g::seq(
        g::seq(g::send::<0, 1, Work>(), g::send::<1, 0, Ack>())
            .roll()
            .allow_empty(),
        g::seq(
            g::send::<2, 0, Joined>(),
            g::par(
                g::send::<0, 1, LeftReturn>(),
                g::send::<0, 2, RightReturn>(),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2721);
    let mut owner = rv.enter(session, &p0).unwrap();
    let mut peer = rv.enter(session, &p1).unwrap();
    let mut finalizer = rv.enter(session, &p2).unwrap();
    ready("partial Work send", owner.send::<Work>(&7)).unwrap();
    assert_eq!(ready("partial Work recv", peer.recv::<Work>()).unwrap(), 7);
    assert!(network.queue_is_empty());
    let before = rv.tap().checkpoint().unwrap();
    assert!(
        owner.par::<2>().is_err(),
        "Work has really run but Ack has not"
    );
    assert_eq!(rv.tap().checkpoint(), Some(before));
    ready("partial Ack send", peer.send::<Ack>(&11)).unwrap();
    assert_eq!(ready("partial Ack recv", owner.recv::<Ack>()).unwrap(), 11);
    ready("partial Joined send", finalizer.send::<Joined>(&19)).unwrap();
    assert_eq!(
        ready("partial Joined recv", owner.recv::<Joined>()).unwrap(),
        19
    );
    let [mut left, mut right] = owner.par().unwrap();
    ready("partial left return", left.send::<LeftReturn>(&17)).unwrap();
    ready("partial right return", right.send::<RightReturn>(&29)).unwrap();
    assert_eq!(
        ready("partial left recv", peer.recv::<LeftReturn>()).unwrap(),
        17
    );
    assert_eq!(
        ready("partial right recv", finalizer.recv::<RightReturn>()).unwrap(),
        29
    );
    drop((left, right));
    assert!(network.queue_is_empty());
}

#[test]
fn guard_accepted_remote_message_prevents_a_zero_prefix() {
    type Work = g::Msg<70, u32>;
    type Ack = g::Msg<71, u32>;
    type Joined = g::Msg<73, u32>;
    type LeftReturn = g::Msg<74, u32>;
    type RightReturn = g::Msg<75, u32>;
    let source = g::seq(
        g::seq(g::send::<1, 0, Work>(), g::send::<0, 1, Ack>())
            .roll()
            .allow_empty(),
        g::seq(
            g::send::<2, 0, Joined>(),
            g::par(
                g::send::<0, 1, LeftReturn>(),
                g::send::<0, 2, RightReturn>(),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2722);
    let mut owner = rv.enter(session, &p0).unwrap();
    let mut peer = rv.enter(session, &p1).unwrap();
    let mut finalizer = rv.enter(session, &p2).unwrap();
    ready("remote accepted Work send", peer.send::<Work>(&7)).unwrap();
    assert!(
        !network.queue_is_empty(),
        "the actual accepted frame is still pending receipt"
    );
    let before = rv.tap().checkpoint().unwrap();
    assert!(
        owner.par::<2>().is_err(),
        "local quietness cannot erase a remote accepted Work"
    );
    assert_eq!(rv.tap().checkpoint(), Some(before));
    assert!(!network.queue_is_empty());
    assert_eq!(ready("remote Work recv", owner.recv::<Work>()).unwrap(), 7);
    ready("remote Ack send", owner.send::<Ack>(&11)).unwrap();
    assert_eq!(ready("remote Ack recv", peer.recv::<Ack>()).unwrap(), 11);
    ready("remote Joined send", finalizer.send::<Joined>(&19)).unwrap();
    assert_eq!(
        ready("remote Joined recv", owner.recv::<Joined>()).unwrap(),
        19
    );
    let [mut left, mut right] = owner.par().unwrap();
    ready("remote left return", left.send::<LeftReturn>(&17)).unwrap();
    ready("remote right return", right.send::<RightReturn>(&29)).unwrap();
    assert_eq!(
        ready("remote left recv", peer.recv::<LeftReturn>()).unwrap(),
        17
    );
    assert_eq!(
        ready("remote right recv", finalizer.recv::<RightReturn>()).unwrap(),
        29
    );
    drop((left, right));
    assert!(network.queue_is_empty());
}

#[test]
fn guard_independent_optional_sibling_stays_in_the_parallel_frontier() {
    type Work = g::Msg<70, u32>;
    type Ack = g::Msg<71, u32>;
    type LeftReturn = g::Msg<74, u32>;
    type RightReturn = g::Msg<75, u32>;
    let source = g::par(
        g::seq(g::send::<0, 1, Work>(), g::send::<1, 0, Ack>())
            .roll()
            .allow_empty(),
        g::par(
            g::send::<0, 2, LeftReturn>(),
            g::send::<0, 3, RightReturn>(),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let p3 = project::<3>(&source);
    let network = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2723);
    let mut owner = rv.enter(session, &p0).unwrap();
    let mut peer = rv.enter(session, &p1).unwrap();
    let mut left_peer = rv.enter(session, &p2).unwrap();
    let mut right_peer = rv.enter(session, &p3).unwrap();
    let before = rv.tap().checkpoint().unwrap();
    assert!(
        owner.par::<2>().is_err(),
        "the independent optional sibling is the third fragment"
    );
    assert_eq!(rv.tap().checkpoint(), Some(before));
    let [mut optional, mut left, mut right] = owner.par().unwrap();
    ready("sibling Work send", optional.send::<Work>(&7)).unwrap();
    assert_eq!(ready("sibling Work recv", peer.recv::<Work>()).unwrap(), 7);
    ready("sibling Ack send", peer.send::<Ack>(&11)).unwrap();
    assert_eq!(
        ready("sibling Ack recv", optional.recv::<Ack>()).unwrap(),
        11
    );
    ready("sibling left return", left.send::<LeftReturn>(&17)).unwrap();
    ready("sibling right return", right.send::<RightReturn>(&29)).unwrap();
    assert_eq!(
        ready("sibling left recv", left_peer.recv::<LeftReturn>()).unwrap(),
        17
    );
    assert_eq!(
        ready("sibling right recv", right_peer.recv::<RightReturn>()).unwrap(),
        29
    );
    drop((optional, left, right));
    assert!(network.queue_is_empty());
}
