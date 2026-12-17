#![forbid(long_running_const_eval)]
mod common;

use common::TestTransport;
use core::{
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
use std::cell::RefCell;

type Loan<'r> = g::Msg<30, Endpoint<'r, 6>>;
type Work = g::Msg<31, u32>;
type Reply = g::Msg<32, u32>;
type Closed = g::Msg<33, i32>;
type Quiet = g::Msg<34, ()>;
type SecondReply = g::Msg<35, u32>;

fn source() -> impl Projectable + Copy {
    g::seq(
        g::send::<3, 67, Loan>(),
        g::seq(
            g::route(
                g::seq(g::send::<67, 49, Work>(), g::send::<49, 67, Reply>()),
                g::send::<67, 67, Quiet>(),
            )
            .roll(),
            g::seq(g::send::<67, 49, Closed>(), g::send::<67, 3, Loan>()),
        ),
    )
}

fn ready<T>(future: impl Future<Output = T>) -> T {
    match pin!(future)
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("fixture operation unexpectedly pending"),
    }
}

#[test]
fn ordinary_constructor_accepts_real_return_guarded_absence() {
    let source = source();
    assert_eq!(g::diagnose(&source), None);
    let _controller = project::<67>(&source);
    let _observer = project::<49>(&source);
    let _issuer = project::<3>(&source);
}

fn execute(quiet_before: usize, work_visits: usize, quiet_after: usize, abandon: bool) {
    let source = source();
    let network = TestTransport::new();
    let capture = RefCell::new(Vec::new());
    let observe = |event: tap::TapEvent| capture.borrow_mut().push(event);
    let mut slab = [0; 96 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&observe);
    let sid = SessionId::new(16749 + work_visits as u32);
    let mut issuer = rv.enter(sid, &project::<3>(&source)).unwrap();
    let mut controller = rv.enter(sid, &project::<67>(&source)).unwrap();
    let mut observer = rv.enter(sid, &project::<49>(&source)).unwrap();
    let loan = rv.enter(sid, &project::<6>(&source)).unwrap();
    ready(issuer.send::<Loan>(loan)).unwrap();
    let loan = ready(controller.recv::<Loan>()).unwrap();
    for _ in 0..quiet_before {
        ready(controller.send::<Quiet>(&())).unwrap();
    }
    for visit in 0..work_visits {
        ready(controller.send::<Work>(&(visit as u32))).unwrap();
        let branch = ready(observer.offer_incoming()).unwrap();
        assert_eq!(branch.label(), 31);
        let value = ready(branch.recv::<Work>()).unwrap();
        ready(observer.send::<Reply>(&value)).unwrap();
        assert_eq!(ready(controller.recv::<Reply>()).unwrap(), value);
    }
    for _ in 0..quiet_after {
        ready(controller.send::<Quiet>(&())).unwrap();
    }
    let committed_before = capture
        .borrow()
        .iter()
        .filter(|event| matches!(event.id(), tap::ENDPOINT_SEND | tap::ENDPOINT_RECV))
        .count();
    if abandon {
        let mut abandoned = pin!(observer.offer_incoming());
        assert!(
            abandoned
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
    }
    {
        let mut original = pin!(observer.offer_incoming());
        assert!(
            original
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
        assert_eq!(
            capture
                .borrow()
                .iter()
                .filter(|event| matches!(event.id(), tap::ENDPOINT_SEND | tap::ENDPOINT_RECV))
                .count(),
            committed_before
        );
        ready(controller.send::<Closed>(&971)).unwrap();
        let branch = match original
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(branch)) => branch,
            other => panic!(
                "original passive suffix offer did not resume: {}",
                if other.is_pending() {
                    "pending"
                } else {
                    "error"
                }
            ),
        };
        assert_eq!(branch.label(), 33);
        assert_eq!(ready(branch.recv::<Closed>()).unwrap(), 971);
    }
    ready(controller.send::<Loan>(loan)).unwrap();
    let loan = ready(issuer.recv::<Loan>()).unwrap();
    drop(loan);
    assert!(network.queue_is_empty());
    drop(observer);
    drop(controller);
    drop(issuer);
}

#[test]
fn original_incoming_future_observes_actual_suffix_after_invisible_visits() {
    execute(3, 0, 2, false);
}

#[test]
fn cancelled_empty_offer_then_original_offer_preserve_real_suffix() {
    execute(2, 0, 1, true);
}

#[test]
fn present_visits_and_erased_visits_preserve_old_work_and_actual_suffix() {
    execute(2, 3, 2, false);
}

#[test]
fn independent_parallel_future_does_not_certify_the_missing_arm() {
    let source = g::seq(
        g::send::<3, 67, Loan>(),
        g::seq(
            g::par(
                g::route(
                    g::seq(g::send::<67, 49, Work>(), g::send::<49, 67, Reply>()),
                    g::send::<67, 67, Quiet>(),
                ),
                g::send::<67, 49, Closed>(),
            ),
            g::send::<67, 3, Loan>(),
        ),
    );
    assert!(g::diagnose(&source).is_some());
}

#[test]
fn an_independent_future_sender_does_not_cover_the_old_observer_work() {
    let source = g::seq(
        g::send::<3, 67, Loan>(),
        g::seq(
            g::route(
                g::seq(g::send::<67, 49, Work>(), g::send::<49, 67, Reply>()),
                g::send::<67, 67, Quiet>(),
            ),
            g::seq(g::send::<3, 49, Closed>(), g::send::<67, 3, Loan>()),
        ),
    );
    assert!(g::diagnose(&source).is_some());
}

#[test]
fn a_repeatable_outbound_alias_keeps_the_existing_rejection() {
    let source = g::seq(
        g::send::<3, 67, Loan>(),
        g::seq(
            g::route(
                g::seq(g::send::<67, 49, Work>(), g::send::<49, 67, Reply>()),
                g::send::<67, 67, Quiet>(),
            )
            .roll(),
            g::seq(g::send::<67, 49, Work>(), g::send::<67, 3, Loan>()),
        ),
    );
    assert!(g::diagnose(&source).is_some());
}

#[test]
fn multiple_parallel_real_returns_can_cover_the_observer() {
    let source = g::seq(
        g::send::<3, 67, Loan>(),
        g::seq(
            g::route(
                g::seq(
                    g::send::<67, 49, Work>(),
                    g::par(g::send::<49, 67, Reply>(), g::send::<49, 67, SecondReply>()),
                ),
                g::send::<67, 67, Quiet>(),
            )
            .roll(),
            g::seq(g::send::<67, 49, Closed>(), g::send::<67, 3, Loan>()),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let _observer = project::<49>(&source);
}

#[test]
fn an_old_suffix_does_not_discharge_a_fresh_unfinished_visit() {
    type After = g::Msg<36, u32>;
    let source = g::seq(
        g::send::<3, 67, Loan>(),
        g::seq(
            g::route(
                g::seq(g::send::<67, 49, Work>(), g::send::<49, 67, Reply>()),
                g::send::<67, 67, Quiet>(),
            )
            .roll(),
            g::seq(
                g::send::<67, 49, Closed>(),
                g::seq(g::send::<49, 3, After>(), g::send::<67, 3, Loan>()),
            ),
        ),
    );
    for old_work in [false, true] {
        let network = TestTransport::new();
        let mut slab = [0; 96 * 1024];
        let mut storage = SessionKitStorage::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, network.clone())
            .unwrap();
        let sid = SessionId::new(16800 + u32::from(old_work));
        let mut issuer = rv.enter(sid, &project::<3>(&source)).unwrap();
        let mut controller = rv.enter(sid, &project::<67>(&source)).unwrap();
        let mut observer = rv.enter(sid, &project::<49>(&source)).unwrap();
        let loan = rv.enter(sid, &project::<6>(&source)).unwrap();
        ready(issuer.send::<Loan>(loan)).unwrap();
        let loan = ready(controller.recv::<Loan>()).unwrap();
        ready(controller.send::<Quiet>(&())).unwrap();
        if old_work {
            ready(controller.send::<Work>(&3)).unwrap();
            assert_eq!(
                ready(ready(observer.offer_incoming()).unwrap().recv::<Work>()).unwrap(),
                3
            );
            ready(observer.send::<Reply>(&3)).unwrap();
            assert_eq!(ready(controller.recv::<Reply>()).unwrap(), 3);
        }
        ready(controller.send::<Closed>(&4)).unwrap();
        assert_eq!(
            ready(ready(observer.offer_incoming()).unwrap().recv::<Closed>()).unwrap(),
            4
        );
        // The source's original elastic entry is still usable. The actual
        // fresh receipt starts this observer's current body after the suffix.
        ready(controller.send::<Work>(&5)).unwrap();
        assert_eq!(
            ready(ready(observer.offer_incoming()).unwrap().recv::<Work>()).unwrap(),
            5
        );
        assert!(network.queue_is_empty());
        {
            let mut premature = pin!(observer.send::<After>(&6));
            assert!(
                !matches!(
                    premature
                        .as_mut()
                        .poll(&mut Context::from_waker(Waker::noop())),
                    Poll::Ready(Ok(()))
                ),
                "old_work={old_work}: old suffix skipped the fresh reply"
            );
        }
        assert!(network.queue_is_empty(), "refusal must not publish a frame");
        ready(observer.send::<Reply>(&5)).unwrap();
        assert_eq!(ready(controller.recv::<Reply>()).unwrap(), 5);
        ready(observer.send::<After>(&6)).unwrap();
        assert_eq!(ready(issuer.recv::<After>()).unwrap(), 6);
        ready(controller.send::<Loan>(loan)).unwrap();
        let loan = ready(issuer.recv::<Loan>()).unwrap();
        drop(loan);
        assert!(network.queue_is_empty());
    }
}

#[test]
fn a_real_other_view_suffix_preserves_owned_loan_identity_and_the_original_future() {
    type Controller<'r> = g::Msg<44, Endpoint<'r, 44>>;
    type ClosureView<'r> = g::Msg<45, Endpoint<'r, 45>>;
    type WorkView<'r> = g::Msg<53, Endpoint<'r, 53>>;
    type Stage<'r> = g::Msg<8, Endpoint<'r, 8>>;
    let boot = g::seq(
        g::send::<3, 67, Controller>(),
        g::seq(
            g::send::<3, 49, ClosureView>(),
            g::send::<3, 49, WorkView>(),
        ),
    );
    let work = g::seq(
        g::send::<44, 53, Stage>(),
        g::par(g::send::<53, 44, Stage>(), g::send::<53, 44, Reply>()),
    );
    let returned = g::seq(
        g::send::<67, 49, Controller>(),
        g::seq(
            g::send::<49, 3, Controller>(),
            g::seq(
                g::send::<49, 3, WorkView>(),
                g::send::<49, 3, ClosureView>(),
            ),
        ),
    );
    let source = g::seq(
        boot,
        g::seq(
            g::route(work, g::send::<44, 44, Quiet>()).roll(),
            g::seq(g::send::<44, 45, Closed>(), returned),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    for present in [false, true] {
        let network = TestTransport::new();
        let mut slab = [0; 128 * 1024];
        let mut storage = SessionKitStorage::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, network.clone())
            .unwrap();
        let sid = SessionId::new(16900 + u32::from(present));
        let mut issuer = rv.enter(sid, &project::<3>(&source)).unwrap();
        let mut controller = rv.enter(sid, &project::<67>(&source)).unwrap();
        let mut observer = rv.enter(sid, &project::<49>(&source)).unwrap();
        let controller_view = rv.enter(sid, &project::<44>(&source)).unwrap();
        let closure_view = rv.enter(sid, &project::<45>(&source)).unwrap();
        let work_view = rv.enter(sid, &project::<53>(&source)).unwrap();
        let mut stage = Some(rv.enter(sid, &project::<8>(&source)).unwrap());
        ready(issuer.send::<Controller>(controller_view)).unwrap();
        let mut controller_view = ready(controller.recv::<Controller>()).unwrap();
        ready(issuer.send::<ClosureView>(closure_view)).unwrap();
        let mut closure_view = ready(observer.recv::<ClosureView>()).unwrap();
        ready(issuer.send::<WorkView>(work_view)).unwrap();
        let mut work_view = ready(observer.recv::<WorkView>()).unwrap();
        {
            let mut original = pin!(closure_view.offer_incoming());
            assert!(
                original
                    .as_mut()
                    .poll(&mut Context::from_waker(Waker::noop()))
                    .is_pending()
            );
            ready(controller_view.send::<Quiet>(&())).unwrap();
            if present {
                ready(controller_view.send::<Stage>(stage.take().unwrap())).unwrap();
                let loan =
                    ready(ready(work_view.offer_incoming()).unwrap().recv::<Stage>()).unwrap();
                assert!(
                    original
                        .as_mut()
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_pending()
                );
                {
                    let mut premature = pin!(controller_view.send::<Closed>(&92));
                    assert!(
                        !matches!(
                            premature
                                .as_mut()
                                .poll(&mut Context::from_waker(Waker::noop())),
                            Poll::Ready(Ok(()))
                        ),
                        "suffix before the real Stage return"
                    );
                }
                assert!(network.queue_is_empty());
                ready(work_view.send::<Stage>(loan)).unwrap();
                ready(work_view.send::<Reply>(&91)).unwrap();
                stage = Some(ready(controller_view.recv::<Stage>()).unwrap());
                {
                    let mut premature = pin!(controller_view.send::<Closed>(&92));
                    assert!(
                        !matches!(
                            premature
                                .as_mut()
                                .poll(&mut Context::from_waker(Waker::noop())),
                            Poll::Ready(Ok(()))
                        ),
                        "suffix before the other parallel return receipt"
                    );
                }
                assert!(
                    original
                        .as_mut()
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_pending()
                );
                assert_eq!(ready(controller_view.recv::<Reply>()).unwrap(), 91);
            }
            ready(controller_view.send::<Closed>(&92)).unwrap();
            let branch = match original
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
            {
                Poll::Ready(Ok(branch)) => branch,
                _ => panic!("the original other-view suffix Future did not resume"),
            };
            assert_eq!(branch.label(), 33);
            assert_eq!(ready(branch.recv::<Closed>()).unwrap(), 92);
        }
        ready(controller.send::<Controller>(controller_view)).unwrap();
        let controller_view = ready(observer.recv::<Controller>()).unwrap();
        ready(observer.send::<Controller>(controller_view)).unwrap();
        let controller_view = ready(issuer.recv::<Controller>()).unwrap();
        ready(observer.send::<WorkView>(work_view)).unwrap();
        let work_view = ready(issuer.recv::<WorkView>()).unwrap();
        ready(observer.send::<ClosureView>(closure_view)).unwrap();
        let closure_view = ready(issuer.recv::<ClosureView>()).unwrap();
        drop((controller_view, work_view, closure_view, stage));
        assert!(network.queue_is_empty());
    }
}
