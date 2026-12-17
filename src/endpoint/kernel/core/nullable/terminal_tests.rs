//! Terminal qualification uses real head returns, wire acceptance and owner
//! receipts. Old parent completion cannot stand in for a fresh nested visit.

use super::{
    Context, Endpoint, Future, Poll, SessionId, SessionKitStorage, TestTransport, Waker, event, g,
    kernel, park_accepted, pin, publish_accepted, ready,
};

type HeadLoan<'r> = g::Msg<80, Endpoint<'r, 11>>;
type SinkLoan<'r> = g::Msg<81, Endpoint<'r, 12>>;
type Start = g::Msg<82, u32>;
type Work = g::Msg<83, u32>;
type Receipt = g::Msg<84, u32>;
type Stop = g::Msg<85, u32>;
type Trial = g::Msg<86, u32>;
type TrialResult = g::Msg<87, u32>;

type TerminalSteps<Body> = g::Seq<
    g::Send<0, 1, HeadLoan<'static>>,
    g::Seq<
        g::Send<0, 1, SinkLoan<'static>>,
        g::Seq<
            g::Roll<Body, 0>,
            g::Seq<
                g::Send<1, 0, HeadLoan<'static>>,
                g::Seq<g::Send<1, 4, Stop>, g::Send<1, 0, SinkLoan<'static>>>,
            >,
        >,
    >,
>;
type SimpleBody =
    g::Seq<g::Send<11, 2, Start>, g::Seq<g::Send<2, 3, Work>, g::Send<3, 12, Receipt>>>;
type AcknowledgedBody = g::Seq<
    g::Send<11, 2, Start>,
    g::Seq<
        g::Roll<g::Seq<g::Send<12, 2, Trial>, g::Send<2, 12, TrialResult>>>,
        g::Seq<g::Send<2, 3, Work>, g::Send<3, 12, Receipt>>,
    >,
>;
type OutsideSinkBody = g::Seq<
    g::Send<11, 2, Start>,
    g::Seq<g::Roll<g::Seq<g::Send<12, 2, Trial>, g::Send<2, 3, Work>>>, g::Send<3, 12, Receipt>>,
>;

struct TerminalFixture<'r> {
    issuer: Endpoint<'r, 0>,
    owner: Endpoint<'r, 1>,
    peer: Endpoint<'r, 2>,
    worker: Endpoint<'r, 3>,
    consumer: Endpoint<'r, 4>,
    head: Endpoint<'r, 11>,
    sink: Endpoint<'r, 12>,
}

fn with_terminal<Body: g::ProgramShape>(
    run: impl for<'r> FnOnce(TerminalFixture<'r>, &TestTransport),
) {
    with_terminal_observed::<Body>(None, |fixture, network, _| run(fixture, network));
}

fn with_terminal_observed<Body: g::ProgramShape>(
    case: Option<&str>,
    run: impl for<'r> FnOnce(TerminalFixture<'r>, &TestTransport, &dyn Fn(&str)),
) {
    let source = g::Program::<TerminalSteps<Body>>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let projection: std::vec::Vec<_> = crate::runtime::tap::projected(&p1).collect();
    let records = core::cell::Cell::new(std::vec::Vec::<crate::runtime::tap::TapEvent>::new());
    let observe = |event| {
        let mut actual = records.take();
        actual.push(event);
        records.set(actual);
    };
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    if case.is_some() {
        rv.observe(&observe);
    }
    let session_number = if case.is_some() { 1730 } else { 1712 };
    let capture = |name: &str| {
        let Some(case) = case else { return };
        let checkpoint = rv.tap().checkpoint().expect("actual original producer");
        let actual = records.take();
        super::later::save_terminal_prefix(
            &projection,
            &actual,
            checkpoint,
            session_number,
            case,
            name,
        );
        records.set(actual);
    };
    let session = SessionId::new(session_number);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let peer = rv.enter(session, &p2).unwrap();
    let worker = rv.enter(session, &p3).unwrap();
    let consumer = rv.enter(session, &p4).unwrap();
    let head = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    ready(issuer.send::<HeadLoan>(head)).unwrap();
    let head = ready(owner.recv::<HeadLoan>()).unwrap();
    ready(issuer.send::<SinkLoan>(sink)).unwrap();
    let sink = ready(owner.recv::<SinkLoan>()).unwrap();
    assert!(network.queue_is_empty());
    run(
        TerminalFixture {
            issuer,
            owner,
            peer,
            worker,
            consumer,
            head,
            sink,
        },
        &network,
        &capture,
    );
}

fn finish_sink<'r>(
    issuer: &mut Endpoint<'r, 0>,
    owner: &mut Endpoint<'r, 1>,
    sink: Endpoint<'r, 12>,
) {
    ready(owner.send::<SinkLoan>(sink)).unwrap();
    let _returned = ready(issuer.recv::<SinkLoan>()).unwrap();
}

#[test]
fn nullable_terminal_real_head_return_does_not_complete_the_remote_suffix() {
    with_terminal::<SimpleBody>(
        |TerminalFixture {
             mut issuer,
             mut owner,
             mut peer,
             mut worker,
             mut consumer,
             mut head,
             mut sink,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(head.send::<Start>(&1)).unwrap();
            assert_eq!(ready(peer.recv::<Start>()).unwrap(), 1);
            ready(owner.send::<HeadLoan>(head)).unwrap();
            let _retired = ready(issuer.recv::<HeadLoan>()).unwrap();
            {
                let mut stop = pin!(owner.send::<Stop>(&9));
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                assert!(network.queue_is_empty());
                ready(peer.send::<Work>(&2)).unwrap();
                assert_eq!(ready(worker.recv::<Work>()).unwrap(), 2);
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                ready(worker.send::<Receipt>(&3)).unwrap();
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "a queued suffix is not its receipt"
                );
                let incoming = ready(sink.offer_incoming()).unwrap();
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "a staged frame is not a committed receipt"
                );
                assert_eq!(ready(incoming.recv::<Receipt>()).unwrap(), 3);
                assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
            }
            assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
            finish_sink(&mut issuer, &mut owner, sink);
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_terminal_zero_keeps_an_empty_listener_idle_and_retires_the_real_head() {
    with_terminal::<SimpleBody>(
        |TerminalFixture {
             mut issuer,
             mut owner,
             peer: _,
             worker: _,
             mut consumer,
             head,
             mut sink,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            let mut retired = {
                let mut idle = pin!(sink.offer_incoming());
                assert!(idle.as_mut().poll(&mut cx).is_pending());
                ready(owner.send::<HeadLoan>(head)).unwrap();
                let retired = ready(issuer.recv::<HeadLoan>()).unwrap();
                ready(owner.send::<Stop>(&9)).unwrap();
                assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
                assert!(idle.as_mut().poll(&mut cx).is_pending());
                retired
            };
            finish_sink(&mut issuer, &mut owner, sink);
            assert!(network.queue_is_empty());
            // Intentionally attempting an operation under a foreign physical
            // binding may fault the session. Check it only after the complete
            // lawful zero schedule, never demand later progress on a fault.
            let mut forbidden = pin!(retired.send::<Start>(&99));
            assert!(!matches!(
                forbidden.as_mut().poll(&mut cx),
                Poll::Ready(Ok(()))
            ));
            assert!(
                network.queue_is_empty(),
                "retired original head must emit no frame"
            );
        },
    );
}

#[test]
fn nullable_terminal_allows_current_inner_retries_then_refuses_a_new_closed_visit() {
    with_terminal::<AcknowledgedBody>(
        |TerminalFixture {
             mut issuer,
             mut owner,
             mut peer,
             mut worker,
             mut consumer,
             mut head,
             mut sink,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(head.send::<Start>(&1)).unwrap();
            assert_eq!(ready(peer.recv::<Start>()).unwrap(), 1);
            ready(owner.send::<HeadLoan>(head)).unwrap();
            let _retired = ready(issuer.recv::<HeadLoan>()).unwrap();
            for value in [2, 3] {
                ready(sink.send::<Trial>(&value)).unwrap();
                assert_eq!(ready(peer.recv::<Trial>()).unwrap(), value);
                ready(peer.send::<TrialResult>(&value)).unwrap();
                assert_eq!(ready(sink.recv::<TrialResult>()).unwrap(), value);
            }
            {
                let mut stop = pin!(owner.send::<Stop>(&9));
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                ready(peer.send::<Work>(&4)).unwrap();
                assert_eq!(ready(worker.recv::<Work>()).unwrap(), 4);
                ready(worker.send::<Receipt>(&5)).unwrap();
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 5);
                assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
            }
            assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
            {
                let mut forbidden = pin!(sink.send::<Trial>(&99));
                assert!(!matches!(
                    forbidden.as_mut().poll(&mut cx),
                    Poll::Ready(Ok(()))
                ));
                assert!(
                    network.queue_is_empty(),
                    "inner input remains held, but its drained ancestor is retired"
                );
            }
            finish_sink(&mut issuer, &mut owner, sink);
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_terminal_unpublished_inner_reset_cannot_use_the_old_outer_sink() {
    with_terminal_observed::<AcknowledgedBody>(
        Some("terminal-current-tail"),
        |TerminalFixture {
             mut issuer,
             mut owner,
             mut peer,
             mut worker,
             mut consumer,
             mut head,
             mut sink,
         },
         network,
         capture| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(head.send::<Start>(&1)).unwrap();
            assert_eq!(ready(peer.recv::<Start>()).unwrap(), 1);
            ready(sink.send::<Trial>(&2)).unwrap();
            assert_eq!(ready(peer.recv::<Trial>()).unwrap(), 2);
            ready(peer.send::<TrialResult>(&3)).unwrap();
            assert_eq!(ready(sink.recv::<TrialResult>()).unwrap(), 3);
            ready(peer.send::<Work>(&4)).unwrap();
            assert_eq!(ready(worker.recv::<Work>()).unwrap(), 4);
            ready(worker.send::<Receipt>(&5)).unwrap();
            assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 5);
            capture("00-original-body-including-outer-receipt-complete");
            network.pause_send(12);
            {
                let mut second = pin!(sink.send::<Trial>(&6));
                assert!(second.as_mut().poll(&mut cx).is_pending());
                assert!(network.paused_send_is_waiting(12));
                network.resume_send();
                park_accepted(&owner, 12);
                capture("01-current-trial-accepted-unpublished");
                kernel(&owner, 1, |kernel| {
                    let (index, meta) = (0..kernel.progress.cursor.local_steps_len())
                        .filter_map(|row| {
                            kernel
                                .progress
                                .cursor
                                .try_send_meta_at(row)
                                .map(|meta| (row, meta))
                        })
                        .find(|(_, meta)| meta.label == 80)
                        .expect("actual head return source row");
                    assert!(
                        kernel
                            .admit_send_event(index, meta.into(), &mut |scope, _| {
                                kernel.selected_arm_for_scope(scope)
                            })
                            .is_err(),
                        "the same accepted plan has not published its child reset"
                    );
                });
                publish_accepted(&owner, 12);
            }
            capture("02-current-trial-published");
            kernel(&owner, 1, |kernel| {
                let old_outer = event(kernel, 3, 12, 84);
                let current_result = event(kernel, 2, 12, 87);
                assert!(kernel.nullable_source_row_done(
                    old_outer,
                    crate::global::role_program::RoleLocalDirection::Recv,
                ));
                assert!(!kernel.nullable_source_row_done(
                    current_result,
                    crate::global::role_program::RoleLocalDirection::Recv,
                ));
            });
            // The original resumption word requires the current Result for
            // this outgoing tail, even when HeadLoan and the child are placed
            // Alongside. HeadLoan's payload being unused by the child does
            // not remove that source-progress obligation (head-word02).
            {
                let mut returning = pin!(owner.send::<HeadLoan>(head));
                assert!(returning.as_mut().poll(&mut cx).is_pending());
                capture("03-original-head-return-pending");
                assert_eq!(ready(peer.recv::<Trial>()).unwrap(), 6);
                capture("04-current-trial-received");
                ready(peer.send::<TrialResult>(&7)).unwrap();
                capture("05-current-result-queued");
                assert!(returning.as_mut().poll(&mut cx).is_pending());
                capture("06-same-head-return-pending-queued-result");
                let result = ready(sink.offer_incoming()).unwrap();
                assert_eq!(result.label(), 87);
                capture("07-current-result-staged");
                assert!(returning.as_mut().poll(&mut cx).is_pending());
                capture("08-same-head-return-pending-staged-result");
                assert_eq!(ready(result.recv::<TrialResult>()).unwrap(), 7);
                capture("09-current-result-received");
                assert!(matches!(
                    returning.as_mut().poll(&mut cx),
                    Poll::Ready(Ok(()))
                ));
                capture("10-same-head-return-sent");
            }
            let _retired = ready(issuer.recv::<HeadLoan>()).unwrap();
            capture("11-actual-head-return-received");
            {
                let mut stop = pin!(owner.send::<Stop>(&9));
                assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
                capture("12-terminal-stop-sent");
            }
            assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
            capture("13-terminal-stop-received");
            finish_sink(&mut issuer, &mut owner, sink);
            assert!(network.queue_is_empty());
            capture("14-all-real-transfers-received");
        },
    );
}

#[test]
fn nullable_terminal_refuses_an_old_outside_sink_for_a_fresh_remote_child_suffix() {
    with_terminal::<OutsideSinkBody>(
        |TerminalFixture {
             mut issuer,
             mut owner,
             mut peer,
             mut worker,
             consumer: _,
             mut head,
             mut sink,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(head.send::<Start>(&1)).unwrap();
            assert_eq!(ready(peer.recv::<Start>()).unwrap(), 1);
            ready(sink.send::<Trial>(&2)).unwrap();
            assert_eq!(ready(peer.recv::<Trial>()).unwrap(), 2);
            ready(peer.send::<Work>(&3)).unwrap();
            assert_eq!(ready(worker.recv::<Work>()).unwrap(), 3);
            ready(worker.send::<Receipt>(&4)).unwrap();
            assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 4);
            ready(sink.send::<Trial>(&5)).unwrap();
            kernel(&owner, 1, |kernel| {
                let receipt = event(kernel, 3, 12, 84);
                assert!(
                    kernel.nullable_source_row_done(receipt, super::RoleLocalDirection::Recv),
                    "the old outside-parent sink remains complete after the actual child reset"
                );
            });
            ready(owner.send::<HeadLoan>(head)).unwrap();
            let _retired = ready(issuer.recv::<HeadLoan>()).unwrap();
            let mut stop = pin!(owner.send::<Stop>(&9));
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "retained parent sink cannot certify a new child's pending receive"
            );
            assert_eq!(ready(peer.recv::<Trial>()).unwrap(), 5);
            ready(peer.send::<Work>(&6)).unwrap();
            assert_eq!(ready(worker.recv::<Work>()).unwrap(), 6);
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "this conservative subset has no current inner receipt at the owner"
            );
            assert!(network.queue_is_empty());
            // Intentional negative prefix: no synthetic reply or completion credit
            // is inserted merely to make this unsupported terminal cut pass.
        },
    );
}
// The foreign-child carrier return is the general shape used by Dose8.
#[test]
fn nullable_terminal_foreign_child_requires_the_actual_carrier_return_and_sink() {
    type ResourceLoan<'r> = g::Msg<88, Endpoint<'r, 13>>;
    type ForeignBody = g::Seq<
        g::Send<11, 3, Start>,
        g::Seq<
            g::Send<12, 3, ResourceLoan<'static>>,
            g::Seq<
                g::Roll<g::Seq<g::Send<13, 12, Trial>, g::Send<12, 13, TrialResult>>>,
                g::Seq<g::Send<3, 12, ResourceLoan<'static>>, g::Send<3, 12, Receipt>>,
            >,
        >,
    >;
    type ForeignSteps = g::Seq<
        g::Send<0, 1, HeadLoan<'static>>,
        g::Seq<
            g::Send<0, 1, SinkLoan<'static>>,
            g::Seq<
                g::Roll<ForeignBody, 0>,
                g::Seq<
                    g::Send<1, 0, HeadLoan<'static>>,
                    g::Seq<
                        g::Send<1, 4, Stop>,
                        g::Seq<
                            g::Send<1, 0, ResourceLoan<'static>>,
                            g::Send<1, 0, SinkLoan<'static>>,
                        >,
                    >,
                >,
            >,
        >,
    >;
    let source = g::Program::<ForeignSteps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(1713);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut foreign = rv.enter(session, &p3).unwrap();
    let mut consumer = rv.enter(session, &p4).unwrap();
    let head = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    let resource = rv.enter(session, &p13).unwrap();
    ready(issuer.send::<HeadLoan>(head)).unwrap();
    let mut head = ready(owner.recv::<HeadLoan>()).unwrap();
    ready(issuer.send::<SinkLoan>(sink)).unwrap();
    let mut sink = ready(owner.recv::<SinkLoan>()).unwrap();
    ready(head.send::<Start>(&1)).unwrap();
    assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 1);
    ready(sink.send::<ResourceLoan>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<ResourceLoan>()).unwrap();
    ready(resource.send::<Trial>(&2)).unwrap();
    assert_eq!(ready(sink.recv::<Trial>()).unwrap(), 2);
    ready(sink.send::<TrialResult>(&3)).unwrap();
    assert_eq!(ready(resource.recv::<TrialResult>()).unwrap(), 3);
    ready(owner.send::<HeadLoan>(head)).unwrap();
    let _retired = ready(issuer.recv::<HeadLoan>()).unwrap();
    let mut cx = Context::from_waker(Waker::noop());
    let returned;
    {
        let mut stop = pin!(owner.send::<Stop>(&9));
        assert!(stop.as_mut().poll(&mut cx).is_pending());
        ready(foreign.send::<ResourceLoan>(resource)).unwrap();
        assert!(
            stop.as_mut().poll(&mut cx).is_pending(),
            "a queued carrier is not local custody"
        );
        returned = ready(sink.recv::<ResourceLoan>()).unwrap();
        assert!(
            stop.as_mut().poll(&mut cx).is_pending(),
            "real carrier return does not replace the remote suffix receipt"
        );
        ready(foreign.send::<Receipt>(&4)).unwrap();
        assert!(stop.as_mut().poll(&mut cx).is_pending());
        assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 4);
        assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
    }
    assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
    ready(owner.send::<ResourceLoan>(returned)).unwrap();
    let _returned = ready(issuer.recv::<ResourceLoan>()).unwrap();
    finish_sink(&mut issuer, &mut owner, sink);
    assert!(network.queue_is_empty());
}
