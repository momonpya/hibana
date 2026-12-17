//! Direct-send application-boundary reproduction of the final-CD publication cut.
//! The separate typed-offer Pending finding remains OPEN in publication_gate.rs.
//! Only the request head changes between the two source variants.
//! No Hibana internals, new repetition scope, or protocol-ready boolean.

use core::{
    cell::{Cell, RefCell},
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use hibana::{
    Endpoint, EndpointError, g,
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::{Projectable, project},
        resolver::ResolverRef,
        tap,
    },
};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use std::task::Wake;
#[path = "../common/mod.rs"]
mod common;
use common::TestTransport;
include!("publication_gate/actual_validation_publication.rs");
include!("publication_gate/joint_tail.rs");

const PUBLICATION_GATE: u16 = 1535;
const CURRENT_A: &[u8] = b"{\"success\":true,\"receipt\":11}";
const CURRENT_B: &[u8] = b"{\"success\":true,\"receipt\":29}";
const FORGED: &[u8] = b"{\"success\":true,\"receipt\":999}";
const REFUSAL: &[u8] = b"{\"success\":false}";
type Loan<'a, const ROLE: u8> = g::Msg<47, Endpoint<'a, ROLE>>;
type Confirm<'a> = g::Msg<43, &'a [u8]>;
type Published<'a> = g::Msg<177, &'a [u8]>;
type PublicationRefused<'a> = g::Msg<178, &'a [u8]>;
type PublicationResult<'a> = g::Msg<141, &'a [u8]>;
type ValidationExit = g::Msg<139, i32>;
type PublicationsClosed = g::Msg<179, i32>;
type CdRequest = g::Msg<163, u32>;
type CdStage<'a> = g::Msg<164, Endpoint<'a, 8>>;
type Permit = g::Msg<81, u32>;
type CdRefused<'a> = g::Msg<183, &'a [u8]>;
type CdReading<'a> = g::Msg<163, &'a [u8]>;

// This source has exactly one direct nullable Roll. The CD transaction is
// the original request; forward; real Stage8 loan; permit; return; reading,
// or the original refusal; reading. Publication is a sibling visit.
fn source(request: impl Projectable) -> impl Projectable {
    let publication = g::seq(
        g::send::<23, 7, Confirm>(),
        g::seq(
            g::route(
                g::seq(g::send::<7, 64, Published>(), g::send::<64, 6, Published>()),
                g::seq(
                    g::send::<7, 64, PublicationRefused>(),
                    g::send::<64, 6, PublicationRefused>(),
                ),
            ),
            g::send::<7, 23, PublicationResult>(),
        ),
    );
    let reading = g::send::<7, 57, CdReading>();
    let cd = g::seq(
        request,
        g::route(
            g::seq(
                g::send::<7, 6, CdRequest>(),
                g::seq(
                    g::send::<6, 7, CdStage>(),
                    g::seq(
                        g::send::<8, 7, Permit>(),
                        g::seq(g::send::<7, 6, Loan<8>>(), reading),
                    ),
                ),
            ),
            g::seq(g::send::<7, 6, CdRefused>(), reading),
        ),
    );
    let body = g::route(publication, cd).roll().allow_empty();
    let publication_close = g::seq(
        g::send::<23, 7, ValidationExit>(),
        g::seq(
            g::send::<7, 64, PublicationsClosed>(),
            g::send::<64, 6, PublicationsClosed>(),
        ),
    );
    // The real later 67->69 Loan6 /69->67 return declarations establish
    // STEP6's initial physical actor67, and thus Stage8's original actor67.
    // Both transfers execute below; no unused ownership witness is invented.
    let stepper_visit = g::seq(g::send::<67, 69, Loan<6>>(), g::send::<69, 67, Loan<6>>());
    g::seq(
        g::send::<28, 67, Loan<7>>(),
        g::seq(
            g::send::<24, 67, Loan<23>>(),
            g::seq(
                g::send::<60, 67, Loan<57>>(),
                g::seq(
                    g::seq(body, g::seq(publication_close, stepper_visit)),
                    g::seq(
                        g::send::<67, 60, Loan<57>>(),
                        g::seq(g::send::<67, 24, Loan<23>>(), g::send::<67, 28, Loan<7>>()),
                    ),
                ),
            ),
        ),
    )
}

fn original_head() -> impl Projectable {
    g::send::<57, 7, CdRequest>()
}
fn gated_head() -> impl Projectable {
    let request = g::send::<57, 7, CdRequest>();
    g::route(request, request).resolve::<PUBLICATION_GATE>()
}

#[derive(Clone, Copy, Debug)]
enum Binding {
    Original,
    PublicationGate,
}
#[derive(Clone, Copy, Debug)]
enum Schedule {
    PublicationContract,
    SuccessfulTraceControl,
}

#[track_caller]
fn ready<T>(future: impl Future<Output = T>) -> T {
    ready_at("scheduled public operation", future)
}

#[track_caller]
fn ready_at<T>(operation: &str, future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("{operation} unexpectedly pending"),
    }
}

fn publication_bytes(state: &Cell<Vec<u8>>) -> Vec<u8> {
    let exact = state.take();
    let copy = exact.clone();
    state.set(exact);
    copy
}

fn is_commit(event: &tap::TapEvent) -> bool {
    matches!(
        event.id(),
        tap::ENDPOINT_SEND | tap::ENDPOINT_RECV | tap::ENDPOINT_SESSION
    )
}

#[track_caller]
fn unavailable(
    future: impl Future<Output = Result<(), EndpointError>>,
    events: &RefCell<Vec<tap::TapEvent>>,
    network: &TestTransport,
) {
    let cut = events.borrow().len();
    let error = ready(future)
        .expect_err("publication contract: an unpublished source must not accept the request");
    assert!(
        error.is_unavailable(),
        "the pre-admission refusal must remain recoverable: {error:?}"
    );
    assert!(network.queue_is_empty());
    let actual = events.borrow();
    let refused = &actual[cut..];
    assert!(refused.iter().any(|event| event.id() == tap::RESOLVER_AUDIT
        && event.arg1() as u16 == PUBLICATION_GATE
        && event.causal_key() == (67 << 8 | 0xfe)));
    assert!(
        !refused.iter().any(|event| is_commit(event)
            || matches!(
                event.id(),
                tap::SEND_POLL | tap::ROUTE_ARM_SELECTION | tap::SCOPE_REENTRY
            )),
        "unavailable must not admit, select, or reset the source: {refused:?}"
    );
}

#[track_caller]
fn unfinished_publication(
    future: impl Future<Output = Result<(), EndpointError>>,
    events: &RefCell<Vec<tap::TapEvent>>,
    network: &TestTransport,
) {
    let cut = events.borrow().len();
    let mut future = pin!(future);
    let mut cx = Context::from_waker(Waker::noop());
    match future.as_mut().poll(&mut cx) {
        Poll::Pending => {}
        Poll::Ready(Err(error)) => assert!(error.is_unavailable(), "{error:?}"),
        Poll::Ready(Ok(())) => {
            panic!("publication bytes alone cannot complete the current original Roll visit")
        }
    }
    assert!(!events.borrow()[cut..].iter().any(is_commit));
    assert!(network.queue_is_empty());
}

#[derive(Debug, PartialEq, Eq)]
struct Trace {
    // Actual endpoint commit actor, API direction and logical view. Source
    // ordinals differ when the deliberate source wrapper duplicates a head.
    commits: Vec<(u16, u16, u8)>,
    received_payloads: Vec<(u8, u8, Vec<u8>)>,
}

fn exercise(
    global: impl Projectable,
    binding: Binding,
    schedule: Schedule,
    cancel_cd_send: bool,
) -> Trace {
    println!(
        "AB_BEGIN binding={binding:?} schedule={schedule:?} extra_actual_cd_cancel={cancel_cd_send}"
    );
    assert_eq!(g::diagnose(&global), None);
    let p28 = project::<28>(&global);
    let p24 = project::<24>(&global);
    let p60 = project::<60>(&global);
    let p67 = project::<67>(&global);
    let p7 = project::<7>(&global);
    let p23 = project::<23>(&global);
    let p57 = project::<57>(&global);
    let p64 = project::<64>(&global);
    let p6 = project::<6>(&global);
    let p8 = project::<8>(&global);
    let p69 = project::<69>(&global);
    let projected = tap::projected(&p67).collect::<Vec<_>>();
    for row in &projected {
        println!(
            "PROJECTED {} {} {} {} {}",
            row.ts(),
            row.id(),
            row.causal_key(),
            row.arg0(),
            row.arg1()
        );
    }
    for (view, expected_actor) in [(6, 67), (8, 67), (7, 28), (23, 24), (57, 60), (64, 64)] {
        let initial = projected
            .iter()
            .find(|row| row.id() == tap::PROJECTED_INITIAL_ACTOR && row.arg0() == view)
            .map(|row| row.arg1())
            .unwrap_or(view);
        assert_eq!(
            initial, expected_actor,
            "actual initial actor for view{view}"
        );
    }
    assert_eq!(
        projected
            .iter()
            .filter(|row| row.id() == tap::PROJECTED_SCOPE
                && row.causal_key() >> 13 == 1
                && row.arg1() & 3 == 0)
            .count(),
        1,
        "exactly one direct original Roll; no child Roll"
    );
    for (from, to, label, resource) in [
        (57, 7, 163, None),
        (6, 7, 164, Some(8)),
        (8, 7, 81, None),
        (7, 6, 47, Some(8)),
    ] {
        let operations = projected
            .iter()
            .filter(|row| {
                row.id() == tap::PROJECTED_SOURCE
                    && row.arg0() >> 24 == from
                    && (row.arg0() >> 16) & 255 == to
                    && row.arg0() & 255 == label
                    && resource.is_none_or(|role| row.causal_key() >> 8 == 1 && row.arg1() == role)
            })
            .collect::<Vec<_>>();
        assert!(
            !operations.is_empty(),
            "source operation{from}->{to}/{label}"
        );
        for operation in operations {
            let actors = projected
                .iter()
                .find(|row| row.id() == tap::PROJECTED_BINDING && row.ts() == operation.ts())
                .expect("immutable source binding");
            assert_eq!(
                (actors.arg0(), actors.arg1()),
                (67, 67),
                "CD body uses the actual physical67->67 binding"
            );
        }
    }
    let actual_published_validation = Cell::new(Vec::new());
    let events = RefCell::new(Vec::new());
    let capture = |event| events.borrow_mut().push(event);
    let network = TestTransport::new();
    let mut slab = vec![0; 256 * 1024];
    let mut storage = Box::new(SessionKitStorage::uninit());
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    if matches!(binding, Binding::PublicationGate) {
        rv.set_resolver(
            &p67,
            ResolverRef::<PUBLICATION_GATE>::decision_state(
                &actual_published_validation,
                actual_validation_publication,
            ),
        )
        .unwrap();
    }
    let sid = SessionId::new(222);
    let mut measurer = rv.enter(sid, &p28).unwrap();
    let mut control_files = rv.enter(sid, &p24).unwrap();
    let mut cd_files = rv.enter(sid, &p60).unwrap();
    let mut owner = rv.enter(sid, &p67).unwrap();
    let metrology = rv.enter(sid, &p7).unwrap();
    let control = rv.enter(sid, &p23).unwrap();
    let cd = rv.enter(sid, &p57).unwrap();
    let mut publisher = rv.enter(sid, &p64).unwrap();
    let mut stepper = rv.enter(sid, &p6).unwrap();
    let mut dose_monitor = rv.enter(sid, &p69).unwrap();
    let mut stage = rv.enter(sid, &p8).unwrap();
    ready(measurer.send::<Loan<7>>(metrology)).unwrap();
    let mut metrology = ready(owner.recv::<Loan<7>>()).unwrap();
    ready(control_files.send::<Loan<23>>(control)).unwrap();
    let mut control = ready(owner.recv::<Loan<23>>()).unwrap();
    ready(cd_files.send::<Loan<57>>(cd)).unwrap();
    let mut cd = ready(owner.recv::<Loan<57>>()).unwrap();
    let mut received_payloads = Vec::new();

    macro_rules! receive_bytes {
        ($endpoint:expr, $message:ty, $view:expr, $label:expr, $expected:expr) => {{
            let actual = ready($endpoint.recv::<$message>()).unwrap().to_vec();
            assert_eq!(actual.as_slice(), $expected);
            received_payloads.push(($view, $label, actual.clone()));
            actual
        }};
    }
    macro_rules! missing_publication {
        () => {{
            if matches!(schedule, Schedule::PublicationContract) {
                for _ in 0..2 {
                    unavailable(cd.send::<CdRequest>(&11), &events, &network);
                    assert!(publication_bytes(&actual_published_validation).is_empty());
                }
            }
        }};
    }
    macro_rules! publication {
        ($supplied:expr, $current:expr, $cancel_send:expr) => {{
            let before = publication_bytes(&actual_published_validation);
            ready(control.send::<Confirm>(&$supplied)).unwrap();
            let supplied = receive_bytes!(metrology, Confirm, 7, 43, $supplied);
            if supplied == $current {
                if $cancel_send {
                    // Existing test transport readiness only. The source has
                    // no new flag and the actual publication cell stays empty.
                    network.pause_send(7);
                    let cut = events.borrow().len();
                    {
                        let supplied_payload = supplied.as_slice();
                        let mut attempt = pin!(metrology.send::<Published>(&supplied_payload));
                        assert!(
                            attempt
                                .as_mut()
                                .poll(&mut Context::from_waker(Waker::noop()))
                                .is_pending()
                        );
                        assert!(network.paused_send_is_waiting(7));
                        assert_eq!(publication_bytes(&actual_published_validation), before);
                        assert!(!events.borrow()[cut..].iter().any(is_commit));
                    }
                    assert!(network.queue_is_empty());
                    network.resume_send();
                }
                ready(metrology.send::<Published>(&supplied.as_slice())).unwrap();
                // The sole production write point: real positive send first.
                actual_published_validation.set(supplied.clone());
                let actual = receive_bytes!(publisher, Published, 64, 177, supplied.as_slice());
                assert_eq!(publication_bytes(&actual_published_validation), actual);
                unfinished_publication(cd.send::<CdRequest>(&11), &events, &network);
                ready(publisher.send::<Published>(&actual.as_slice())).unwrap();
                receive_bytes!(stepper, Published, 6, 177, actual.as_slice());
                unfinished_publication(cd.send::<CdRequest>(&11), &events, &network);
                ready(metrology.send::<PublicationResult>(&supplied.as_slice())).unwrap();
                receive_bytes!(control, PublicationResult, 23, 141, supplied.as_slice());
            } else {
                ready(metrology.send::<PublicationRefused>(&REFUSAL)).unwrap();
                let rejected = receive_bytes!(publisher, PublicationRefused, 64, 178, REFUSAL);
                ready(publisher.send::<PublicationRefused>(&rejected.as_slice())).unwrap();
                receive_bytes!(stepper, PublicationRefused, 6, 178, REFUSAL);
                ready(metrology.send::<PublicationResult>(&REFUSAL)).unwrap();
                receive_bytes!(control, PublicationResult, 23, 141, REFUSAL);
                assert_eq!(publication_bytes(&actual_published_validation), before);
            }
            assert!(network.queue_is_empty());
        }};
    }
    macro_rules! request {
        ($value:expr, $current:expr) => {{
            let bytes_before = publication_bytes(&actual_published_validation);
            let cut = events.borrow().len();
            if cancel_cd_send {
                network.pause_send(57);
                {
                    let mut attempt = pin!(cd.send::<CdRequest>(&$value));
                    assert!(
                        attempt
                            .as_mut()
                            .poll(&mut Context::from_waker(Waker::noop()))
                            .is_pending()
                    );
                    assert!(
                        network.paused_send_is_waiting(57),
                        "the actual CD send must reach its carrier after source admission"
                    );
                }
                assert!(network.queue_is_empty());
                assert!(!events.borrow()[cut..].iter().any(is_commit));
                assert_eq!(
                    publication_bytes(&actual_published_validation),
                    bytes_before
                );
                network.resume_send();
            }
            let request_cut = events.borrow().len();
            ready_at("actual CD file request", cd.send::<CdRequest>(&$value)).unwrap();
            assert_eq!(
                ready_at("actual MET7 request receive", metrology.recv::<CdRequest>()).unwrap(),
                $value
            );
            let actual = events.borrow()[request_cut..]
                .iter()
                .copied()
                .filter(is_commit)
                .collect::<Vec<_>>();
            assert_eq!(actual.len(), 2);
            assert_eq!(actual[0].id(), tap::ENDPOINT_SEND);
            assert_eq!(actual[0].causal_key(), 67 << 8 | 1);
            assert_eq!(actual[0].arg1() >> 24, 57);
            assert_eq!(actual[1].id(), tap::ENDPOINT_RECV);
            assert_eq!(actual[1].causal_key(), 67 << 8 | 2);
            assert_eq!(actual[1].arg1() >> 24, 7);
            received_payloads.push((7, 163, $value.to_be_bytes().to_vec()));
            if bytes_before == $current {
                ready_at("MET7 request forward", metrology.send::<CdRequest>(&$value)).unwrap();
                assert_eq!(
                    ready_at(
                        "STEP6 forwarded request receive",
                        stepper.recv::<CdRequest>()
                    )
                    .unwrap(),
                    $value
                );
                received_payloads.push((6, 163, $value.to_be_bytes().to_vec()));
                let loan_cut = events.borrow().len();
                ready_at("STEP6 actual Stage8 loan", stepper.send::<CdStage>(stage)).unwrap();
                let mut actual_stage = ready_at(
                    "MET7 actual Stage8 loan receive",
                    metrology.recv::<CdStage>(),
                )
                .unwrap();
                ready_at("Stage8 actual permit", actual_stage.send::<Permit>(&$value)).unwrap();
                assert_eq!(
                    ready_at("MET7 actual permit receive", metrology.recv::<Permit>()).unwrap(),
                    $value
                );
                received_payloads.push((7, 81, $value.to_be_bytes().to_vec()));
                ready_at(
                    "MET7 actual Stage8 return",
                    metrology.send::<Loan<8>>(actual_stage),
                )
                .unwrap();
                stage = ready_at(
                    "STEP6 actual Stage8 return receive",
                    stepper.recv::<Loan<8>>(),
                )
                .unwrap();
                let custody = events.borrow()[loan_cut..]
                    .iter()
                    .filter(|event| is_commit(event))
                    .map(|event| (event.id(), event.causal_key(), (event.arg1() >> 24) as u8))
                    .collect::<Vec<_>>();
                assert_eq!(
                    custody,
                    [
                        (tap::ENDPOINT_SEND, 67 << 8 | 1, 6),
                        (tap::ENDPOINT_RECV, 67 << 8 | 2, 7),
                        (tap::ENDPOINT_SEND, 67 << 8 | 1, 8),
                        (tap::ENDPOINT_RECV, 67 << 8 | 2, 7),
                        (tap::ENDPOINT_SEND, 67 << 8 | 1, 7),
                        (tap::ENDPOINT_RECV, 67 << 8 | 2, 6),
                    ],
                    "actual Stage8 loan/permit/return must remain physical67->67"
                );
                ready_at(
                    "MET7 successful reading send",
                    metrology.send::<CdReading>(&$current),
                )
                .unwrap();
                receive_bytes!(cd, CdReading, 57, 163, $current);
            } else {
                // Old genuine bytes admit a request, even when the current
                // business receipt changed. The original response rejects it.
                ready(metrology.send::<CdRefused>(&REFUSAL)).unwrap();
                receive_bytes!(stepper, CdRefused, 6, 183, REFUSAL);
                ready(metrology.send::<CdReading>(&REFUSAL)).unwrap();
                receive_bytes!(cd, CdReading, 57, 163, REFUSAL);
            }
            assert_eq!(
                publication_bytes(&actual_published_validation),
                bytes_before
            );
            assert!(network.queue_is_empty());
        }};
    }

    missing_publication!();
    publication!(FORGED, CURRENT_A, false);
    missing_publication!();
    publication!(CURRENT_A, CURRENT_A, true);
    request!(11u32, CURRENT_A);
    request!(11u32, CURRENT_A);
    request!(29u32, CURRENT_B);
    publication!(FORGED, CURRENT_B, false);
    assert_eq!(publication_bytes(&actual_published_validation), CURRENT_A);
    request!(29u32, CURRENT_B);
    publication!(CURRENT_B, CURRENT_B, false);
    request!(29u32, CURRENT_B);
    request!(29u32, CURRENT_B);

    ready(control.send::<ValidationExit>(&0)).unwrap();
    assert_eq!(ready(metrology.recv::<ValidationExit>()).unwrap(), 0);
    received_payloads.push((7, 139, 0i32.to_be_bytes().to_vec()));
    ready(metrology.send::<PublicationsClosed>(&0)).unwrap();
    assert_eq!(ready(publisher.recv::<PublicationsClosed>()).unwrap(), 0);
    received_payloads.push((64, 179, 0i32.to_be_bytes().to_vec()));
    ready(publisher.send::<PublicationsClosed>(&0)).unwrap();
    assert_eq!(ready(stepper.recv::<PublicationsClosed>()).unwrap(), 0);
    received_payloads.push((6, 179, 0i32.to_be_bytes().to_vec()));
    ready(owner.send::<Loan<6>>(stepper)).unwrap();
    let actual_stepper = ready(dose_monitor.recv::<Loan<6>>()).unwrap();
    ready(dose_monitor.send::<Loan<6>>(actual_stepper)).unwrap();
    let returned_stepper = ready(owner.recv::<Loan<6>>()).unwrap();
    ready(owner.send::<Loan<57>>(cd)).unwrap();
    let returned_cd = ready(cd_files.recv::<Loan<57>>()).unwrap();
    ready(owner.send::<Loan<23>>(control)).unwrap();
    let returned_control = ready(control_files.recv::<Loan<23>>()).unwrap();
    let (sent_metrology, received_metrology) = drive_final_return(
        owner.send::<Loan<7>>(metrology),
        measurer.recv::<Loan<7>>(),
        &events,
        &network,
    );
    sent_metrology.unwrap();
    let returned_metrology = received_metrology.unwrap();
    assert!(network.queue_is_empty());
    drop((
        returned_cd,
        returned_control,
        returned_metrology,
        returned_stepper,
        stage,
    ));
    let commits = events
        .borrow()
        .iter()
        .filter(|event| is_commit(event))
        .map(|event| (event.id(), event.causal_key(), (event.arg1() >> 24) as u8))
        .collect();
    let trace = Trace {
        commits,
        received_payloads,
    };
    println!(
        "AB_COMPLETE binding={binding:?} schedule={schedule:?} extra_actual_cd_cancel={cancel_cd_send} commits={} payloads={} all_original_returns=true",
        trace.commits.len(),
        trace.received_payloads.len()
    );
    trace
}

#[test]
fn main_publication_contract_without_extra_cd_cancellation() {
    let (global, binding) = (source(gated_head()), Binding::PublicationGate);
    let _ = exercise(global, binding, Schedule::PublicationContract, false);
}

#[test]
fn main_no_extra_cd_cancellation_preserves_original_complete_trace() {
    let original = exercise(
        source(original_head()),
        Binding::Original,
        Schedule::SuccessfulTraceControl,
        false,
    );
    let guarded = exercise(
        source(gated_head()),
        Binding::PublicationGate,
        Schedule::SuccessfulTraceControl,
        false,
    );
    assert_eq!(
        guarded, original,
        "source wrapper must preserve real operation and payload order"
    );
}

#[test]
fn extra_cd_cancellation_original_source_complete_trace() {
    let baseline = exercise(
        source(original_head()),
        Binding::Original,
        Schedule::SuccessfulTraceControl,
        false,
    );
    let cancelled = exercise(
        source(original_head()),
        Binding::Original,
        Schedule::SuccessfulTraceControl,
        true,
    );
    assert_eq!(
        cancelled, baseline,
        "only the cancelled carrier attempt differs"
    );
}

#[test]
fn extra_cd_cancellation_gated_source_complete_trace() {
    let baseline = exercise(
        source(original_head()),
        Binding::Original,
        Schedule::SuccessfulTraceControl,
        false,
    );
    let cancelled = exercise(
        source(gated_head()),
        Binding::PublicationGate,
        Schedule::SuccessfulTraceControl,
        true,
    );
    assert_eq!(
        cancelled, baseline,
        "only the cancelled carrier attempt differs"
    );
}
