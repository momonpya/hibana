//! Real affine receipts, retained roll heads and recoverable wire refusal.
//! The source uses the same physical67/49 and logical6/8/53/69/40 custody shape
//! as the complete application's E followed by A.
mod common;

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

type Loan<'a, const ROLE: u8> = g::Msg<47, Endpoint<'a, ROLE>>;
// Distinguish the fixture's final handback from its bare repeated A loan head.
// The exact application-shaped Loan47 final handback is also checked by native03.
type FinalReturn<'a, const ROLE: u8> = g::Msg<48, Endpoint<'a, ROLE>>;
type Failed = g::Msg<78, u32>;
type Passed = g::Msg<77, u32>;
type Request = g::Msg<75, u32>;
type Complete = g::Msg<240, u32>;
type Align = g::Msg<101, u32>;
type Independent = g::Msg<121, u32>;
type OtherClosed = g::Msg<122, u32>;

fn failed_tail() -> impl Projectable + Copy {
    g::seq(
        g::send::<69, 8, Request>(),
        g::seq(g::send::<8, 40, Request>(), g::send::<40, 8, Complete>()),
    )
}

fn with_body<R: Projectable, A: Projectable>(repeated: R, alignment: A) -> impl Projectable + Copy {
    let boot = g::seq(
        g::send::<11, 67, Loan<6>>(),
        g::seq(
            g::send::<11, 67, Loan<69>>(),
            g::seq(g::send::<11, 49, Loan<53>>(), g::send::<37, 49, Loan<40>>()),
        ),
    );
    let exposure = g::seq(
        g::send::<6, 53, Loan<8>>(),
        g::seq(
            repeated,
            g::seq(g::send::<8, 6, Passed>(), g::send::<53, 6, Loan<8>>()),
        ),
    );
    g::seq(
        boot,
        g::seq(
            exposure,
            g::seq(alignment, g::send::<67, 11, FinalReturn<6>>()),
        ),
    )
}

fn with_alignment<A: Projectable>(alignment: A) -> impl Projectable + Copy {
    with_body(
        g::seq(g::send::<8, 6, Failed>(), failed_tail()).roll(),
        alignment,
    )
}

fn alignment_tail() -> impl Projectable + Copy {
    g::seq(
        g::send::<67, 53, Loan<8>>(),
        g::seq(
            g::send::<8, 53, Align>(),
            g::seq(g::send::<53, 67, Loan<8>>(), g::send::<53, 67, Loan<6>>()),
        ),
    )
}

fn ordinary_source() -> impl Projectable + Copy {
    with_alignment(g::seq(g::send::<67, 53, Loan<6>>(), alignment_tail()))
}

fn repeated_source() -> impl Projectable + Copy {
    with_alignment(g::seq(g::send::<67, 53, Loan<6>>(), alignment_tail()).roll())
}

fn return_first_source() -> impl Projectable + Copy {
    with_alignment(g::seq(
        g::send::<67, 53, Loan<6>>(),
        g::seq(
            g::send::<67, 53, Loan<8>>(),
            g::seq(
                g::send::<8, 53, Align>(),
                g::seq(g::send::<53, 67, Loan<6>>(), g::send::<53, 67, Loan<8>>()),
            ),
        ),
    ))
}

fn ready<T>(label: &str, future: impl Future<Output = T>) -> T {
    match pin!(future)
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("unexpected pending: {label}"),
    }
}

fn accepted_sends(capture: &RefCell<Vec<tap::TapEvent>>) -> usize {
    capture
        .borrow()
        .iter()
        .filter(|event| event.id() == tap::ENDPOINT_SEND)
        .count()
}

fn exercise<S: Projectable>(
    source: S,
    cycles: usize,
    held_peer: bool,
    return_first: bool,
    drop_peer: bool,
) {
    assert_eq!(g::diagnose(&source), None);
    let network = common::TestTransport::new();
    let capture = RefCell::new(Vec::new());
    let observe = |event: tap::TapEvent| capture.borrow_mut().push(event);
    let mut slab = [0; 128 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&observe);
    let sid = SessionId::new(
        10700
            + cycles as u32
            + u32::from(held_peer) * 10
            + u32::from(return_first) * 100
            + u32::from(drop_peer) * 1000,
    );
    let mut issuer = rv.enter(sid, &project::<11>(&source)).unwrap();
    let mut sensor_owner = rv.enter(sid, &project::<37>(&source)).unwrap();
    let mut owner = rv.enter(sid, &project::<67>(&source)).unwrap();
    let mut observer = rv.enter(sid, &project::<49>(&source)).unwrap();
    let initial_stepper = rv.enter(sid, &project::<6>(&source)).unwrap();
    let initial_file = rv.enter(sid, &project::<69>(&source)).unwrap();
    let initial_dose = rv.enter(sid, &project::<53>(&source)).unwrap();
    let initial_sensor = rv.enter(sid, &project::<40>(&source)).unwrap();
    let initial_stage = rv.enter(sid, &project::<8>(&source)).unwrap();
    ready("boot6 send", issuer.send::<Loan<6>>(initial_stepper)).unwrap();
    let mut stepper = ready("boot6 recv", owner.recv::<Loan<6>>()).unwrap();
    ready("boot69 send", issuer.send::<Loan<69>>(initial_file)).unwrap();
    let mut file = ready("boot69 recv", owner.recv::<Loan<69>>()).unwrap();
    ready("boot53 send", issuer.send::<Loan<53>>(initial_dose)).unwrap();
    let mut dose = ready("boot53 recv", observer.recv::<Loan<53>>()).unwrap();
    ready("boot40 send", sensor_owner.send::<Loan<40>>(initial_sensor)).unwrap();
    let mut sensor = ready("boot40 recv", observer.recv::<Loan<40>>()).unwrap();
    ready("E8 send", stepper.send::<Loan<8>>(initial_stage)).unwrap();
    let mut stage = ready("E8 recv", dose.recv::<Loan<8>>()).unwrap();

    ready("old failure send", stage.send::<Failed>(&1)).unwrap();
    let (old_header, payload) = network.queued_frame(6);
    assert_eq!(payload, 1u32.to_be_bytes());
    assert_eq!(
        ready("old failure recv", stepper.recv::<Failed>()).unwrap(),
        1
    );
    ready("dose request send", file.send::<Request>(&2)).unwrap();
    assert_eq!(
        ready("dose request recv", stage.recv::<Request>()).unwrap(),
        2
    );
    ready("sensor request send", stage.send::<Request>(&3)).unwrap();
    assert_eq!(
        ready("sensor request recv", sensor.recv::<Request>()).unwrap(),
        3
    );
    ready("dose complete send", sensor.send::<Complete>(&4)).unwrap();
    assert_eq!(
        ready("dose complete recv", stage.recv::<Complete>()).unwrap(),
        4
    );
    ready("E passed send", stage.send::<Passed>(&5)).unwrap();
    assert_eq!(ready("E passed recv", stepper.recv::<Passed>()).unwrap(), 5);
    ready("E8 real return send", dose.send::<Loan<8>>(stage)).unwrap();
    let mut stage = ready("E8 real return recv", stepper.recv::<Loan<8>>()).unwrap();

    for cycle in 0..cycles {
        ready("A6 send", owner.send::<Loan<6>>(stepper)).unwrap();
        let mut a_stepper = ready("A6 recv", dose.recv::<Loan<6>>()).unwrap();
        ready("A8 send", owner.send::<Loan<8>>(stage)).unwrap();
        let mut a_stage = ready("A8 recv", dose.recv::<Loan<8>>()).unwrap();
        assert!(network.queue_is_empty());
        let before = accepted_sends(&capture);
        let result = if held_peer {
            let mut borrowed = a_stage.borrow(&mut a_stepper);
            ready(
                "unavailable old Dose with held peer",
                borrowed.send::<Failed>(&99),
            )
        } else {
            ready("unavailable old Dose", a_stage.send::<Failed>(&99))
        };
        let error =
            result.expect_err("a locally held foreign receiver cannot accept the old origin");
        assert!(error.is_unavailable(), "{error:?}");
        assert_eq!(accepted_sends(&capture), before);
        assert!(network.queue_is_empty());
        println!("CUSTODY_CUT cycle={cycle} held={held_peer} old_frame_count=0 unavailable=true");

        if drop_peer {
            drop(a_stepper);
            let error = ready("after required peer drop", a_stage.send::<Failed>(&100))
                .expect_err("drop cannot restore publication");
            assert!(
                !error.is_unavailable(),
                "fault must remain terminal: {error:?}"
            );
            assert_eq!(accepted_sends(&capture), before);
            assert!(network.queue_is_empty());
            let second = ready("alignment after peer drop", a_stage.send::<Align>(&100));
            assert!(second.is_err());
            assert_eq!(accepted_sends(&capture), before);
            println!("PENDING_RETURN_DROP publication=false terminal=true");
            return;
        }

        ready("A align send after refusal", a_stage.send::<Align>(&10)).unwrap();
        assert_eq!(ready("A align recv", dose.recv::<Align>()).unwrap(), 10);
        if return_first {
            ready("A6 accepted return", dose.send::<Loan<6>>(a_stepper)).unwrap();
            // The real return has been accepted, but its owner has not received
            // the affine view yet. An ordinary wire origin may queue now.
            ready(
                "old failure after accepted return",
                a_stage.send::<Failed>(&101),
            )
            .unwrap();
            let (header, payload) = network.queued_frame(6);
            assert_eq!(header, old_header);
            assert_eq!(payload, 101u32.to_be_bytes());
            stepper = ready("A6 return receipt", owner.recv::<Loan<6>>()).unwrap();
            assert_eq!(
                ready("returned old failure receipt", stepper.recv::<Failed>()).unwrap(),
                101
            );
            ready("returned dose request send", file.send::<Request>(&102)).unwrap();
            assert_eq!(
                ready("returned dose request recv", a_stage.recv::<Request>()).unwrap(),
                102
            );
            ready(
                "returned sensor request send",
                a_stage.send::<Request>(&103),
            )
            .unwrap();
            assert_eq!(
                ready("returned sensor request recv", sensor.recv::<Request>()).unwrap(),
                103
            );
            ready("returned dose complete send", sensor.send::<Complete>(&104)).unwrap();
            assert_eq!(
                ready("returned dose complete recv", a_stage.recv::<Complete>()).unwrap(),
                104
            );
            ready("A8 return send", dose.send::<Loan<8>>(a_stage)).unwrap();
            stage = ready("A8 return recv", owner.recv::<Loan<8>>()).unwrap();
            println!("AFTER_ACCEPTED_RETURN old_source_frame=true before_owner_receipt=true");
        } else {
            ready("A8 return send", dose.send::<Loan<8>>(a_stage)).unwrap();
            stage = ready("A8 return recv", owner.recv::<Loan<8>>()).unwrap();
            ready("A6 return send", dose.send::<Loan<6>>(a_stepper)).unwrap();
            stepper = ready("A6 return recv", owner.recv::<Loan<6>>()).unwrap();
        }
        assert!(network.queue_is_empty());
    }
    ready("final6 return send", owner.send::<FinalReturn<6>>(stepper)).unwrap();
    let _returned_stepper = ready("final6 return recv", issuer.recv::<FinalReturn<6>>()).unwrap();
    assert!(network.queue_is_empty());
    drop(stage);
}

#[test]
fn direct_foreign_receiver_refusal_preserves_the_real_alignment_and_returns() {
    exercise(ordinary_source(), 1, false, false, false);
}

#[test]
fn a_held_peer_does_not_bypass_the_current_foreign_receiver_header() {
    exercise(ordinary_source(), 1, true, false, false);
}

#[test]
fn a_previous_return_does_not_discharge_a_fresh_received_occurrence() {
    exercise(repeated_source(), 2, true, false, false);
}

#[test]
fn a_return_before_g_return_is_outside_the_proven_nested_certificate() {
    // Old unadopted candidate03 accepted this wider order. The cuts03 proof
    // requires receive R, receive G, return G, return R; retain the fallback
    // and decline here instead of importing an unproved completion premise.
    assert!(matches!(g::diagnose(&return_first_source()), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn dropping_the_required_return_payload_remains_terminal() {
    exercise(ordinary_source(), 1, false, false, true);
}

#[test]
fn early_carrier_restoration_cannot_cover_the_receiver_transit_gap() {
    let alignment = g::seq(
        g::send::<67, 53, Loan<8>>(),
        g::seq(
            g::send::<67, 53, Loan<6>>(),
            g::seq(
                g::send::<8, 53, Align>(),
                g::seq(g::send::<53, 67, Loan<8>>(), g::send::<53, 67, Loan<6>>()),
            ),
        ),
    );
    let source = with_alignment(alignment);
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn an_unselected_third_holder_cannot_be_assumed_to_be_the_original_owner() {
    let return_via_third = g::seq(
        g::send::<53, 70, Loan<6>>(),
        g::seq(g::send::<70, 53, Loan<6>>(), g::send::<53, 67, Loan<6>>()),
    );
    let alignment = g::seq(
        g::send::<67, 53, Loan<6>>(),
        g::seq(
            g::send::<67, 53, Loan<8>>(),
            g::seq(
                g::send::<8, 53, Align>(),
                g::seq(
                    g::send::<53, 67, Loan<8>>(),
                    g::seq(
                        g::route(g::send::<53, 67, Loan<6>>(), return_via_third).resolve::<210>(),
                        g::send::<53, 70, OtherClosed>(),
                    ),
                ),
            ),
        ),
    );
    let source = with_alignment(alignment);
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn another_origin_by_the_same_actor_cannot_use_an_event_local_certificate() {
    let repeated = g::par(
        g::seq(g::send::<8, 6, Failed>(), failed_tail()),
        g::send::<53, 69, Independent>(),
    )
    .roll();
    let source = with_body(
        repeated,
        g::seq(g::send::<67, 53, Loan<6>>(), alignment_tail()),
    );
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn an_unselected_unclassified_g_restoration_is_not_omitted() {
    type Left = g::Msg<123, u32>;
    type Right = g::Msg<124, u32>;
    let normal = g::seq(g::send::<67, 53, Loan<6>>(), alignment_tail());
    // This extra real G receipt has no enclosing R receipt. It is present in
    // an alternate raw arm and must not disappear from a first-return scan.
    let extra = g::seq(g::send::<67, 53, Loan<8>>(), g::send::<53, 67, Loan<8>>());
    let alignment = g::route(
        g::seq(g::send::<67, 53, Left>(), normal),
        g::seq(g::send::<67, 53, Right>(), g::seq(extra, normal)),
    )
    .resolve::<211>();
    let source = with_alignment(alignment);
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn two_g_groups_cannot_count_the_same_r_boundaries_twice() {
    let g_round = g::seq(g::send::<67, 53, Loan<8>>(), g::send::<53, 67, Loan<8>>());
    let alignment = g::seq(
        g::send::<67, 53, Loan<6>>(),
        g::seq(g_round, g::seq(g_round, g::send::<53, 67, Loan<6>>())),
    );
    let source = with_alignment(alignment);
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn g_return_through_a_third_holder_does_not_count_as_direct_return() {
    let alignment = g::seq(
        g::send::<67, 53, Loan<6>>(),
        g::seq(
            g::send::<67, 53, Loan<8>>(),
            g::seq(
                g::send::<53, 70, Loan<8>>(),
                g::seq(g::send::<70, 67, Loan<8>>(), g::send::<53, 67, Loan<6>>()),
            ),
        ),
    );
    let source = with_alignment(alignment);
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn an_inner_g_roll_cannot_reset_its_unrolled_r_receipt() {
    let g_round = g::seq(g::send::<67, 53, Loan<8>>(), g::send::<53, 67, Loan<8>>()).roll();
    let alignment = g::seq(
        g::send::<67, 53, Loan<6>>(),
        g::seq(g_round, g::send::<53, 67, Loan<6>>()),
    );
    let source = with_alignment(alignment);
    assert!(matches!(g::diagnose(&source), Some(error)
        if error.problem == g::ProjectionProblem::ReentryResourceKnowledge));
}

#[test]
fn complete_groups_in_both_raw_arms_keep_the_positive_certificate() {
    type Left = g::Msg<123, u32>;
    type Right = g::Msg<124, u32>;
    let normal = g::seq(g::send::<67, 53, Loan<6>>(), alignment_tail());
    let alignment = g::route(
        g::seq(g::send::<67, 53, Left>(), normal),
        g::seq(g::send::<67, 53, Right>(), normal),
    )
    .resolve::<211>();
    assert_eq!(g::diagnose(&with_alignment(alignment)), None);
}
