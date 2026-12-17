//! Real retained-child operations; no synthetic source progress.
use super::*;
use crate::{
    endpoint::kernel::core::{CommitEventRow, CommitRow, OperationKernel},
    global::role_program::RoleLocalDirection,
    runtime::tap::{self, TapEvent},
};
use core::cell::Cell;
use std::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Complete,
    OutgoingBeforeReceipt,
    ReturnBeforeReceipt,
    UnpublishedChild,
}

fn sends(records: &Cell<Vec<TapEvent>>) -> usize {
    let actual = records.take();
    let result = actual
        .iter()
        .filter(|row| row.id() == tap::ENDPOINT_SEND)
        .count();
    records.set(actual);
    result
}

/// Build a read-only query from the actual local image. This is never used to
/// commit a row or replace the real public future's admission.
fn outgoing_row_at(
    kernel: &OperationKernel<'_, '_, TestTransport>,
    source: usize,
) -> CommitEventRow {
    let cursor = &kernel.progress.cursor;
    let (index, meta) = (0..cursor.local_steps_len())
        .filter_map(|index| cursor.try_send_meta_at(index).map(|meta| (index, meta)))
        .find(|(_, meta)| meta.eff_index.dense_ordinal() == source)
        .expect("one actual local outgoing source row");
    let step = (0..cursor.local_steps_len())
        .find_map(|step| {
            cursor
                .relocatable_resident_lane_step_at_index(step, meta.lane as usize)
                .ok()
                .filter(|&step| cursor.node_index_for_relocatable_step(step) == Some(index))
        })
        .expect("same actual row and lane");
    CommitEventRow::new(
        meta.eff_index,
        meta.label,
        meta.origin,
        CommitRow::from_send_meta(meta),
        step,
    )
}

fn outgoing_row(kernel: &OperationKernel<'_, '_, TestTransport>, label: u8) -> CommitEventRow {
    let cursor = &kernel.progress.cursor;
    let source = (0..cursor.local_steps_len())
        .filter_map(|index| cursor.try_send_meta_at(index))
        .find(|meta| meta.label == label)
        .expect("one actual local outgoing source row")
        .eff_index
        .dense_ordinal();
    outgoing_row_at(kernel, source)
}

fn outgoing_ready(foreign: &Endpoint<'_, 3>, expect_ready: bool) {
    super::super::kernel(foreign, 3, |kernel| {
        let original = super::super::event(kernel, 13, 12, 101);
        let child = kernel
            .context
            .program
            .source_roll_containing(original, original + 1)
            .unwrap();
        let body = kernel
            .context
            .program
            .source_roll_parents(child)
            .next()
            .unwrap();
        let checked = kernel.nullable_retained_outgoing(body, outgoing_row(kernel, 113));
        assert_eq!(
            checked.is_ok(),
            expect_ready,
            "current-child outgoing query: {checked:?}"
        );
    });
}

/// Separate the actual D-return row's current-child requirement from ordinary
/// source predecessors such as the still-unsent D LaterReply. This read-only
/// query does not claim that the public return is otherwise enabled.
fn return_child_ready(foreign: &Endpoint<'_, 3>, expect_ready: bool) {
    super::super::kernel(foreign, 3, |kernel| {
        let program = &kernel.context.program;
        let head = super::super::event(kernel, 15, 3, 110);
        let later = program.source_roll_containing(head, head + 1).unwrap();
        let (first, _, stop) = program.source_scope_bounds(later).unwrap();
        let returned = (first..stop)
            .find(|&source| {
                let atom = program.event_atom_at(source);
                atom.from == 3
                    && atom.to == 12
                    && atom.payload == crate::eff::EventPayload::Endpoint(13)
            })
            .expect("the actual D return, not the earlier B return with the same label");
        let trial = super::super::event(kernel, 13, 12, 101);
        let child = program.source_roll_containing(trial, trial + 1).unwrap();
        let body = program.source_roll_parents(child).next().unwrap();
        let checked = kernel.nullable_retained_outgoing(body, outgoing_row_at(kernel, returned));
        assert_eq!(
            checked.is_ok(),
            expect_ready,
            "actual D return current-child query: {checked:?}"
        );
    });
}

type OtherTrial = g::Msg<121, u32>;
type OtherReply = g::Msg<122, u32>;
type ChoiceChild = g::Route<
    g::Seq<g::Send<13, 12, Trial>, g::Send<12, 13, TrialReply>>,
    g::Seq<g::Send<13, 12, OtherTrial>, g::Send<12, 13, OtherReply>>,
>;
type ChoiceCommon = g::Seq<
    g::Send<11, 3, Start>,
    g::Seq<
        g::Send<12, 3, Loan<'static, 13>>,
        g::Seq<
            g::Roll<ChoiceChild>,
            g::Seq<g::Send<3, 12, Loan<'static, 13>>, g::Send<3, 12, Receipt>>,
        >,
    >,
>;
type ChoiceSteps =
    g::Seq<Bootstrap, g::Seq<g::Roll<ChoiceCommon, 0>, g::Seq<g::Roll<Later, 0>, Returns>>>;

// Only source and real message types vary. All custody comes from the same
// explicit Endpoint sends/receives; Case chooses a test schedule, not a kernel
// operation or source branch. Typed source messages select the route normally.
macro_rules! actual_schedule {
    ($source:ty, $trial:ty, $reply:ty, $case:expr, $session:expr, $name:expr, $fresh_route:expr) => {{
        let case = $case;
        let source = g::Program::<$source>::new();
        assert_eq!(g::diagnose(&source), None);
        let p0 = crate::runtime::program::project::<0>(&source);
        let p1 = crate::runtime::program::project::<1>(&source);
        let p3 = crate::runtime::program::project::<3>(&source);
        let p4 = crate::runtime::program::project::<4>(&source);
        let p11 = crate::runtime::program::project::<11>(&source);
        let p12 = crate::runtime::program::project::<12>(&source);
        let p13 = crate::runtime::program::project::<13>(&source);
        let p15 = crate::runtime::program::project::<15>(&source);
        let projection: Vec<_> = tap::projected(&p1).collect();
        let records = Cell::new(Vec::<TapEvent>::new());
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
        rv.observe(&observe);
        let capture = |name: &str| {
            let checkpoint = rv.tap().checkpoint().expect("actual producer");
            let actual = records.take();
            super::save_later_prefix(
                &projection,
                &actual,
                checkpoint,
                $session,
                $name,
                name,
                None,
            );
            records.set(actual);
        };
        let session = SessionId::new($session);
        let mut issuer = rv.enter(session, &p0).unwrap();
        let mut owner = rv.enter(session, &p1).unwrap();
        let mut foreign = rv.enter(session, &p3).unwrap();
        let mut consumer = rv.enter(session, &p4).unwrap();
        let head = rv.enter(session, &p11).unwrap();
        let sink = rv.enter(session, &p12).unwrap();
        let resource = rv.enter(session, &p13).unwrap();
        let later = rv.enter(session, &p15).unwrap();
        ready(issuer.send::<Loan<11>>(head)).unwrap();
        let mut head = ready(owner.recv::<Loan<11>>()).unwrap();
        ready(issuer.send::<Loan<12>>(sink)).unwrap();
        let mut sink = ready(owner.recv::<Loan<12>>()).unwrap();
        ready(issuer.send::<Loan<15>>(later)).unwrap();
        let mut later = ready(owner.recv::<Loan<15>>()).unwrap();
        ready(head.send::<Start>(&1)).unwrap();
        assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 1);
        ready(sink.send::<Loan<13>>(resource)).unwrap();
        let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
        ready(resource.send::<Trial>(&2)).unwrap();
        assert_eq!(ready(sink.recv::<Trial>()).unwrap(), 2);
        ready(sink.send::<TrialReply>(&3)).unwrap();
        assert_eq!(ready(resource.recv::<TrialReply>()).unwrap(), 3);
        ready(foreign.send::<Loan<13>>(resource)).unwrap();
        let mut returned = ready(sink.recv::<Loan<13>>()).unwrap();
        ready(foreign.send::<Receipt>(&4)).unwrap();
        assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 4);
        ready(owner.send::<Loan<11>>(head)).unwrap();
        let _retired_head = ready(issuer.recv::<Loan<11>>()).unwrap();
        ready(later.send::<LaterStart>(&10)).unwrap();
        assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 10);
        ready(later.send::<LaterRate>(&11)).unwrap();
        assert_eq!(ready(foreign.recv::<LaterRate>()).unwrap(), 11);
        ready(foreign.send::<LaterRateReply>(&12)).unwrap();
        assert_eq!(ready(later.recv::<LaterRateReply>()).unwrap(), 12);
        ready(owner.send::<Loan<15>>(later)).unwrap();
        let _retired_later = ready(issuer.recv::<Loan<15>>()).unwrap();
        let mut cx = Context::from_waker(Waker::noop());
        {
            let mut stop = pin!(owner.send::<Stop>(&-1));
            let mut receiving = pin!(consumer.recv::<Stop>());
            assert!(stop.as_mut().poll(&mut cx).is_pending());
            assert!(receiving.as_mut().poll(&mut cx).is_pending());
            ready(sink.send::<Loan<13>>(returned)).unwrap();
            let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
            assert!(network.queue_is_empty());
            capture("00-later13-received");
            if case == Case::UnpublishedChild {
                network.pause_send(13);
                {
                    let mut trial = pin!(resource.send::<$trial>(&30));
                    assert!(trial.as_mut().poll(&mut cx).is_pending());
                    assert!(network.paused_send_is_waiting(13));
                    network.resume_send();
                    super::super::park_accepted(&foreign, 13);
                    capture("01-current-child-accepted-unpublished");
                    super::super::kernel(&foreign, 13, |kernel| {
                        let old_reply = super::super::event(kernel, 12, 13, 102);
                        assert!(
                            kernel.nullable_source_row_done(old_reply, RoleLocalDirection::Recv)
                        );
                        let child = kernel
                            .context
                            .program
                            .source_roll_containing(old_reply, old_reply + 1)
                            .unwrap();
                        let (first, _, stop) =
                            kernel.context.program.source_scope_bounds(child).unwrap();
                        assert!(kernel.nullable_pending_reset_overlaps(first..stop));
                        if $fresh_route {
                            let crate::endpoint::kernel::core::PendingIo::Send(
                                crate::endpoint::kernel::core::SendState::Sending { pending },
                            ) = &kernel.operation.pending_io
                            else {
                                panic!("actual send plan")
                            };
                            let progress = &pending.commit_plan.as_ref().unwrap().proof.progress;
                            assert_eq!(progress.body_reentry(), child);
                            assert!(
                                (0..progress.selected_routes().len())
                                    .any(|i| progress.route_is_fresh(i))
                            );
                        }
                    });
                    outgoing_ready(&foreign, false);
                    super::super::publish_accepted(&foreign, 13);
                    // The same real accepted plan was published. Drop only
                    // its finished frontend lease; do not poll Done again.
                }
            } else {
                ready(resource.send::<$trial>(&30)).unwrap();
            }
            capture("02-current-trial-sent");
            outgoing_ready(&foreign, false);
            if case == Case::OutgoingBeforeReceipt {
                let before = sends(&records);
                let mut outgoing = pin!(resource.send::<LaterReply>(&32));
                let first = outgoing.as_mut().poll(&mut cx);
                std::println!(
                    "RETAINED_OPERATION cut=outgoing-before-current-receipt first={first:?}"
                );
                capture("03-outgoing-negative-original-poll");
                match first {
                    Poll::Pending => {
                        let second = outgoing.as_mut().poll(&mut cx);
                        std::println!(
                            "RETAINED_OPERATION cut=same-outgoing-negative second={second:?}"
                        );
                        assert!(second.is_pending());
                        capture("04-same-outgoing-negative-repoll");
                    }
                    Poll::Ready(Err(error)) => {
                        assert!(error.is_unavailable());
                        assert_eq!(sends(&records), before);
                        std::println!("RETAINED_OPERATION complete=false outgoing_accepted=false completed_error={error:?}");
                        return;
                    }
                    Poll::Ready(Ok(())) => panic!("current child reply is not received"),
                }
                assert_eq!(sends(&records), before);
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                std::println!("RETAINED_OPERATION complete=false outgoing_accepted=false");
                return;
            }
            let incoming = ready(sink.offer_incoming()).unwrap();
            capture("03-current-trial-staged");
            {
                let mut trial = pin!(incoming.recv::<$trial>());
                let received = trial.as_mut().poll(&mut cx);
                std::println!("RETAINED_OPERATION cut=current-trial-receive result={received:?}");
                capture("04-current-trial-receive-poll");
                assert!(matches!(received, Poll::Ready(Ok(30))));
            }
            assert!(stop.as_mut().poll(&mut cx).is_pending());
            ready(sink.send::<$reply>(&31)).unwrap();
            capture("05-current-reply-queued");
            outgoing_ready(&foreign, false);
            if case == Case::ReturnBeforeReceipt {
                return_child_ready(&foreign, false);
                let before = sends(&records);
                let mut returning = pin!(foreign.send::<Loan<13>>(resource));
                let first = returning.as_mut().poll(&mut cx);
                std::println!(
                    "RETAINED_OPERATION cut=return-before-current-receipt first={first:?}"
                );
                capture("06-return-negative-original-poll");
                assert_eq!(sends(&records), before);
                match first {
                    Poll::Pending => {
                        let second = returning.as_mut().poll(&mut cx);
                        std::println!(
                            "RETAINED_OPERATION cut=same-return-negative second={second:?}"
                        );
                        assert!(second.is_pending());
                        capture("07-same-return-negative-repoll");
                    }
                    Poll::Ready(Err(error)) => {
                        assert_eq!(
                            std::format!("{error:?}"),
                            "EndpointError { operation: \"send\", kind: OutOfOrder }"
                        );
                        assert_eq!(sends(&records), before);
                        std::println!("RETAINED_OPERATION complete=false return_accepted=false current_child_query=false ordinary_later_reply_unsent=true completed_error={error:?}");
                        return;
                    }
                    Poll::Ready(Ok(())) => panic!("actual R return erased a current reply"),
                }
                assert_eq!(sends(&records), before);
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                std::println!("RETAINED_OPERATION complete=false return_accepted=false");
                return;
            }
            let incoming = ready(resource.offer_incoming()).unwrap();
            capture("06-current-reply-staged");
            outgoing_ready(&foreign, false);
            assert_eq!(ready(incoming.recv::<$reply>()).unwrap(), 31);
            capture("07-current-reply-received");
            outgoing_ready(&foreign, true);
            return_child_ready(&foreign, true);
            ready(resource.send::<LaterReply>(&32)).unwrap();
            capture("08-later-reply-sent");
            assert!(stop.as_mut().poll(&mut cx).is_pending());
            assert_eq!(ready(sink.recv::<LaterReply>()).unwrap(), 32);
            capture("09-later-reply-received");
            assert!(stop.as_mut().poll(&mut cx).is_pending());
            ready(foreign.send::<Loan<13>>(resource)).unwrap();
            capture("10-later13-return-queued");
            assert!(stop.as_mut().poll(&mut cx).is_pending());
            returned = ready(sink.recv::<Loan<13>>()).unwrap();
            capture("11-later13-return-received");
            assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
            capture("12-same-stop-sent");
            assert!(matches!(
                receiving.as_mut().poll(&mut cx),
                Poll::Ready(Ok(-1))
            ));
            capture("13-same-stop-received");
        }
        ready(owner.send::<Loan<13>>(returned)).unwrap();
        let _retired_resource = ready(issuer.recv::<Loan<13>>()).unwrap();
        ready(owner.send::<Loan<12>>(sink)).unwrap();
        let _retired_sink = ready(issuer.recv::<Loan<12>>()).unwrap();
        assert!(network.queue_is_empty());
        capture("14-all-real-transfers-received");
        std::println!("RETAINED_OPERATION case={case:?} complete=true");
    }};
}

#[test]
fn nullable_retained_child_finishes_after_its_actual_current_reply() {
    actual_schedule!(
        Steps,
        Trial,
        TrialReply,
        Case::Complete,
        1724,
        "retained-current-complete",
        false
    );
}

#[test]
fn nullable_retained_child_rejects_outgoing_before_its_current_reply() {
    actual_schedule!(
        Steps,
        Trial,
        TrialReply,
        Case::OutgoingBeforeReceipt,
        1725,
        "retained-current-outgoing-negative",
        false
    );
}

#[test]
fn nullable_retained_child_rejects_early_actual_return_and_keeps_current_reply_obligation() {
    actual_schedule!(
        Steps,
        Trial,
        TrialReply,
        Case::ReturnBeforeReceipt,
        1726,
        "retained-current-return-negative",
        false
    );
}

#[test]
fn nullable_retained_child_unpublished_restart_masks_old_receipts() {
    actual_schedule!(
        Steps,
        Trial,
        TrialReply,
        Case::UnpublishedChild,
        1727,
        "retained-current-unpublished",
        false
    );
}

#[test]
fn nullable_retained_child_opposite_route_needs_its_own_current_reply() {
    actual_schedule!(
        ChoiceSteps,
        OtherTrial,
        OtherReply,
        Case::Complete,
        1728,
        "retained-current-other-route",
        true
    );
}

#[test]
fn nullable_retained_child_unpublished_fresh_route_cannot_use_the_old_arm() {
    actual_schedule!(
        ChoiceSteps,
        OtherTrial,
        OtherReply,
        Case::UnpublishedChild,
        1729,
        "retained-current-unpublished-route",
        true
    );
}
