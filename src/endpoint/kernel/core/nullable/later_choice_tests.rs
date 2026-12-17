//! Actual-Endpoint regression for the complete all-alternative leaf.
//! NullableLeafContext and NullableWithdrawalContext are checked before adoption.
//! The 11 -> 15 -> 16 withdrawal order also exercises the independent-head
//! classifier's first-atom context restriction; see REGRESSION_PLAN.md.
use super::*;

type AlternativeStart = g::Msg<114, u32>;
type ChoiceBootstrap = g::Seq<Bootstrap, g::Send<0, 1, Loan<'static, 16>>>;
// Both branches learn the head choice before the same subsequent work.
// Each branch retains its own original root and positive reply for reentry.
type ChoiceTail = g::Seq<
    g::Roll<g::Seq<g::Send<15, 3, LaterRate>, g::Send<3, 15, LaterRateReply>>>,
    g::Seq<
        g::Send<12, 3, Loan<'static, 13>>,
        g::Seq<g::Send<13, 12, LaterReply>, g::Send<3, 12, Loan<'static, 13>>>,
    >,
>;
type ChoiceLater = g::Route<Later, g::Seq<g::Send<16, 3, AlternativeStart>, ChoiceTail>>;
type ChoiceReturns = g::Seq<
    g::Send<1, 0, Loan<'static, 11>>,
    g::Seq<
        g::Send<1, 0, Loan<'static, 15>>,
        g::Seq<
            g::Send<1, 0, Loan<'static, 16>>,
            g::Seq<
                g::Send<1, 4, Stop>,
                g::Seq<g::Send<1, 0, Loan<'static, 13>>, g::Send<1, 0, Loan<'static, 12>>>,
            >,
        >,
    >,
>;
type ChoiceSteps = g::Seq<
    ChoiceBootstrap,
    g::Seq<g::Roll<Common, 0>, g::Seq<g::Roll<ChoiceLater, 0>, ChoiceReturns>>,
>;

fn choice_earlier_observation(sink: &Endpoint<'_, 12>) -> EarlierObservation {
    super::super::kernel(sink, 1, |kernel| {
        let program = &kernel.context.program;
        let start = super::super::event(kernel, 11, 3, 100);
        let body = program.source_roll_containing(start, start + 1).unwrap();
        let (first, _, stop) = program.source_scope_bounds(body).unwrap();
        let cursor = &kernel.progress.cursor;
        EarlierObservation {
            rows: (cursor.source_effect_start(first)..cursor.source_effect_start(stop))
                .filter_map(|index| {
                    cursor.event_row_at(index).map(|row| {
                        (
                            index,
                            cursor.node_event_done_for_lane(index, row.atom().lane),
                        )
                    })
                })
                .collect(),
            retained: cursor
                .retained_roll_scopes()
                .contains(&body.local_ordinal()),
            credit: cursor
                .credited_roll_scopes()
                .contains(&body.local_ordinal()),
            generations: [3, 11, 12, 13].map(|role| {
                kernel
                    .views
                    .get(role)
                    .map(|view| view.public_header.generation())
            }),
        }
    })
}

fn choice_earlier_terminal_pending(sink: &Endpoint<'_, 12>) -> bool {
    super::super::kernel(sink, 1, |kernel| {
        let start = super::super::event(kernel, 11, 3, 100);
        let body = kernel
            .context
            .program
            .source_roll_containing(start, start + 1)
            .unwrap();
        let stop = super::super::event(kernel, 1, 4, 120);
        kernel.nullable_terminal_event(body, stop, false).is_err()
    })
}

fn run_choice_later_cut(active: bool) {
    let source = g::Program::<ChoiceSteps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let p15 = crate::runtime::program::project::<15>(&source);
    let p16 = crate::runtime::program::project::<16>(&source);
    let projection: std::vec::Vec<_> = crate::runtime::tap::projected(&p1).collect();
    let records = core::cell::Cell::new(std::vec::Vec::<crate::runtime::tap::TapEvent>::new());
    let observe = |event| {
        let mut prior = records.take();
        prior.push(event);
        records.set(prior);
    };
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&observe);
    let session_number = if active { 1771 } else { 1770 };
    let capture = |name: &str| {
        let checkpoint = rv.tap().checkpoint().expect("unexhausted actual producer");
        let actual = records.take();
        save_later_prefix(
            &projection,
            &actual,
            checkpoint,
            session_number,
            if active {
                "choice-active"
            } else {
                "choice-zero"
            },
            name,
            None,
        );
        records.set(actual);
    };
    let session = SessionId::new(session_number);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut foreign = rv.enter(session, &p3).unwrap();
    let mut consumer = rv.enter(session, &p4).unwrap();
    let head = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    let resource = rv.enter(session, &p13).unwrap();
    let later = rv.enter(session, &p15).unwrap();
    let alternative = rv.enter(session, &p16).unwrap();
    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let mut head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<12>>(sink)).unwrap();
    let mut sink = ready(owner.recv::<Loan<12>>()).unwrap();
    ready(issuer.send::<Loan<15>>(later)).unwrap();
    let mut later = ready(owner.recv::<Loan<15>>()).unwrap();
    ready(issuer.send::<Loan<16>>(alternative)).unwrap();
    let alternative = ready(owner.recv::<Loan<16>>()).unwrap();
    capture("00-bootstrap");

    // Inspect immutable source geometry only; no progress or credit is written.
    super::super::kernel(&sink, 1, |kernel| {
        let program = &kernel.context.program;
        let common_start = super::super::event(kernel, 11, 3, 100);
        let common = program
            .source_roll_containing(common_start, common_start + 1)
            .unwrap();
        let (first, _, stop) = program.source_scope_bounds(common).unwrap();
        let later_start = super::super::event(kernel, 15, 3, 110);
        let later_scope = program
            .source_roll_containing(later_start, later_start + 1)
            .unwrap();
        let (start, _, _) = program.source_scope_bounds(later_scope).unwrap();
        assert!(program.nullable_roll_precedes(common, start));
        assert!(!program.source_routes_required_in_context((first, stop), start));
        assert!(program.source_event_is_head(start, later_start));
        assert!(program.source_event_is_head(start, super::super::event(kernel, 16, 3, 114)));
    });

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
    capture("01-common-received-head11-retired");

    if active {
        ready(later.send::<LaterStart>(&10)).unwrap();
        assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 10);
        ready(later.send::<LaterRate>(&11)).unwrap();
        assert_eq!(ready(foreign.recv::<LaterRate>()).unwrap(), 11);
        ready(foreign.send::<LaterRateReply>(&12)).unwrap();
        assert_eq!(ready(later.recv::<LaterRateReply>()).unwrap(), 12);
    }
    let before_withdrawal = choice_earlier_observation(&sink);
    assert!(choice_earlier_terminal_pending(&sink));
    ready(owner.send::<Loan<15>>(later)).unwrap();
    let _retired_later = ready(issuer.recv::<Loan<15>>()).unwrap();
    assert!(choice_earlier_terminal_pending(&sink));
    assert_eq!(choice_earlier_observation(&sink), before_withdrawal);
    capture("02-head15-returned-alternative16-held");
    let mut cx = Context::from_waker(Waker::noop());
    {
        let mut blocked = pin!(owner.send::<Stop>(&-1));
        // Loan16 still precedes this call on the same owned view. Holding a
        // Pending borrow here would prevent that transfer, so the ordinary
        // borrowed-wire API refuses the call without faulting the run.
        match blocked.as_mut().poll(&mut cx) {
            Poll::Ready(Err(error)) if error.is_unavailable() => (),
            observed => panic!("Stop before own Loan16 must be unavailable: {observed:?}"),
        }
        assert!(
            network.queue_is_empty(),
            "holding original alternative head16 cannot publish Stop"
        );
    }
    ready(owner.send::<Loan<16>>(alternative)).unwrap();
    let _retired_alternative = ready(issuer.recv::<Loan<16>>()).unwrap();
    assert_eq!(choice_earlier_observation(&sink), before_withdrawal);
    capture("03-both-original-alternative-heads-returned");
    assert!(network.queue_is_empty());
    {
        let mut stop = pin!(owner.send::<Stop>(&-1));
        let mut receiving = pin!(consumer.recv::<Stop>());
        assert!(receiving.as_mut().poll(&mut cx).is_pending());
        if active {
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "current later work remains"
            );
            assert!(network.queue_is_empty());
            capture("04-stop-pending-current-later-work");
            ready(sink.send::<Loan<13>>(returned)).unwrap();
            let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
            ready(resource.send::<LaterReply>(&13)).unwrap();
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "queued reply is not received"
            );
            capture("05-later-reply-queued");
            let incoming = ready(sink.offer_incoming()).unwrap();
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "staged reply is not committed"
            );
            capture("06-later-reply-staged");
            assert_eq!(ready(incoming.recv::<LaterReply>()).unwrap(), 13);
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "actual resource13 is still foreign"
            );
            capture("07-later-reply-received-resource13-foreign");
            ready(foreign.send::<Loan<13>>(resource)).unwrap();
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "queued Loan13 is not local custody"
            );
            capture("08-resource13-return-queued");
            returned = ready(sink.recv::<Loan<13>>()).unwrap();
            capture("09-resource13-return-received");
        }
        match stop.as_mut().poll(&mut cx) {
            Poll::Ready(Ok(())) => (),
            Poll::Ready(Err(error)) => panic!("same original Stop failed: {error:?}"),
            Poll::Pending => panic!("complete original choice leaf did not close the earlier scan"),
        }
        capture("10-stop-sent");
        assert!(matches!(
            receiving.as_mut().poll(&mut cx),
            Poll::Ready(Ok(-1))
        ));
        capture("11-stop-received");
    }
    ready(owner.send::<Loan<13>>(returned)).unwrap();
    let _retired_resource = ready(issuer.recv::<Loan<13>>()).unwrap();
    ready(owner.send::<Loan<12>>(sink)).unwrap();
    let _retired_sink = ready(issuer.recv::<Loan<12>>()).unwrap();
    assert!(network.queue_is_empty());
    capture("12-final-transfers-received");
}

#[test]
fn nullable_later_internal_choice_needs_both_original_head_retirements() {
    run_choice_later_cut(false);
}

#[test]
fn nullable_later_internal_choice_keeps_partial_queued_staged_and_foreign_work() {
    run_choice_later_cut(true);
}
