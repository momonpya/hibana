//! Real Endpoint qualification; original diagnostic/image/order remain checked.
#[path = "later_choice_tests.rs"]
mod choice_tests;

use super::{
    Context, Endpoint, Future, Poll, SessionId, SessionKitStorage, TestTransport, Waker, g, pin,
    ready,
};
type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
type Start = g::Msg<100, u32>;
type Trial = g::Msg<101, u32>;
type TrialReply = g::Msg<102, u32>;
type Receipt = g::Msg<103, u32>;
type LaterStart = g::Msg<110, u32>;
type LaterRate = g::Msg<111, u32>;
type LaterRateReply = g::Msg<112, u32>;
type LaterReply = g::Msg<113, u32>;
type Stop = g::Msg<120, i32>;
type Common = g::Seq<
    g::Send<11, 3, Start>,
    g::Seq<
        g::Send<12, 3, Loan<'static, 13>>,
        g::Seq<
            g::Roll<g::Seq<g::Send<13, 12, Trial>, g::Send<12, 13, TrialReply>>>,
            g::Seq<g::Send<3, 12, Loan<'static, 13>>, g::Send<3, 12, Receipt>>,
        >,
    >,
>;
type Later = g::Seq<
    g::Send<15, 3, LaterStart>,
    g::Seq<
        g::Roll<g::Seq<g::Send<15, 3, LaterRate>, g::Send<3, 15, LaterRateReply>>>,
        g::Seq<
            g::Send<12, 3, Loan<'static, 13>>,
            g::Seq<g::Send<13, 12, LaterReply>, g::Send<3, 12, Loan<'static, 13>>>,
        >,
    >,
>;
type Bootstrap = g::Seq<
    g::Send<0, 1, Loan<'static, 11>>,
    g::Seq<g::Send<0, 1, Loan<'static, 12>>, g::Send<0, 1, Loan<'static, 15>>>,
>;
type Returns = g::Seq<
    g::Send<1, 0, Loan<'static, 11>>,
    g::Seq<
        g::Send<1, 0, Loan<'static, 15>>,
        g::Seq<
            g::Send<1, 4, Stop>,
            g::Seq<g::Send<1, 0, Loan<'static, 13>>, g::Send<1, 0, Loan<'static, 12>>>,
        >,
    >,
>;
type Steps = g::Seq<Bootstrap, g::Seq<g::Roll<Common, 0>, g::Seq<g::Roll<Later, 0>, Returns>>>;

#[derive(Debug, PartialEq, Eq)]
struct EarlierObservation {
    rows: std::vec::Vec<(usize, bool)>,
    retained: bool,
    credit: bool,
    generations: [Option<u32>; 4],
}

fn earlier_observation(sink: &Endpoint<'_, 12>, before_withdrawal: bool) -> EarlierObservation {
    super::kernel(sink, 1, |kernel| {
        let program = &kernel.context.program;
        let start = super::event(kernel, 11, 3, 100);
        let body = program.source_roll_containing(start, start + 1).unwrap();
        let (first, _, stop) = program.source_scope_bounds(body).unwrap();
        let withdrawal = (0..program.columns.atom_count())
            .find(|&event| {
                let atom = program.event_atom_at(event);
                atom.from == 1
                    && atom.to == 0
                    && atom.payload == crate::eff::EventPayload::Endpoint(15)
            })
            .unwrap();
        let final_stop = super::event(kernel, 1, 4, 120);
        assert!(!kernel.nullable_scope_uses(body, 15));
        assert!(kernel.nullable_terminal_independent_head_retirement(body, withdrawal));
        assert!(!kernel.nullable_terminal_independent_head_retirement(body, final_stop));
        if before_withdrawal {
            assert!(
                kernel
                    .nullable_terminal_event(body, final_stop, false)
                    .is_err(),
                "the intermediate classifier cannot close the earlier body"
            );
        }
        let cursor = &kernel.progress.cursor;
        let rows = (cursor.source_effect_start(first)..cursor.source_effect_start(stop))
            .filter_map(|index| {
                cursor.event_row_at(index).map(|row| {
                    (
                        index,
                        cursor.node_event_done_for_lane(index, row.atom().lane),
                    )
                })
            })
            .collect();
        EarlierObservation {
            rows,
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

/// Capture actual observations without performing a protocol operation.
/// The independent producer checkpoint is read by the caller before this copy.
fn save_later_prefix(
    projection: &[crate::runtime::tap::TapEvent],
    actual: &[crate::runtime::tap::TapEvent],
    checkpoint: u32,
    session: u32,
    case: &str,
    name: &str,
    earlier: Option<&EarlierObservation>,
) {
    assert_eq!(actual.len(), checkpoint as usize);
    assert!(
        actual
            .iter()
            .enumerate()
            .all(|(ordinal, event)| event.ts() == ordinal as u32)
    );
    let Some(directory) = std::env::var_os("HIBANA_NULLABLE_LATER_CAPTURE_DIR") else {
        return;
    };
    let path = std::path::Path::new(&directory).join(case).join(name);
    std::fs::create_dir_all(&path).unwrap();
    for (file, events) in [("projection.tap", projection), ("capture.tap", actual)] {
        let bytes: std::vec::Vec<_> = events
            .iter()
            .flat_map(|&event| <[u8; 16]>::from(event))
            .collect();
        std::fs::write(path.join(file), bytes).unwrap();
    }
    std::fs::write(path.join("checkpoint.json"), std::format!(
        "{{\"projection_records\":{},\"capture_records\":{},\"checkpoint\":{},\"physical_effects\":0,\"session\":{},\"scope\":\"actual terminal/later source prefix; before Endpoint teardown\"}}\n",
        projection.len(), actual.len(), checkpoint, session,
    )).unwrap();
    if let Some(earlier) = earlier {
        std::fs::write(
            path.join("earlier-state.txt"),
            std::format!("{earlier:#?}\n"),
        )
        .unwrap();
    }
}

/// The terminal fixture uses the same actual snapshot/TAP/checkpoint format,
/// without the independent earlier-body observation specific to this module.
pub(super) fn save_terminal_prefix(
    projection: &[crate::runtime::tap::TapEvent],
    actual: &[crate::runtime::tap::TapEvent],
    checkpoint: u32,
    session: u32,
    case: &str,
    name: &str,
) {
    save_later_prefix(projection, actual, checkpoint, session, case, name, None);
}

fn run_later_cut(active: bool) {
    let source = g::Program::<Steps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let p15 = crate::runtime::program::project::<15>(&source);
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
    let capture = |name: &str, earlier: Option<&EarlierObservation>| {
        let checkpoint = rv
            .tap()
            .checkpoint()
            .expect("unexhausted original producer");
        let actual = records.take();
        save_later_prefix(
            &projection,
            &actual,
            checkpoint,
            if active { 1721 } else { 1720 },
            if active { "active" } else { "zero" },
            name,
            earlier,
        );
        records.set(actual);
    };
    let session = SessionId::new(if active { 1721 } else { 1720 });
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
    capture("00-bootstrap", None);
    ready(head.send::<Start>(&1)).unwrap();
    capture("01-common-start-queued", None);
    assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 1);
    ready(sink.send::<Loan<13>>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    ready(resource.send::<Trial>(&2)).unwrap();
    capture("02-common-trial-queued", None);
    assert_eq!(ready(sink.recv::<Trial>()).unwrap(), 2);
    ready(sink.send::<TrialReply>(&3)).unwrap();
    assert_eq!(ready(resource.recv::<TrialReply>()).unwrap(), 3);
    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    let mut returned = ready(sink.recv::<Loan<13>>()).unwrap();
    ready(foreign.send::<Receipt>(&4)).unwrap();
    assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 4);
    capture("03-common-receipt", None);
    ready(owner.send::<Loan<11>>(head)).unwrap();
    let _retired_head = ready(issuer.recv::<Loan<11>>()).unwrap();
    capture("04-head11-received", None);
    if active {
        ready(later.send::<LaterStart>(&10)).unwrap();
        assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 10);
        ready(later.send::<LaterRate>(&11)).unwrap();
        assert_eq!(ready(foreign.recv::<LaterRate>()).unwrap(), 11);
        ready(foreign.send::<LaterRateReply>(&12)).unwrap();
        assert_eq!(ready(later.recv::<LaterRateReply>()).unwrap(), 12);
    }
    let before_withdrawal = earlier_observation(&sink, true);
    capture("05-before-head15", Some(&before_withdrawal));
    ready(owner.send::<Loan<15>>(later)).unwrap();
    let queued_withdrawal = earlier_observation(&sink, false);
    assert_eq!(queued_withdrawal, before_withdrawal);
    capture("06-head15-queued", Some(&queued_withdrawal));
    let _retired_later = ready(issuer.recv::<Loan<15>>()).unwrap();
    assert_eq!(
        earlier_observation(&sink, false),
        before_withdrawal,
        "the real later-head transfer changes no earlier row, credit or view custody"
    );
    capture(
        "07-head15-received",
        Some(&earlier_observation(&sink, false)),
    );
    assert!(network.queue_is_empty());
    let mut cx = Context::from_waker(Waker::noop());
    {
        let mut stop = pin!(owner.send::<Stop>(&-1));
        let mut receiving = pin!(consumer.recv::<Stop>());
        assert!(receiving.as_mut().poll(&mut cx).is_pending());
        if active {
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "later current work remains"
            );
            assert!(network.queue_is_empty(), "no Stop may be accepted");
            capture("08-stop-pending", None);
            ready(sink.send::<Loan<13>>(returned)).unwrap();
            let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
            capture("09-later13-received", None);
            ready(resource.send::<LaterReply>(&13)).unwrap();
            capture("10-later-reply-queued", None);
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "queued is not received"
            );
            assert!(receiving.as_mut().poll(&mut cx).is_pending());
            let incoming = ready(sink.offer_incoming()).unwrap();
            capture("11-later-reply-staged", None);
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "staged is not committed"
            );
            assert_eq!(ready(incoming.recv::<LaterReply>()).unwrap(), 13);
            capture("12-later-reply-received", None);
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "real carrier is still foreign"
            );
            ready(foreign.send::<Loan<13>>(resource)).unwrap();
            capture("13-later13-return-queued", None);
            assert!(
                stop.as_mut().poll(&mut cx).is_pending(),
                "queued Loan is not local custody"
            );
            returned = ready(sink.recv::<Loan<13>>()).unwrap();
            capture("14-later13-return-received", None);
            assert!(receiving.as_mut().poll(&mut cx).is_pending());
        }
        match stop.as_mut().poll(&mut cx) {
            Poll::Ready(Ok(())) => (),
            Poll::Ready(Err(error)) => panic!("same original Stop failed: {error:?}"),
            Poll::Pending => {
                panic!("actual later leaf did not close the earlier foreign-child scan")
            }
        }
        capture("15-stop-sent", None);
        assert!(matches!(
            receiving.as_mut().poll(&mut cx),
            Poll::Ready(Ok(-1))
        ));
        capture("16-stop-received", None);
    }
    ready(owner.send::<Loan<13>>(returned)).unwrap();
    let _retired_resource = ready(issuer.recv::<Loan<13>>()).unwrap();
    ready(owner.send::<Loan<12>>(sink)).unwrap();
    let _retired_sink = ready(issuer.recv::<Loan<12>>()).unwrap();
    assert!(network.queue_is_empty());
    capture("17-final-transfers-received", None);
}

#[test]
fn nullable_later_zero_leaf_closes_after_both_actual_heads_retire() {
    run_later_cut(false);
}

#[test]
fn nullable_later_positive_child_keeps_the_same_stop_until_actual_current_receipts() {
    run_later_cut(true);
}

#[path = "later_old_trial_tests.rs"]
mod old_trial;

#[path = "later_reverse_trial_tests.rs"]
mod reverse_trial;

#[path = "retained_operation_tests.rs"]
mod retained_operation;

#[path = "retained_other_key_tests.rs"]
mod retained_other_key;
