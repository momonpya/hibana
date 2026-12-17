//! Earliest source-cut refusal and completion with the exact original UsedSteps.
use super::*;
use crate::runtime::tap::{self, TapEvent};
use std::vec::Vec;

type Extra = g::Msg<104, u32>;
type UsedChild =
    g::Seq<g::Send<13, 12, Trial>, g::Seq<g::Send<12, 13, TrialReply>, g::Send<16, 3, Extra>>>;
type UsedCommon = g::Seq<
    g::Send<11, 3, Start>,
    g::Seq<
        g::Send<12, 3, Loan<'static, 13>>,
        g::Seq<
            g::Roll<UsedChild>,
            g::Seq<g::Send<3, 12, Loan<'static, 13>>, g::Send<3, 12, Receipt>>,
        >,
    >,
>;
type UsedLater = g::Seq<
    g::Send<15, 3, LaterStart>,
    g::Seq<
        g::Roll<g::Seq<g::Send<15, 3, LaterRate>, g::Send<3, 15, LaterRateReply>>>,
        g::Seq<
            g::Send<1, 4, Loan<'static, 16>>,
            g::Seq<
                g::Send<12, 3, Loan<'static, 13>>,
                g::Seq<
                    g::Send<13, 12, LaterReply>,
                    g::Seq<g::Send<3, 12, Loan<'static, 13>>, g::Send<4, 1, Loan<'static, 16>>>,
                >,
            >,
        >,
    >,
>;
type UsedBootstrap = g::Seq<Bootstrap, g::Send<0, 1, Loan<'static, 16>>>;
type UsedReturns = Returns;
type UsedSteps = g::Seq<
    UsedBootstrap,
    g::Seq<g::Roll<UsedCommon, 0>, g::Seq<g::Roll<UsedLater, 0>, UsedReturns>>,
>;

#[derive(Debug, PartialEq, Eq)]
struct UsedKeyState {
    rows: Vec<(usize, bool)>,
    retained: Vec<u16>,
    credits: Vec<u16>,
    generations: [Option<u32>; 9],
}

fn used_key_state<const ROLE: u8>(endpoint: &Endpoint<'_, ROLE>) -> UsedKeyState {
    super::super::kernel(endpoint, ROLE, |kernel| {
        let cursor = &kernel.progress.cursor;
        let end = kernel.context.program.columns.atom_count();
        UsedKeyState {
            rows: (cursor.source_effect_start(0)..cursor.source_effect_start(end))
                .filter_map(|index| {
                    cursor.event_row_at(index).map(|row| {
                        (
                            index,
                            cursor.node_event_done_for_lane(index, row.atom().lane),
                        )
                    })
                })
                .collect(),
            retained: cursor.retained_roll_scopes(),
            credits: cursor.credited_roll_scopes(),
            generations: [0, 1, 3, 4, 11, 12, 13, 15, 16].map(|role| {
                kernel
                    .views
                    .get(role)
                    .map(|view| view.public_header.generation())
            }),
        }
    })
}

fn assert_no_refused_send_effects(records: &[TapEvent], before: u32, after: u32) {
    assert!(
        !records[before as usize..after as usize].iter().any(|row| {
            matches!(
                row.id(),
                tap::SEND_POLL
                    | tap::ENDPOINT_SEND
                    | tap::ENDPOINT_RECV
                    | tap::SCOPE_REENTRY
                    | tap::TRANSPORT_FRAME
            )
        }),
        "the entry refusal must precede SEND_POLL and every commit or frame"
    );
}

#[test]
fn nullable_retained_child_keeps_every_actual_used_key_entry_owner() {
    let source = g::Program::<UsedSteps>::new();
    assert_eq!(g::diagnose(&source), None);
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let p15 = crate::runtime::program::project::<15>(&source);
    let p16 = crate::runtime::program::project::<16>(&source);
    let projection: Vec<_> = tap::projected(&p1).collect();
    let records = core::cell::Cell::new(Vec::<TapEvent>::new());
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
            1748,
            "retained-child-missing-used-key",
            name,
            None,
        );
        records.set(actual);
        checkpoint
    };
    let session = SessionId::new(1748);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut foreign = rv.enter(session, &p3).unwrap();
    let mut other_borrower = rv.enter(session, &p4).unwrap();
    let head = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    let resource = rv.enter(session, &p13).unwrap();
    let later = rv.enter(session, &p15).unwrap();
    let extra = rv.enter(session, &p16).unwrap();
    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let mut head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<12>>(sink)).unwrap();
    let mut sink = ready(owner.recv::<Loan<12>>()).unwrap();
    ready(issuer.send::<Loan<15>>(later)).unwrap();
    let mut later = ready(owner.recv::<Loan<15>>()).unwrap();
    ready(issuer.send::<Loan<16>>(extra)).unwrap();
    let mut extra = ready(owner.recv::<Loan<16>>()).unwrap();
    capture("00-bootstrap-all-four-received");

    ready(head.send::<Start>(&1)).unwrap();
    assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 1);
    ready(sink.send::<Loan<13>>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    ready(resource.send::<Trial>(&2)).unwrap();
    assert_eq!(ready(sink.recv::<Trial>()).unwrap(), 2);
    ready(sink.send::<TrialReply>(&3)).unwrap();
    assert_eq!(ready(resource.recv::<TrialReply>()).unwrap(), 3);
    ready(extra.send::<Extra>(&4)).unwrap();
    assert_eq!(ready(foreign.recv::<Extra>()).unwrap(), 4);
    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    let returned = ready(sink.recv::<Loan<13>>()).unwrap();
    ready(foreign.send::<Receipt>(&5)).unwrap();
    assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 5);
    capture("01-original-child-including-extra-complete");
    ready(owner.send::<Loan<11>>(head)).unwrap();
    let retired_head = ready(issuer.recv::<Loan<11>>()).unwrap();

    ready(later.send::<LaterStart>(&10)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 10);
    ready(later.send::<LaterRate>(&11)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterRate>()).unwrap(), 11);
    ready(foreign.send::<LaterRateReply>(&12)).unwrap();
    assert_eq!(ready(later.recv::<LaterRateReply>()).unwrap(), 12);
    ready(owner.send::<Loan<15>>(later)).unwrap();
    let retired_later = ready(issuer.recv::<Loan<15>>()).unwrap();
    ready(owner.send::<Loan<16>>(extra)).unwrap();
    let foreign_extra = ready(other_borrower.recv::<Loan<16>>()).unwrap();
    capture("02-used16-received-by-actor4");
    ready(sink.send::<Loan<13>>(returned)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    capture("03-head13-received-by-actor3");
    assert!(network.queue_is_empty());

    // Read-only source evidence: 16 is a real used view of this same child,
    // with entry owner1. Its actual affine Endpoint remains at actor4 above.
    super::super::kernel(&sink, 12, |kernel| {
        let first = super::super::event(kernel, 13, 12, 101);
        let program = &kernel.context.program;
        let child = program.source_roll_containing(first, first + 1).unwrap();
        let (start, _, stop) = program.source_scope_bounds(child).unwrap();
        assert!((start..stop).any(|event| {
            let atom = program.event_atom_at(event);
            atom.from == 16 && atom.to == 3 && atom.label == 104
        }));
        assert_eq!(kernel.nullable_entry_owner_actor(child, 13), Some(3));
        assert_eq!(kernel.nullable_entry_owner_actor(child, 16), Some(1));
    });

    let sender_before = used_key_state(&resource);
    let receiver_before = used_key_state(&sink);
    let before = capture("04-before-fresh-head-attempt");
    let refused = ready(resource.send::<Trial>(&30));
    assert!(matches!(
        refused,
        Err(error) if error.is_unavailable()
    ));
    let after = capture("05-fresh-head-unavailable-before-transport");
    assert!(network.queue_is_empty());
    assert_eq!(used_key_state(&resource), sender_before);
    assert_eq!(used_key_state(&sink), receiver_before);
    let actual = records.take();
    assert_no_refused_send_effects(&actual, before, after);
    records.set(actual);

    // The same actual carrier now completes its original later invocation.
    ready(resource.send::<LaterReply>(&31)).unwrap();
    assert_eq!(ready(sink.recv::<LaterReply>()).unwrap(), 31);
    capture("06-original-later-reply-received");
    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    let returned_resource = ready(sink.recv::<Loan<13>>()).unwrap();
    capture("07-original-later13-return-received");
    ready(other_borrower.send::<Loan<16>>(foreign_extra)).unwrap();
    let returned_extra = ready(owner.recv::<Loan<16>>()).unwrap();
    capture("08-original-later16-return-received");
    ready(owner.send::<Stop>(&-1)).unwrap();
    assert_eq!(ready(other_borrower.recv::<Stop>()).unwrap(), -1);
    ready(owner.send::<Loan<13>>(returned_resource)).unwrap();
    let retired_resource = ready(issuer.recv::<Loan<13>>()).unwrap();
    ready(owner.send::<Loan<12>>(sink)).unwrap();
    let retired_sink = ready(issuer.recv::<Loan<12>>()).unwrap();
    let actual_returned_values = (
        retired_head,
        retired_later,
        retired_resource,
        retired_sink,
        returned_extra,
    );
    assert!(network.queue_is_empty());
    let actual = records.take();
    assert_eq!(
        actual
            .iter()
            .filter(|row| row.id() == tap::ENDPOINT_SEND)
            .count(),
        24
    );
    assert_eq!(
        actual
            .iter()
            .filter(|row| row.id() == tap::ENDPOINT_RECV)
            .count(),
        24
    );
    records.set(actual);
    capture("09-all-original-operations-complete");
    std::hint::black_box(&actual_returned_values);
    std::println!(
        "RETAINED_USED_KEY fresh_send=Unavailable failed_send_poll_records=0 cursor_and_generations_unchanged=true complete=true sender_commits=24 receiver_commits=24 actual16_actor1=true queue_empty=true source_execution_qualified=false"
    );
}

#[path = "retained_other_key_continuation_tests.rs"]
mod actual_return16_continuation;

#[path = "retained_other_key_no_fresh_tests.rs"]
mod no_fresh_trial_control;
