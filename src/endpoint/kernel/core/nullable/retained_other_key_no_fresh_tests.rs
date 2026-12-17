//! Ordinary D with the exact original UsedSteps through public projection.
//! A child of nullable::tests::later::retained_other_key.
//! Each operation below is a real public Endpoint call. The new Trial is
//! never started; no source row, pending call or completion bit is supplied.
use super::*;

#[test]
fn nullable_retained_used_key_without_new_trial_completes_original_later_and_returns() {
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
    let capture = |name: &str, complete: bool| {
        let checkpoint = rv.tap().checkpoint().expect("actual producer");
        let transport_queue_empty = network.queue_is_empty();
        let actual = records.take();
        super::super::save_later_prefix(
            &projection,
            &actual,
            checkpoint,
            1750,
            "retained-used-key-no-fresh141",
            name,
            None,
        );
        records.set(actual);
        std::println!(
            "USED_KEY_NO_FRESH session=1750 checkpoint={checkpoint} boundary={name} transport_queue_empty={transport_queue_empty} complete={complete}"
        );
        if let Some(directory) = std::env::var_os("HIBANA_NULLABLE_LATER_CAPTURE_DIR") {
            let path = std::path::Path::new(&directory)
                .join("retained-used-key-no-fresh141")
                .join(name);
            std::fs::write(
                path.join("observation.txt"),
                std::format!(
                    "session=1750\ncheckpoint={checkpoint}\nboundary={name}\ntransport_queue_empty={transport_queue_empty}\ncomplete={complete}\nfresh_trial_attempted=false\nsource_execution_qualified=false\nphysical_effects=0\nmodel_calls=0\n"
                ),
            )
            .unwrap();
        }
        checkpoint
    };
    let session = SessionId::new(1750);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut foreign = rv.enter(session, &p3).unwrap();
    let mut other_borrower = rv.enter(session, &p4).unwrap();
    let head = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    let resource = rv.enter(session, &p13).unwrap();
    let later = rv.enter(session, &p15).unwrap();
    let extra = rv.enter(session, &p16).unwrap();

    // Same four real bootstrap loans, in the same order as 1748 and 1749.
    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let mut head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<12>>(sink)).unwrap();
    let mut sink = ready(owner.recv::<Loan<12>>()).unwrap();
    ready(issuer.send::<Loan<15>>(later)).unwrap();
    let mut later = ready(owner.recv::<Loan<15>>()).unwrap();
    ready(issuer.send::<Loan<16>>(extra)).unwrap();
    let mut extra = ready(owner.recv::<Loan<16>>()).unwrap();
    capture("00-bootstrap-all-four-received", false);

    // The complete original child includes Extra16. The actual returned13
    // value is retained for D; no new value or source invocation is created.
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
    capture("01-original-child-including-extra-complete", false);

    // Keep the independent head retirements at their original boundaries.
    ready(owner.send::<Loan<11>>(head)).unwrap();
    capture("02-head11-return-queued", false);
    let retired_head = ready(issuer.recv::<Loan<11>>()).unwrap();
    capture("03-head11-return-received", false);

    ready(later.send::<LaterStart>(&10)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 10);
    capture("04-later-start-received", false);
    ready(later.send::<LaterRate>(&11)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterRate>()).unwrap(), 11);
    ready(foreign.send::<LaterRateReply>(&12)).unwrap();
    assert_eq!(ready(later.recv::<LaterRateReply>()).unwrap(), 12);
    capture("05-later-rate-received", false);
    ready(owner.send::<Loan<15>>(later)).unwrap();
    capture("06-head15-return-queued", false);
    let retired_later = ready(issuer.recv::<Loan<15>>()).unwrap();
    capture("07-head15-return-received", false);

    ready(owner.send::<Loan<16>>(extra)).unwrap();
    capture("08-used16-loan-queued", false);
    let foreign_extra = ready(other_borrower.recv::<Loan<16>>()).unwrap();
    capture("09-used16-received-by-actor4", false);
    ready(sink.send::<Loan<13>>(returned)).unwrap();
    capture("10-head13-loan-queued", false);
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    capture("11-head13-received-by-actor3", false);
    assert!(network.queue_is_empty());

    // This is the sole deliberate schedule difference from the fresh-Trial
    // cases: call D's original LaterReply directly, without trying Trial.
    capture("12-before-original-later-reply-without-new-trial", false);
    ready(resource.send::<LaterReply>(&31)).unwrap();
    capture("13-later-reply-queued", false);
    assert_eq!(ready(sink.recv::<LaterReply>()).unwrap(), 31);
    capture("14-later-reply-received", false);
    assert!(network.queue_is_empty());

    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    capture("15-later13-return-queued", false);
    let returned_resource = ready(sink.recv::<Loan<13>>()).unwrap();
    capture("16-later13-return-received", false);
    assert!(network.queue_is_empty());
    ready(other_borrower.send::<Loan<16>>(foreign_extra)).unwrap();
    capture("17-later16-return-queued", false);
    let returned_extra = ready(owner.recv::<Loan<16>>()).unwrap();
    capture("18-later16-return-received", false);
    assert!(network.queue_is_empty());

    // Original terminal operations only. UsedSteps intentionally has no
    // final Loan16; the actual returned16 remains owned at actor1.
    ready(owner.send::<Stop>(&-1)).unwrap();
    capture("19-stop-queued", false);
    assert_eq!(ready(other_borrower.recv::<Stop>()).unwrap(), -1);
    capture("20-stop-received", false);
    ready(owner.send::<Loan<13>>(returned_resource)).unwrap();
    capture("21-final13-return-queued", false);
    let retired_resource = ready(issuer.recv::<Loan<13>>()).unwrap();
    capture("22-final13-return-received", false);
    ready(owner.send::<Loan<12>>(sink)).unwrap();
    capture("23-final12-return-queued", false);
    let retired_sink = ready(issuer.recv::<Loan<12>>()).unwrap();
    capture("24-final12-return-received", false);

    // These are the actual values returned by the real receives above.
    // Keep all five alive until the final observation, before any teardown.
    let actual_returned_values: (
        Endpoint<'_, 11>,
        Endpoint<'_, 15>,
        Endpoint<'_, 13>,
        Endpoint<'_, 12>,
        Endpoint<'_, 16>,
    ) = (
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
        24,
        "one actual sender publication for each original message"
    );
    assert_eq!(
        actual
            .iter()
            .filter(|row| row.id() == tap::ENDPOINT_RECV)
            .count(),
        24,
        "one actual receiver commit for each original message"
    );
    records.set(actual);
    capture("25-all-original-operations-complete", true);
    std::hint::black_box(&actual_returned_values);
    std::println!(
        "USED_KEY_NO_FRESH complete=true original_messages=24 sender_commits=24 receiver_commits=24 retired_actual_roles=11,15,13,12 returned_actual_role16_held=true queue_empty=true source_execution_qualified=false"
    );
}
