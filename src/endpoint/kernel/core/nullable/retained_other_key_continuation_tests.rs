//! Actual early Return16 continuation after the earliest fresh-head refusal.
//! The same pending Return16 receive is retained until its real prerequisites.
use super::*;

#[test]
fn nullable_retained_used_key_records_actual_return16_continuation() {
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
    let capture = |name: &str, detail: &str| {
        let checkpoint = rv.tap().checkpoint().expect("actual producer");
        let transport_queue_empty = network.queue_is_empty();
        let actual = records.take();
        super::super::save_later_prefix(
            &projection,
            &actual,
            checkpoint,
            1749,
            "retained-used-key-continuation139",
            name,
            None,
        );
        records.set(actual);
        std::println!(
            "USED_KEY_CONTINUATION session=1749 checkpoint={checkpoint} boundary={name} transport_queue_empty={transport_queue_empty} {detail}"
        );
        if let Some(directory) = std::env::var_os("HIBANA_NULLABLE_LATER_CAPTURE_DIR") {
            let path = std::path::Path::new(&directory)
                .join("retained-used-key-continuation139")
                .join(name);
            std::fs::write(
                path.join("poll-observation.txt"),
                std::format!(
                    "session=1749\ncheckpoint={checkpoint}\nboundary={name}\ntransport_queue_empty={transport_queue_empty}\n{detail}\ndiagnostic_only=true\nsource_execution_qualified=false\n"
                ),
            )
            .unwrap();
        }
        checkpoint
    };
    let session = SessionId::new(1749);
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
    capture(
        "00-bootstrap-all-four-received",
        "unchanged original1748 setup",
    );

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
    capture(
        "01-original-child-including-extra-complete",
        "unchanged original1748 setup",
    );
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
    capture(
        "02-used16-received-by-actor4",
        "unchanged original1748 setup",
    );
    ready(sink.send::<Loan<13>>(returned)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    capture(
        "03-head13-received-by-actor3",
        "unchanged original1748 setup",
    );
    assert!(network.queue_is_empty());

    // Read-only source evidence: 16 is a real used view of this same child,
    // with entry owner1. Its actual affine Endpoint remains at actor4 above.
    super::super::super::kernel(&sink, 12, |kernel| {
        let first = super::super::super::event(kernel, 13, 12, 101);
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
    let before = capture("04-before-fresh-head-attempt", "same original1748 prefix");
    let refused = ready(resource.send::<Trial>(&30));
    assert!(matches!(
        refused,
        Err(error) if error.is_unavailable()
    ));
    let after = capture(
        "05-fresh-head-unavailable-before-transport",
        "fresh_send=Unavailable; failed_send_poll_records=0",
    );
    assert!(network.queue_is_empty());
    assert_eq!(used_key_state(&resource), sender_before);
    assert_eq!(used_key_state(&sink), receiver_before);
    let actual = records.take();
    assert_no_refused_send_effects(&actual, before, after);
    records.set(actual);

    // Preserve the distinguishing early Return16 schedule. The actual send
    // may queue before DReply; its receive keeps its own original obligation.
    ready(other_borrower.send::<Loan<16>>(foreign_extra)).unwrap();
    capture(
        "06-early-return16-queued",
        "return16_send=Ready(Ok) before DReply",
    );
    let (returned_resource, returned_extra) = {
        let mut cx = Context::from_waker(Waker::noop());
        let mut receiving16 = pin!(owner.recv::<Loan<16>>());
        assert!(receiving16.as_mut().poll(&mut cx).is_pending());
        capture(
            "07-original-return16-receive-pending",
            "same_return16_receive=Pending",
        );
        ready(resource.send::<LaterReply>(&31)).unwrap();
        assert_eq!(ready(sink.recv::<LaterReply>()).unwrap(), 31);
        capture("08-original-later-reply-received", "dreply_received=true");
        assert!(receiving16.as_mut().poll(&mut cx).is_pending());
        capture(
            "09-same-return16-still-pending",
            "same future; original Return13 remains",
        );
        ready(foreign.send::<Loan<13>>(resource)).unwrap();
        let returned_resource = ready(sink.recv::<Loan<13>>()).unwrap();
        capture(
            "10-original-later13-return-received",
            "actual Return13 received",
        );
        let returned_extra = match receiving16.as_mut().poll(&mut cx) {
            Poll::Ready(Ok(endpoint)) => endpoint,
            Poll::Ready(Err(error)) => panic!("the same actual Return16 receive failed: {error:?}"),
            Poll::Pending => panic!("the same actual Return16 receive must finish"),
        };
        capture(
            "11-same-return16-receive-complete",
            "same_return16_receive=Ready(Ok(actual Endpoint16))",
        );
        (returned_resource, returned_extra)
    };
    assert!(network.queue_is_empty());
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
    capture(
        "12-all-original-operations-complete",
        "complete=true; sender_commits=24; receiver_commits=24; actual16_actor1=true",
    );
    std::hint::black_box(&actual_returned_values);
    std::println!(
        "USED_KEY_CONTINUATION fresh_send=Unavailable failed_send_poll_records=0 cursor_and_generations_unchanged=true same_actual_return16_future=true complete=true sender_commits=24 receiver_commits=24 actual16_actor1=true queue_empty=true source_execution_qualified=false"
    );
}
