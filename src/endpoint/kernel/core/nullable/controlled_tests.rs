//! Actual runtime fixture for the exact ControlledReceipt03 source.
//! Public projection must pass the complete diagnostic, image and source-order
//! checks before actual runtime calls.

use super::{
    Context, Endpoint, Future, Poll, SessionId, SessionKitStorage, TestTransport, Waker, g, kernel,
    park_accepted, pin, publish_accepted, ready,
};

type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
type Request = g::Msg<100, u32>;
type Reply = g::Msg<101, u32>;
type Stop = g::Msg<102, i32>;
type Body = g::Seq<g::Send<10, 11, Request>, g::Send<11, 12, Reply>>;
type Bootstrap = g::Seq<
    g::Send<20, 0, Loan<'static, 10>>,
    g::Seq<g::Send<21, 1, Loan<'static, 11>>, g::Send<22, 0, Loan<'static, 12>>>,
>;
type Returns = g::Par<g::Send<1, 21, Loan<'static, 11>>, g::Send<0, 22, Loan<'static, 12>>>;
type Steps = g::Seq<
    Bootstrap,
    g::Seq<
        g::Roll<Body, 0>,
        g::Seq<g::Send<0, 20, Loan<'static, 10>>, g::Seq<g::Send<0, 11, Stop>, Returns>>,
    >,
>;

struct Fixture<'r> {
    coordinator: Endpoint<'r, 0>,
    owner: Endpoint<'r, 1>,
    head_metadata: Endpoint<'r, 20>,
    resource_metadata: Endpoint<'r, 21>,
    sink_metadata: Endpoint<'r, 22>,
    head: Endpoint<'r, 10>,
    resource: Endpoint<'r, 11>,
    sink: Endpoint<'r, 12>,
}

fn with_fixture(case: &str, run: impl for<'r> FnOnce(Fixture<'r>, &TestTransport, &dyn Fn(&str))) {
    let source = g::Program::<Steps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p10 = crate::runtime::program::project::<10>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p20 = crate::runtime::program::project::<20>(&source);
    let p21 = crate::runtime::program::project::<21>(&source);
    let p22 = crate::runtime::program::project::<22>(&source);
    let projection: std::vec::Vec<_> = crate::runtime::tap::projected(&p0).collect();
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
    rv.observe(&observe);
    let capture = |name: &str| {
        let checkpoint = rv.tap().checkpoint().expect("actual original producer");
        let actual = records.take();
        super::later::save_terminal_prefix(&projection, &actual, checkpoint, 1714, case, name);
        records.set(actual);
    };
    let session = SessionId::new(1714);
    let mut coordinator = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut head_metadata = rv.enter(session, &p20).unwrap();
    let mut resource_metadata = rv.enter(session, &p21).unwrap();
    let mut sink_metadata = rv.enter(session, &p22).unwrap();
    // The original normalization issues10/11/12 at20/21/22. Attach those
    // actual issuers before requesting their affine subordinate values.
    let head = rv.enter(session, &p10).unwrap();
    let resource = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    ready(head_metadata.send::<Loan<10>>(head)).unwrap();
    let head = ready(coordinator.recv::<Loan<10>>()).unwrap();
    ready(resource_metadata.send::<Loan<11>>(resource)).unwrap();
    let resource = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(sink_metadata.send::<Loan<12>>(sink)).unwrap();
    let sink = ready(coordinator.recv::<Loan<12>>()).unwrap();
    assert!(network.queue_is_empty());
    capture("00-bootstrap-received");
    run(
        Fixture {
            coordinator,
            owner,
            head_metadata,
            resource_metadata,
            sink_metadata,
            head,
            resource,
            sink,
        },
        &network,
        &capture,
    );
}

fn finish<'r>(
    coordinator: &mut Endpoint<'r, 0>,
    owner: &mut Endpoint<'r, 1>,
    resource_metadata: &mut Endpoint<'r, 21>,
    sink_metadata: &mut Endpoint<'r, 22>,
    resource: Endpoint<'r, 11>,
    sink: Endpoint<'r, 12>,
    capture: &dyn Fn(&str),
) {
    ready(owner.send::<Loan<11>>(resource)).unwrap();
    capture("90-resource11-return-sent");
    let _returned = ready(resource_metadata.recv::<Loan<11>>()).unwrap();
    capture("91-resource11-return-received");
    ready(coordinator.send::<Loan<12>>(sink)).unwrap();
    capture("92-sink12-return-sent");
    let _returned = ready(sink_metadata.recv::<Loan<12>>()).unwrap();
    capture("93-sink12-return-received");
}

#[test]
fn nullable_controlled_receipt_zero_requires_the_actual_wire_receive() {
    with_fixture(
        "controlled-zero",
        |Fixture {
             mut coordinator,
             mut owner,
             mut head_metadata,
             mut resource_metadata,
             mut sink_metadata,
             head,
             mut resource,
             sink,
         },
         network,
         capture| {
            let mut cx = Context::from_waker(Waker::noop());
            // The preview borrows owner1 only; it does not move still-needed11.
            // A typed Send future cannot own11 while its real Stop receive uses11.
            {
                let mut returning = pin!(owner.offer_with_send::<Loan<11>>());
                assert!(returning.as_mut().poll(&mut cx).is_pending());
                capture("01-return-preview-pending-before-head-retirement");
                ready(coordinator.send::<Loan<10>>(head)).unwrap();
                capture("02-head10-return-sent");
                let _retired = ready(head_metadata.recv::<Loan<10>>()).unwrap();
                capture("03-head10-return-received");
                assert!(returning.as_mut().poll(&mut cx).is_pending());
                capture("04-same-return-preview-pending-before-stop");
                ready(coordinator.send::<Stop>(&-1)).unwrap();
                capture("05-stop-sent");
                assert!(
                    returning.as_mut().poll(&mut cx).is_pending(),
                    "queued is not received"
                );
                capture("06-same-return-preview-pending-queued-stop");
                let branch = ready(resource.offer_incoming()).unwrap();
                capture("07-stop-staged");
                assert!(
                    returning.as_mut().poll(&mut cx).is_pending(),
                    "staged is not committed"
                );
                capture("08-same-return-preview-pending-staged-stop");
                assert_eq!(ready(branch.recv::<Stop>()).unwrap(), -1);
                capture("09-stop-received");
                let branch = match returning.as_mut().poll(&mut cx) {
                    Poll::Ready(Ok(branch)) => branch,
                    Poll::Ready(Err(error)) => {
                        panic!("same original return preview failed: {error:?}")
                    }
                    Poll::Pending => {
                        panic!("same original return preview stayed pending after real seal")
                    }
                };
                capture("10-same-return-preview-ready");
                // Dropping metadata-only authority does not publish a Loan.
                drop(branch);
                capture("11-preview-dropped-without-loan");
            }
            finish(
                &mut coordinator,
                &mut owner,
                &mut resource_metadata,
                &mut sink_metadata,
                resource,
                sink,
                capture,
            );
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_controlled_receipt_retains_the_original_stop_until_real_body_drain() {
    with_fixture(
        "controlled-active",
        |Fixture {
             mut coordinator,
             mut owner,
             mut head_metadata,
             mut resource_metadata,
             mut sink_metadata,
             mut head,
             mut resource,
             mut sink,
         },
         network,
         capture| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(head.send::<Request>(&1)).unwrap();
            capture("01-request-sent-unreceived");
            ready(coordinator.send::<Loan<10>>(head)).unwrap();
            capture("02-head10-return-sent");
            let _retired = ready(head_metadata.recv::<Loan<10>>()).unwrap();
            capture("03-head10-return-received");
            {
                let mut stop = pin!(coordinator.send::<Stop>(&-1));
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "actual Request still unreceived"
                );
                capture("04-original-stop-pending-unreceived-request");
                assert_eq!(ready(resource.recv::<Request>()).unwrap(), 1);
                capture("05-request-received");
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                capture("06-same-stop-pending-unsent-reply");
                ready(resource.send::<Reply>(&2)).unwrap();
                capture("07-reply-sent");
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "accepted Reply is not its sink"
                );
                capture("08-same-stop-pending-queued-reply");
                let reply = ready(sink.offer_incoming()).unwrap();
                capture("09-reply-staged");
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "staged Reply is not its sink"
                );
                capture("10-same-stop-pending-staged-reply");
                assert_eq!(ready(reply.recv::<Reply>()).unwrap(), 2);
                capture("11-actual-sink-reply-received");
                assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
                capture("12-same-stop-sent");
            }
            assert_eq!(ready(resource.recv::<Stop>()).unwrap(), -1);
            capture("13-stop-received");
            finish(
                &mut coordinator,
                &mut owner,
                &mut resource_metadata,
                &mut sink_metadata,
                resource,
                sink,
                capture,
            );
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_controlled_receipt_does_not_reuse_first_visit_credit_for_a_second_request() {
    with_fixture(
        "controlled-second-request",
        |Fixture {
             mut coordinator,
             mut owner,
             mut head_metadata,
             mut resource_metadata,
             mut sink_metadata,
             mut head,
             mut resource,
             mut sink,
         },
         network,
         capture| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(head.send::<Request>(&1)).unwrap();
            assert_eq!(ready(resource.recv::<Request>()).unwrap(), 1);
            ready(resource.send::<Reply>(&2)).unwrap();
            assert_eq!(ready(sink.recv::<Reply>()).unwrap(), 2);
            capture("01-first-body-complete");
            network.pause_send(10);
            {
                let mut request = pin!(head.send::<Request>(&3));
                assert!(request.as_mut().poll(&mut cx).is_pending());
                assert!(network.paused_send_is_waiting(10));
                capture("02-second-request-transport-paused");
                network.resume_send();
                park_accepted(&coordinator, 10);
                capture("03-second-request-accepted-unpublished");
                kernel(&coordinator, 0, |kernel| {
                    assert!(
                        kernel.nullable_pending_reset_overlaps(3..5),
                        "same accepted prepared second visit masks old completion"
                    );
                });
                capture("04-second-request-old-credit-masked");
                publish_accepted(&coordinator, 10);
                capture("05-second-request-published");
                // This helper executes the original send's real completion
                // half. Its retained frontend must now release its finished
                // lease on drop, as in the other unpublished-send fixtures;
                // polling that already-completed kernel send again is invalid.
            }
            ready(coordinator.send::<Loan<10>>(head)).unwrap();
            capture("06-head10-return-sent");
            let _retired = ready(head_metadata.recv::<Loan<10>>()).unwrap();
            capture("07-head10-return-received");
            {
                let mut stop = pin!(coordinator.send::<Stop>(&-1));
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                capture("08-original-stop-pending-current-request");
                assert_eq!(ready(resource.recv::<Request>()).unwrap(), 3);
                capture("09-current-request-received");
                ready(resource.send::<Reply>(&4)).unwrap();
                capture("10-current-reply-sent");
                assert!(stop.as_mut().poll(&mut cx).is_pending());
                capture("11-same-stop-pending-current-reply");
                assert_eq!(ready(sink.recv::<Reply>()).unwrap(), 4);
                capture("12-current-sink-reply-received");
                assert!(matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
                capture("13-same-stop-sent");
            }
            assert_eq!(ready(resource.recv::<Stop>()).unwrap(), -1);
            capture("14-stop-received");
            finish(
                &mut coordinator,
                &mut owner,
                &mut resource_metadata,
                &mut sink_metadata,
                resource,
                sink,
                capture,
            );
            assert!(network.queue_is_empty());
        },
    );
}
