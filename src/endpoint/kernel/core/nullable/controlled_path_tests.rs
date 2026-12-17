//! Runtime child of core/nullable/tests.rs for the original nullable_full.
//! Three bootstrap loans, two reviews, three actual retirement arms and the
//! original seal/returns are checked through public minimum-zero projection.
use super::{
    Context, Endpoint, Future, Poll, SessionId, SessionKitStorage, TestTransport, Waker, g, pin,
    ready,
};

type Loan<'r, const R: u8> = g::Msg<47, Endpoint<'r, R>>;
type Request = g::Msg<100, u32>;
type Publication = g::Msg<101, u32>;
type Passed = g::Msg<102, u32>;
type Failed = g::Msg<103, u32>;
type CloseA = g::Msg<104, i32>;
type CloseB = g::Msg<105, i32>;
type CloseC = g::Msg<106, i32>;
type Stop = g::Msg<110, i32>;
type Bootstrap = g::Seq<
    g::Send<20, 0, Loan<'static, 10>>,
    g::Seq<g::Send<21, 1, Loan<'static, 11>>, g::Send<22, 0, Loan<'static, 12>>>,
>;
type Body = g::Seq<
    g::Send<10, 11, Request>,
    g::Seq<g::Send<11, 1, Publication>, g::Route<g::Send<11, 12, Passed>, g::Send<11, 12, Failed>>>,
>;
type Closing = g::Route<
    g::Seq<g::Send<10, 0, CloseA>, g::Send<0, 20, Loan<'static, 10>>>,
    g::Route<
        g::Seq<g::Send<10, 0, CloseB>, g::Send<0, 20, Loan<'static, 10>>>,
        g::Seq<g::Send<10, 0, CloseC>, g::Send<0, 20, Loan<'static, 10>>>,
    >,
>;
type Returns = g::Par<g::Send<1, 21, Loan<'static, 11>>, g::Send<0, 22, Loan<'static, 12>>>;
type Steps = g::Seq<
    Bootstrap,
    g::Seq<g::Roll<Body, 0>, g::Seq<Closing, g::Seq<g::Send<0, 11, Stop>, Returns>>>,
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

fn with_fixture(id: u32, run: impl for<'r> FnOnce(Fixture<'r>, &TestTransport)) {
    let source = g::Program::<Steps>::new();
    assert_eq!(g::diagnose(&source), None);
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p10 = crate::runtime::program::project::<10>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p20 = crate::runtime::program::project::<20>(&source);
    let p21 = crate::runtime::program::project::<21>(&source);
    let p22 = crate::runtime::program::project::<22>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(id);
    let mut coordinator = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut head_metadata = rv.enter(session, &p20).unwrap();
    let mut resource_metadata = rv.enter(session, &p21).unwrap();
    let mut sink_metadata = rv.enter(session, &p22).unwrap();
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
    );
}

fn close_request<'r>(arm: u8, head: &mut Endpoint<'r, 10>, coordinator: &mut Endpoint<'r, 0>) {
    match arm {
        0 => {
            ready(head.send::<CloseA>(&-1)).unwrap();
            assert_eq!(ready(coordinator.recv::<CloseA>()).unwrap(), -1);
        }
        1 => {
            ready(head.send::<CloseB>(&-1)).unwrap();
            assert_eq!(ready(coordinator.recv::<CloseB>()).unwrap(), -1);
        }
        2 => {
            ready(head.send::<CloseC>(&-1)).unwrap();
            assert_eq!(ready(coordinator.recv::<CloseC>()).unwrap(), -1);
        }
        _ => panic!("only three original closing alternatives"),
    }
}

fn prior_visit<'r>(
    passed: bool,
    head: &mut Endpoint<'r, 10>,
    resource: &mut Endpoint<'r, 11>,
    owner: &mut Endpoint<'r, 1>,
    sink: &mut Endpoint<'r, 12>,
) {
    ready(head.send::<Request>(&11)).unwrap();
    assert_eq!(ready(resource.recv::<Request>()).unwrap(), 11);
    ready(resource.send::<Publication>(&21)).unwrap();
    assert_eq!(ready(owner.recv::<Publication>()).unwrap(), 21);
    if passed {
        ready(resource.send::<Passed>(&31)).unwrap();
        assert_eq!(ready(sink.recv::<Passed>()).unwrap(), 31);
    } else {
        ready(resource.send::<Failed>(&31)).unwrap();
        assert_eq!(ready(sink.recv::<Failed>()).unwrap(), 31);
    }
}

fn finish<'r>(
    coordinator: &mut Endpoint<'r, 0>,
    owner: &mut Endpoint<'r, 1>,
    resource_metadata: &mut Endpoint<'r, 21>,
    sink_metadata: &mut Endpoint<'r, 22>,
    resource: Endpoint<'r, 11>,
    sink: Endpoint<'r, 12>,
) {
    ready(owner.send::<Loan<11>>(resource)).unwrap();
    let _returned_resource = ready(resource_metadata.recv::<Loan<11>>()).unwrap();
    ready(coordinator.send::<Loan<12>>(sink)).unwrap();
    let _returned_sink = ready(sink_metadata.recv::<Loan<12>>()).unwrap();
}

fn selected_case(passed: bool, closing: u8, old_other_arm: bool) {
    let id = 2700 + u32::from(closing) + 3 * u32::from(passed) + 6 * u32::from(old_other_arm);
    with_fixture(
        id,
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
         network| {
            if old_other_arm {
                prior_visit(!passed, &mut head, &mut resource, &mut owner, &mut sink);
                assert!(network.queue_is_empty());
            }
            ready(head.send::<Request>(&12)).unwrap();
            close_request(closing, &mut head, &mut coordinator);
            // Actual selected nonrepeating SEND and received unique head; a route
            // bit or Close payload alone cannot stand for this operation.
            ready(coordinator.send::<Loan<10>>(head)).unwrap();
            let _retired_head = ready(head_metadata.recv::<Loan<10>>()).unwrap();
            let mut cx = Context::from_waker(Waker::noop());
            {
                let mut stop = pin!(coordinator.send::<Stop>(&-1));
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "Request unreceived"
                );
                assert_eq!(ready(resource.recv::<Request>()).unwrap(), 12);
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "publication absent"
                );
                ready(resource.send::<Publication>(&22)).unwrap();
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "publication queued"
                );
                let publication = ready(owner.offer_incoming()).unwrap();
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "publication staged"
                );
                assert_eq!(ready(publication.recv::<Publication>()).unwrap(), 22);
                assert!(
                    stop.as_mut().poll(&mut cx).is_pending(),
                    "actual review absent"
                );
                if passed {
                    ready(resource.send::<Passed>(&32)).unwrap();
                } else {
                    ready(resource.send::<Failed>(&32)).unwrap();
                }
                assert!(stop.as_mut().poll(&mut cx).is_pending(), "review queued");
                let review = ready(sink.offer_incoming()).unwrap();
                assert!(stop.as_mut().poll(&mut cx).is_pending(), "review staged");
                if passed {
                    assert_eq!(ready(review.recv::<Passed>()).unwrap(), 32);
                } else {
                    assert_eq!(ready(review.recv::<Failed>()).unwrap(), 32);
                }
                assert!(
                    matches!(stop.as_mut().poll(&mut cx), Poll::Ready(Ok(()))),
                    "same original Stop must complete after the actual selected sink"
                );
            }
            assert_eq!(ready(resource.recv::<Stop>()).unwrap(), -1);
            finish(
                &mut coordinator,
                &mut owner,
                &mut resource_metadata,
                &mut sink_metadata,
                resource,
                sink,
            );
            assert!(network.queue_is_empty());
            std::println!(
                "CONTROLLED_PATH complete=true review_passed={passed} closing={closing} old_other_arm={old_other_arm} same_stop=true actual_loans=6"
            );
        },
    );
}

#[test]
fn nullable_controlled_paths_keep_the_original_stop_for_all_six_selected_cases() {
    for passed in [false, true] {
        for closing in 0..3 {
            selected_case(passed, closing, false);
        }
    }
}

#[test]
fn nullable_controlled_paths_do_not_reuse_the_other_review_arms_old_receipt() {
    for passed in [false, true] {
        for closing in 0..3 {
            selected_case(passed, closing, true);
        }
    }
}

#[test]
fn nullable_controlled_paths_zero_work_returns_the_real_head_in_each_closing_arm() {
    for closing in 0..3 {
        with_fixture(
            2720 + u32::from(closing),
            |Fixture {
                 mut coordinator,
                 mut owner,
                 mut head_metadata,
                 mut resource_metadata,
                 mut sink_metadata,
                 mut head,
                 mut resource,
                 sink,
             },
             network| {
                close_request(closing, &mut head, &mut coordinator);
                ready(coordinator.send::<Loan<10>>(head)).unwrap();
                let _retired_head = ready(head_metadata.recv::<Loan<10>>()).unwrap();
                ready(coordinator.send::<Stop>(&-1)).unwrap();
                assert_eq!(ready(resource.recv::<Stop>()).unwrap(), -1);
                finish(
                    &mut coordinator,
                    &mut owner,
                    &mut resource_metadata,
                    &mut sink_metadata,
                    resource,
                    sink,
                );
                assert!(network.queue_is_empty());
                std::println!(
                    "CONTROLLED_PATH complete=true zero_work=true closing={closing} actual_loans=6"
                );
            },
        );
    }
}

#[test]
fn nullable_controlled_paths_do_not_infer_head_retirement_from_a_close_receipt() {
    for closing in 0..3 {
        with_fixture(
            2730 + u32::from(closing),
            |Fixture {
                 mut coordinator,
                 mut owner,
                 mut head,
                 mut resource,
                 mut sink,
                 ..
             },
             network| {
                prior_visit(true, &mut head, &mut resource, &mut owner, &mut sink);
                close_request(closing, &mut head, &mut coordinator);
                assert!(network.queue_is_empty());
                let mut stop = pin!(coordinator.send::<Stop>(&-1));
                let mut cx = Context::from_waker(Waker::noop());
                let mut refusal = "Pending";
                for _ in 0..2 {
                    match stop.as_mut().poll(&mut cx) {
                        Poll::Pending => (),
                        Poll::Ready(Err(error)) => {
                            let actual = std::format!("{error:?}");
                            std::println!("CONTROLLED_PATH closing={closing} actual_stop={actual}");
                            assert!(network.queue_is_empty(), "no Stop frame may be accepted");
                            // The required Loan SEND is on this same owned
                            // view, so this need not be an independent-view
                            // wait. Record its actual documented refusal;
                            // invariant/transport failures are not accepted.
                            if error.is_unavailable() {
                                refusal = "Unavailable";
                            } else {
                                assert_eq!(
                                    actual,
                                    "EndpointError { operation: \"send\", kind: OutOfOrder }"
                                );
                                refusal = "OutOfOrder";
                            }
                            // This is a terminal result of the original call;
                            // do not poll that same completed future again.
                            break;
                        }
                        Poll::Ready(Ok(())) => {
                            panic!("Close receipt cannot replace the real head Loan SEND");
                        }
                    }
                    assert!(network.queue_is_empty(), "no Stop frame may be accepted");
                }
                // Separate intentionally incomplete session; no all-returns claim.
                std::println!(
                    "CONTROLLED_PATH complete=false live_head=true closing={closing} original_stop={refusal} accepted_frames=0"
                );
            },
        );
    }
}
