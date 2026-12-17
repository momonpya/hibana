//! Runtime qualification of nullable sources through public projection.
//! The constructor preserves DIAGNOSTIC and SOURCE_ORDER_VALID.
//! Every progress fact below comes
//! from a real Endpoint call. A test-only publication pause retains the exact
//! prepared plan after a real accepted transport call, never invented credit.

use super::*;
use crate::{
    Endpoint,
    endpoint::{carrier::OperationRegion, kernel::ResidentActor},
    g,
    runtime::{SessionKitStorage, ids::SessionId},
    test_support::transport::TestTransport,
};
use core::{
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};

#[path = "terminal_tests.rs"]
mod terminal;

#[path = "controlled_tests.rs"]
mod controlled;

#[path = "controlled_path_tests.rs"]
mod controlled_paths;

#[path = "resolver_capture_tests.rs"]
mod resolver_capture;

#[path = "alternative_heads_tests.rs"]
mod alternative_heads;

#[path = "dep14_tests.rs"]
mod dep14;

#[path = "later_tests.rs"]
mod later;

type Loan<'r> = g::Msg<30, Endpoint<'r, 10>>;
type SeedLoan<'r> = g::Msg<31, Endpoint<'r, 11>>;
type Seed = g::Msg<40, u32>;
type Request = g::Msg<41, u32>;
type Permit = g::Msg<42, u32>;
type Loaded = g::Msg<43, u32>;
type Suffix = g::Msg<44, u32>;
type Tail = g::Msg<45, u32>;
type Head = g::Msg<46, u32>;
type Use = g::Msg<47, u32>;
type Reply = g::Msg<48, u32>;

type Body = g::Seq<
    g::Send<11, 2, Seed>,
    g::Seq<
        g::Send<2, 10, Request>,
        g::Seq<
            g::Send<10, 2, Permit>,
            g::Seq<g::Send<2, 10, Loaded>, g::Seq<g::Send<2, 3, Suffix>, g::Send<10, 2, Tail>>>,
        >,
    >,
>;
type Continuation = g::Seq<
    g::Send<1, 4, Head>,
    g::Seq<
        g::Send<1, 4, Loan<'static>>,
        g::Seq<g::Send<10, 2, Use>, g::Seq<g::Send<2, 10, Reply>, g::Send<4, 1, Loan<'static>>>>,
    >,
>;
type Steps = g::Seq<
    g::Send<0, 1, Loan<'static>>,
    g::Seq<
        g::Send<0, 1, SeedLoan<'static>>,
        g::Seq<
            g::Roll<Body, 0>,
            g::Seq<
                g::Roll<Continuation>,
                g::Seq<g::Send<1, 0, Loan<'static>>, g::Send<1, 0, SeedLoan<'static>>>,
            >,
        >,
    >,
>;

// The fixture only stores real affine values between explicit calls. These
// fields never select a protocol branch or authorize a kernel operation.
struct Fixture<'r> {
    issuer: Endpoint<'r, 0>,
    owner: Endpoint<'r, 1>,
    peer: Endpoint<'r, 2>,
    observer: Endpoint<'r, 3>,
    borrower: Endpoint<'r, 4>,
    resource: Endpoint<'r, 10>,
    seed: Endpoint<'r, 11>,
}

fn ready<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("expected this exact scheduled call to complete in one poll"),
    }
}

fn with_fixture(run: impl for<'r> FnOnce(Fixture<'r>, &TestTransport)) {
    let source = g::Program::<Steps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p10 = crate::runtime::program::project::<10>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(1710);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let peer = rv.enter(session, &p2).unwrap();
    let observer = rv.enter(session, &p3).unwrap();
    let borrower = rv.enter(session, &p4).unwrap();
    let resource = rv.enter(session, &p10).unwrap();
    let seed = rv.enter(session, &p11).unwrap();
    ready(issuer.send::<Loan>(resource)).unwrap();
    let resource = ready(owner.recv::<Loan>()).unwrap();
    ready(issuer.send::<SeedLoan>(seed)).unwrap();
    let seed = ready(owner.recv::<SeedLoan>()).unwrap();
    assert!(network.queue_is_empty());
    run(
        Fixture {
            issuer,
            owner,
            peer,
            observer,
            borrower,
            resource,
            seed,
        },
        &network,
    );
}

fn kernel<'r, const ROLE: u8, R>(
    retained: &Endpoint<'r, ROLE>,
    view: u8,
    inspect: impl FnOnce(&mut OperationKernel<'_, 'r, TestTransport>) -> R,
) -> R {
    // SAFETY: the retained affine Endpoint pins this exact TestTransport actor.
    // This helper is called only between polls; the exclusive actor lease
    // protects access even when another view retains a pending public future.
    let actor = unsafe {
        retained
            .owner
            .ptr
            .as_ref()
            .actor()
            .cast::<ResidentActor<'r, TestTransport>>()
            .as_ref()
    };
    let mut lease = actor.context.try_operation_lease().expect("between polls");
    actor.with_kernel(
        &mut lease,
        actor.views.get(view).expect("actual resident view"),
        OperationRegion::WHOLE,
        inspect,
    )
}

fn event(kernel: &OperationKernel<'_, '_, TestTransport>, from: u8, to: u8, label: u8) -> usize {
    (0..kernel.context.program.columns.atom_count())
        .find(|&index| {
            let atom = kernel.context.program.event_atom_at(index);
            atom.from == from && atom.to == to && atom.label == label
        })
        .expect("one exact original source event")
}

/// Pause exactly between real transport acceptance and publication. The
/// original public future, original send state and original prepared plan are
/// retained. No source row, selected arm, owner, epoch or return bit is changed.
fn park_accepted<'r, const ROLE: u8>(retained: &Endpoint<'r, ROLE>, view: u8) {
    use crate::endpoint::kernel::core::SendKernelEndpoint;
    kernel(retained, view, |kernel| {
        let state = core::mem::replace(&mut kernel.operation.pending_io, PendingIo::Empty);
        let PendingIo::Send(SendState::Sending { mut pending }) = state else {
            panic!("the original public call must already have prepared its real send");
        };
        assert!(!pending.transport.acceptance_may_be_unpublished());
        assert!(
            !pending
                .commit_plan
                .as_ref()
                .unwrap()
                .proof
                .progress
                .body_reentry()
                .is_none(),
            "this must be the actual second invocation's prepared reset"
        );
        assert!(matches!(
            kernel.revalidate_send_kernel(&mut pending),
            Poll::Ready(Ok(()))
        ));
        let plan = match kernel
            .poll_send_pending_kernel(&mut pending, &mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Ok(plan)) => plan,
            Poll::Ready(Err(error)) => panic!("actual accepted boundary failed: {error:?}"),
            Poll::Pending => panic!("test transport must have been resumed"),
        };
        assert!(pending.transport.acceptance_may_be_unpublished());
        assert!(pending.commit_plan.is_none());
        pending.commit_plan = Some(plan);
        kernel.operation.pending_io = PendingIo::Send(SendState::Sending { pending });
    });
}

// The production send loop publishes immediately after acceptance; it never
// polls an Accepted transport a second time. Resume that exact completion
// half, then let the still-retained frontend future release its finished lease.
fn publish_accepted<'r, const ROLE: u8>(retained: &Endpoint<'r, ROLE>, view: u8) {
    use crate::endpoint::kernel::core::SendKernelEndpoint;
    kernel(retained, view, |kernel| {
        let state = core::mem::replace(&mut kernel.operation.pending_io, PendingIo::Empty);
        let PendingIo::Send(SendState::Sending { mut pending }) = state else {
            panic!("original accepted send state");
        };
        assert!(pending.transport.acceptance_may_be_unpublished());
        let plan = pending.commit_plan.take().expect("same accepted plan");
        let _outcome = kernel.finish_send_after_transport_kernel(plan);
        kernel.operation.pending_io = PendingIo::Send(SendState::Done);
    });
}

fn borrowed<'r>(borrower: &mut Endpoint<'r, 4>) -> Endpoint<'r, 10> {
    let result = ready(borrower.recv::<Loan>());
    match result {
        Ok(resource) => resource,
        Err(error) => {
            kernel(borrower, 4, |kernel| {
                for index in 0..kernel.progress.cursor.local_steps_len() {
                    let Some(meta) = kernel.progress.cursor.try_recv_meta_at(index) else {
                        continue;
                    };
                    std::eprintln!(
                        "borrower recv row={index} source={} label={} logical={} done={} admission={:?}",
                        meta.eff_index.dense_ordinal(),
                        meta.label,
                        meta.logical_role,
                        kernel
                            .progress
                            .cursor
                            .node_event_done_for_lane(index, meta.lane),
                        kernel.recv_event_enabled(index, meta.into())
                    );
                }
                std::eprintln!(
                    "borrower candidates={:?}",
                    kernel
                        .progress
                        .cursor
                        .receive_candidates(4, 30)
                        .collect::<std::vec::Vec<_>>()
                );
            });
            panic!("actual loan receiver failed: {error:?}");
        }
    }
}

fn loaded(resource: &mut Endpoint<'_, 10>, peer: &mut Endpoint<'_, 2>, value: u32) {
    ready(peer.send::<Request>(&value)).unwrap();
    assert_eq!(ready(resource.recv::<Request>()).unwrap(), value);
    ready(resource.send::<Permit>(&value)).unwrap();
    assert_eq!(ready(peer.recv::<Permit>()).unwrap(), value);
    ready(peer.send::<Loaded>(&value)).unwrap();
    assert_eq!(ready(resource.recv::<Loaded>()).unwrap(), value);
}

fn tail(
    resource: &mut Endpoint<'_, 10>,
    peer: &mut Endpoint<'_, 2>,
    observer: &mut Endpoint<'_, 3>,
    value: u32,
) {
    ready(peer.send::<Suffix>(&value)).unwrap();
    assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), value);
    ready(resource.send::<Tail>(&value)).unwrap();
    assert_eq!(ready(peer.recv::<Tail>()).unwrap(), value);
}

fn continuation_after_head<'r>(
    owner: &mut Endpoint<'r, 1>,
    borrower: &mut Endpoint<'r, 4>,
    peer: &mut Endpoint<'r, 2>,
    resource: Endpoint<'r, 10>,
    value: u32,
) -> Endpoint<'r, 10> {
    ready(owner.send::<Loan>(resource)).unwrap();
    let mut resource = borrowed(borrower);
    ready(resource.send::<Use>(&value)).unwrap();
    assert_eq!(ready(peer.recv::<Use>()).unwrap(), value);
    ready(peer.send::<Reply>(&value)).unwrap();
    assert_eq!(ready(resource.recv::<Reply>()).unwrap(), value);
    ready(borrower.send::<Loan>(resource)).unwrap();
    ready(owner.recv::<Loan>()).unwrap()
}

fn retire<'r>(
    issuer: &mut Endpoint<'r, 0>,
    owner: &mut Endpoint<'r, 1>,
    resource: Endpoint<'r, 10>,
    seed: Endpoint<'r, 11>,
) {
    ready(owner.send::<Loan>(resource)).unwrap();
    let _resource = ready(issuer.recv::<Loan>()).unwrap();
    ready(owner.send::<SeedLoan>(seed)).unwrap();
    let _seed = ready(issuer.recv::<SeedLoan>()).unwrap();
}

#[test]
fn nullable_zero_then_late_first_entry_keeps_one_original_waiter_until_actual_return() {
    with_fixture(
        |Fixture {
             mut issuer,
             mut owner,
             mut peer,
             mut observer,
             mut borrower,
             mut resource,
             mut seed,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            {
                // An empty service listener is not accepted incoming work.
                let mut listener = pin!(resource.offer_incoming());
                assert!(listener.as_mut().poll(&mut cx).is_pending());
                ready(owner.send::<Head>(&1)).unwrap();
                assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 1);
                assert!(listener.as_mut().poll(&mut cx).is_pending());
            }
            {
                let mut first = pin!(seed.send::<Seed>(&7));
                assert!(first.as_mut().poll(&mut cx).is_pending());
                assert!(network.queue_is_empty());
                ready(owner.send::<Loan>(resource)).unwrap();
                assert!(first.as_mut().poll(&mut cx).is_pending());
                let mut borrowed = borrowed(&mut borrower);
                assert!(first.as_mut().poll(&mut cx).is_pending());
                ready(borrowed.send::<Use>(&9)).unwrap();
                assert_eq!(ready(peer.recv::<Use>()).unwrap(), 9);
                ready(peer.send::<Reply>(&9)).unwrap();
                assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 9);
                ready(borrower.send::<Loan>(borrowed)).unwrap();
                assert!(
                    first.as_mut().poll(&mut cx).is_pending(),
                    "queued return is not receipt"
                );
                resource = ready(owner.recv::<Loan>()).unwrap();
                assert!(matches!(first.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
            }
            assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 7);
            loaded(&mut resource, &mut peer, 11);
            tail(&mut resource, &mut peer, &mut observer, 13);
            retire(&mut issuer, &mut owner, resource, seed);
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_partial_first_load_waits_for_actual_input_and_keeps_the_independent_suffix() {
    with_fixture(
        |Fixture {
             mut issuer,
             mut owner,
             mut peer,
             mut observer,
             mut borrower,
             mut resource,
             mut seed,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(seed.send::<Seed>(&1)).unwrap();
            assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 1);
            {
                let mut head = pin!(owner.send::<Head>(&2));
                assert!(head.as_mut().poll(&mut cx).is_pending());
                ready(peer.send::<Request>(&3)).unwrap();
                assert_eq!(ready(resource.recv::<Request>()).unwrap(), 3);
                ready(resource.send::<Permit>(&4)).unwrap();
                assert_eq!(ready(peer.recv::<Permit>()).unwrap(), 4);
                assert!(
                    head.as_mut().poll(&mut cx).is_pending(),
                    "permit is not Loaded receipt"
                );
                ready(peer.send::<Loaded>(&5)).unwrap();
                let incoming = ready(resource.offer_incoming()).unwrap();
                assert!(
                    head.as_mut().poll(&mut cx).is_pending(),
                    "staged ingress is not a receipt"
                );
                assert_eq!(ready(incoming.recv::<Loaded>()).unwrap(), 5);
                assert!(matches!(head.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
            }
            assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 2);
            ready(owner.send::<Loan>(resource)).unwrap();
            let mut borrowed = borrowed(&mut borrower);
            ready(peer.send::<Suffix>(&6)).unwrap();
            assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 6);
            ready(borrowed.send::<Use>(&7)).unwrap();
            assert_eq!(ready(peer.recv::<Use>()).unwrap(), 7);
            ready(peer.send::<Reply>(&8)).unwrap();
            assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 8);
            ready(borrower.send::<Loan>(borrowed)).unwrap();
            resource = ready(owner.recv::<Loan>()).unwrap();
            {
                // Permanent retirement must also discharge the remaining outgoing
                // R use. The same owned-send offer waits without consuming R.
                let mut retirement = pin!(owner.offer());
                assert!(retirement.as_mut().poll(&mut cx).is_pending());
                ready(resource.send::<Tail>(&9)).unwrap();
                assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 9);
                let branch = match retirement.as_mut().poll(&mut cx) {
                    Poll::Ready(Ok(branch)) => branch,
                    Poll::Ready(Err(error)) => {
                        panic!("retirement failed after actual final use: {error:?}")
                    }
                    Poll::Pending => panic!("actual final R use must release retirement"),
                };
                ready(branch.send::<Loan>(resource)).unwrap();
            }
            let _resource = ready(issuer.recv::<Loan>()).unwrap();
            ready(owner.send::<SeedLoan>(seed)).unwrap();
            let _seed = ready(issuer.recv::<SeedLoan>()).unwrap();
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_actual_partial_capture_retains_the_original_projection_and_producer_prefix() {
    use crate::runtime::tap::TapEvent;
    use std::vec::Vec;

    let source = g::Program::<Steps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p10 = crate::runtime::program::project::<10>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let projection: Vec<_> = crate::runtime::tap::projected(&p1).collect();
    let records = core::cell::Cell::new(Vec::<TapEvent>::new());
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
    // Observation is installed before every attachment and operation. It
    // only copies emitted records and does not influence protocol progress.
    rv.observe(&observe);
    let capture = |name: &str| {
        let checkpoint = rv.tap().checkpoint().expect("unexhausted real producer");
        let actual = records.take();
        assert_eq!(actual.len(), checkpoint as usize);
        assert!(
            actual
                .iter()
                .enumerate()
                .all(|(ordinal, event)| event.ts() == ordinal as u32)
        );
        if let Some(directory) = std::env::var_os("HIBANA_NULLABLE_CAPTURE_DIR") {
            let path = std::path::Path::new(&directory).join(name);
            std::fs::create_dir_all(&path).unwrap();
            for (file, events) in [("projection.tap", &projection), ("capture.tap", &actual)] {
                let bytes: Vec<_> = events
                    .iter()
                    .flat_map(|&event| <[u8; 16]>::from(event))
                    .collect();
                std::fs::write(path.join(file), bytes).unwrap();
            }
            std::fs::write(
                path.join("checkpoint.json"),
                std::format!(
                    "{{\"projection_records\":{},\"capture_records\":{},\"checkpoint\":{},\"physical_effects\":0,\"session\":1711,\"scope\":\"actual nullable prefix; terminal source returns not executed; no session completion claim\"}}\n",
                    projection.len(), actual.len(), checkpoint,
                ),
            )
            .unwrap();
        }
        records.set(actual);
    };
    let session = SessionId::new(1711);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut peer = rv.enter(session, &p2).unwrap();
    let mut observer = rv.enter(session, &p3).unwrap();
    let mut borrower = rv.enter(session, &p4).unwrap();
    let resource = rv.enter(session, &p10).unwrap();
    let seed = rv.enter(session, &p11).unwrap();
    ready(issuer.send::<Loan>(resource)).unwrap();
    let mut resource = ready(owner.recv::<Loan>()).unwrap();
    ready(issuer.send::<SeedLoan>(seed)).unwrap();
    let mut seed = ready(owner.recv::<SeedLoan>()).unwrap();
    capture("00-zero");
    ready(seed.send::<Seed>(&1)).unwrap();
    assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 1);
    ready(peer.send::<Request>(&2)).unwrap();
    assert_eq!(ready(resource.recv::<Request>()).unwrap(), 2);
    ready(resource.send::<Permit>(&3)).unwrap();
    assert_eq!(ready(peer.recv::<Permit>()).unwrap(), 3);
    capture("01-partial-before-loaded");
    ready(peer.send::<Loaded>(&4)).unwrap();
    assert_eq!(ready(resource.recv::<Loaded>()).unwrap(), 4);
    ready(owner.send::<Head>(&5)).unwrap();
    assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 5);
    ready(owner.send::<Loan>(resource)).unwrap();
    let mut borrowed = borrowed(&mut borrower);
    capture("02-loan-received");
    ready(peer.send::<Suffix>(&6)).unwrap();
    assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 6);
    capture("03-independent-suffix");
    ready(borrowed.send::<Use>(&7)).unwrap();
    assert_eq!(ready(peer.recv::<Use>()).unwrap(), 7);
    ready(peer.send::<Reply>(&8)).unwrap();
    assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 8);
    ready(borrower.send::<Loan>(borrowed)).unwrap();
    capture("04-return-queued");
    resource = ready(owner.recv::<Loan>()).unwrap();
    capture("05-return-received");
    ready(resource.send::<Tail>(&9)).unwrap();
    assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 9);
    assert!(network.queue_is_empty());
    capture("06-tail-received");
    ready(seed.send::<Seed>(&10)).unwrap();
    assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 10);
    ready(peer.send::<Request>(&11)).unwrap();
    assert_eq!(ready(resource.recv::<Request>()).unwrap(), 11);
    ready(resource.send::<Permit>(&12)).unwrap();
    assert_eq!(ready(peer.recv::<Permit>()).unwrap(), 12);
    capture("07-second-partial-before-loaded");
    ready(peer.send::<Loaded>(&13)).unwrap();
    assert_eq!(ready(resource.recv::<Loaded>()).unwrap(), 13);
    ready(owner.send::<Head>(&14)).unwrap();
    assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 14);
    ready(owner.send::<Loan>(resource)).unwrap();
    let mut borrowed = self::borrowed(&mut borrower);
    capture("08-second-loan-received");
    ready(peer.send::<Suffix>(&15)).unwrap();
    assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 15);
    capture("09-second-independent-suffix");
    ready(borrowed.send::<Use>(&16)).unwrap();
    assert_eq!(ready(peer.recv::<Use>()).unwrap(), 16);
    ready(peer.send::<Reply>(&17)).unwrap();
    assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 17);
    ready(borrower.send::<Loan>(borrowed)).unwrap();
    capture("10-second-return-queued");
    resource = ready(owner.recv::<Loan>()).unwrap();
    capture("11-second-return-received");
    ready(resource.send::<Tail>(&18)).unwrap();
    assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 18);
    assert!(network.queue_is_empty());
    capture("12-second-tail-received");
    // These saved checkpoints precede Endpoint destruction and the two
    // unexecuted terminal returns. They are real prefixes, not completion.
}

#[test]
fn nullable_unpublished_second_head_does_not_reuse_the_old_return_bit() {
    with_fixture(
        |Fixture {
             mut issuer,
             mut owner,
             mut peer,
             mut observer,
             mut borrower,
             mut resource,
             mut seed,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(owner.send::<Head>(&1)).unwrap();
            assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 1);
            resource = continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 2);
            network.pause_send(1);
            {
                let mut second = pin!(owner.send::<Head>(&3));
                assert!(second.as_mut().poll(&mut cx).is_pending());
                assert!(network.paused_send_is_waiting(1));
                network.resume_send();
                park_accepted(&seed, 1);
                assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 3);
                kernel(&seed, 11, |kernel| {
                    let departure = event(kernel, 1, 4, 30);
                    let returned = event(kernel, 4, 1, 30);
                    assert!(kernel.nullable_source_row_done(returned, RoleLocalDirection::Recv));
                    assert!(
                        kernel
                            .nullable_interval_active(kernel.nullable_interval(departure).unwrap())
                    );
                });
                {
                    let mut first = pin!(seed.send::<Seed>(&4));
                    assert!(first.as_mut().poll(&mut cx).is_pending());
                    assert!(
                        network.queue_is_empty(),
                        "unpublished H still reserves the actual interval"
                    );
                    publish_accepted(&resource, 1);
                    assert!(first.as_mut().poll(&mut cx).is_pending());
                }
            }
            resource = continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 5);
            ready(seed.send::<Seed>(&6)).unwrap();
            assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 6);
            loaded(&mut resource, &mut peer, 7);
            tail(&mut resource, &mut peer, &mut observer, 8);
            retire(&mut issuer, &mut owner, resource, seed);
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn nullable_unpublished_fresh_body_masks_the_previous_complete_input_catalogue() {
    with_fixture(
        |Fixture {
             mut issuer,
             mut owner,
             mut peer,
             mut observer,
             mut borrower,
             mut resource,
             mut seed,
         },
         network| {
            let mut cx = Context::from_waker(Waker::noop());
            ready(seed.send::<Seed>(&1)).unwrap();
            assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 1);
            loaded(&mut resource, &mut peer, 2);
            tail(&mut resource, &mut peer, &mut observer, 3);
            network.pause_send(11);
            {
                let mut fresh = pin!(seed.send::<Seed>(&4));
                assert!(fresh.as_mut().poll(&mut cx).is_pending());
                assert!(network.paused_send_is_waiting(11));
                network.resume_send();
                park_accepted(&owner, 11);
                assert_eq!(ready(peer.recv::<Seed>()).unwrap(), 4);
                kernel(&owner, 1, |kernel| {
                    let tail = event(kernel, 10, 2, 45);
                    assert!(kernel.nullable_source_row_done(tail, RoleLocalDirection::Send));
                    let source = event(kernel, 11, 2, 40);
                    let body = kernel
                        .context
                        .program
                        .source_roll_containing(source, source + 1)
                        .unwrap();
                    let (first, _, stop) =
                        kernel.context.program.source_scope_bounds(body).unwrap();
                    assert!(kernel.nullable_pending_reset_overlaps(first..stop));
                });
                let mut head = pin!(owner.send::<Head>(&5));
                assert!(head.as_mut().poll(&mut cx).is_pending());
                assert!(
                    network.queue_is_empty(),
                    "old complete rows cannot drain a newly accepted visit"
                );
                publish_accepted(&resource, 11);
                assert!(head.as_mut().poll(&mut cx).is_pending());
                loaded(&mut resource, &mut peer, 6);
                assert!(matches!(head.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
            }
            assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 5);
            resource = continuation_after_head(&mut owner, &mut borrower, &mut peer, resource, 7);
            tail(&mut resource, &mut peer, &mut observer, 8);
            retire(&mut issuer, &mut owner, resource, seed);
            assert!(network.queue_is_empty());
        },
    );
}
