//! Actual resolved-branch captures for core::nullable::tests.
//!
//! This is the existing actual B/C affine fixture with a genuine resolved
//! HeadLeft/HeadRight wire choice. The resolver reads only a Loaded payload
//! actually received by resource10 while physically held by owner1. No
//! workflow state, fabricated observation, Endpoint grant or kernel mutation
//! is used. Public projection retains all constructor, image and source-order
//! checks before these actual Endpoint operations.

use super::ready;
use crate::{
    Endpoint, g,
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        resolver::{DecisionArm, ResolverError, ResolverRef},
        tap::{self, TapEvent},
    },
    test_support::transport::TestTransport,
};
use core::{
    cell::Cell,
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use std::vec::Vec;

type Loan<'r> = g::Msg<30, Endpoint<'r, 10>>;
type SeedLoan<'r> = g::Msg<31, Endpoint<'r, 11>>;
type Seed = g::Msg<40, u32>;
type Request = g::Msg<41, u32>;
type Permit = g::Msg<42, u32>;
type Loaded = g::Msg<43, u32>;
type Suffix = g::Msg<44, u32>;
type Tail = g::Msg<45, u32>;
type HeadLeft = g::Msg<46, u32>;
type Use = g::Msg<47, u32>;
type Reply = g::Msg<48, u32>;
type HeadRight = g::Msg<49, u32>;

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
type LoanCycle = g::Seq<
    g::Send<1, 4, Loan<'static>>,
    g::Seq<g::Send<10, 2, Use>, g::Seq<g::Send<2, 10, Reply>, g::Send<4, 1, Loan<'static>>>>,
>;
// Keep the entire real loan cycle inside each source alternative. A common
// loan after route(HL, HR) would make BOTH heads compatible with that loan;
// neither head would dominate the whole checked C branch. This syntax copy
// adds no extra operation to either actual visit and preserves the ordinary
// H/loan/return interval predicate unchanged.
type Continuation = g::Resolve<
    g::Route<
        g::Seq<g::Send<1, 4, HeadLeft>, LoanCycle>,
        g::Seq<g::Send<1, 4, HeadRight>, LoanCycle>,
    >,
    1716,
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

fn load_actual(
    resource: &mut Endpoint<'_, 10>,
    seed: &mut Endpoint<'_, 11>,
    peer: &mut Endpoint<'_, 2>,
    value: u32,
) -> u32 {
    ready(seed.send::<Seed>(&value)).unwrap();
    assert_eq!(ready(peer.recv::<Seed>()).unwrap(), value);
    ready(peer.send::<Request>(&value)).unwrap();
    assert_eq!(ready(resource.recv::<Request>()).unwrap(), value);
    ready(resource.send::<Permit>(&value)).unwrap();
    assert_eq!(ready(peer.recv::<Permit>()).unwrap(), value);
    ready(peer.send::<Loaded>(&value)).unwrap();
    // The caller receives this payload from its own actual resource10 view;
    // it never copies a different actor's receipt into the resolver policy.
    let received = ready(resource.recv::<Loaded>()).unwrap();
    assert_eq!(received, value);
    received
}

fn suffix_and_tail(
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

#[test]
fn nullable_resolver_refusal_after_a_real_woven_visit_keeps_the_original_capture() {
    let source = g::Program::<Steps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p10 = crate::runtime::program::project::<10>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let projection: Vec<_> = tap::projected(&p1).collect();
    let records = Cell::new(Vec::<TapEvent>::new());
    let observe = |event| {
        let mut prior = records.take();
        prior.push(event);
        records.set(prior);
    };
    let received_load = Cell::new(None::<u32>);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&observe);
    rv.set_resolver(
        &p1,
        ResolverRef::<1716>::decision_state(&received_load, |payload| match payload.get() {
            Some(1) => Ok(DecisionArm::Left),
            Some(2) => Ok(DecisionArm::Right),
            None | Some(_) => Err(ResolverError::unavailable()),
        }),
    )
    .unwrap();
    let capture = |name: &str| {
        // This producer checkpoint is read independently of the saved rows.
        let checkpoint = rv.tap().checkpoint().expect("unexhausted real producer");
        let actual = records.take();
        assert_eq!(actual.len(), checkpoint as usize);
        assert!(
            actual
                .iter()
                .enumerate()
                .all(|(ordinal, event)| event.ts() == ordinal as u32)
        );
        if let Some(directory) = std::env::var_os("HIBANA_NULLABLE_RESOLVER_CAPTURE_DIR") {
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
                    "{{\"projection_records\":{},\"capture_records\":{},\"checkpoint\":{},\"physical_effects\":0,\"session\":1716,\"scope\":\"actual nullable resolver prefix; terminal source returns not executed; no session completion claim\"}}\n",
                    projection.len(), actual.len(), checkpoint,
                ),
            )
            .unwrap();
        }
        records.set(actual);
        checkpoint
    };
    let session = SessionId::new(1716);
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
    assert!(network.queue_is_empty());
    capture("00-zero");

    received_load.set(Some(load_actual(&mut resource, &mut seed, &mut peer, 1)));
    ready(owner.send::<HeadLeft>(&101)).unwrap();
    assert_eq!(ready(borrower.recv::<HeadLeft>()).unwrap(), 101);
    ready(owner.send::<Loan>(resource)).unwrap();
    let mut borrowed = ready(borrower.recv::<Loan>()).unwrap();
    capture("01-first-loan-received");
    ready(peer.send::<Suffix>(&102)).unwrap();
    assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 102);
    ready(borrowed.send::<Use>(&103)).unwrap();
    assert_eq!(ready(peer.recv::<Use>()).unwrap(), 103);
    ready(peer.send::<Reply>(&104)).unwrap();
    assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 104);
    ready(borrower.send::<Loan>(borrowed)).unwrap();
    resource = ready(owner.recv::<Loan>()).unwrap();
    ready(resource.send::<Tail>(&105)).unwrap();
    assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 105);
    assert!(network.queue_is_empty());
    capture("02-first-tail-received");

    // A new real B invocation supplies a different actual application value.
    // The prior C visit has returned10, but cannot supply its old route credit
    // to this later unresolved C invocation.
    received_load.set(Some(load_actual(&mut resource, &mut seed, &mut peer, 0)));
    let before = capture("03-second-loaded-before-refusal");
    assert!(network.queue_is_empty());
    {
        let mut original = pin!(owner.send::<HeadLeft>(&201));
        match original
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(Err(error)) => assert!(error.is_unavailable(), "{error:?}"),
            Poll::Ready(Ok(())) => panic!("the actual zero Loaded value must refuse this new head"),
            Poll::Pending => panic!("the actual resolver refusal is distinct from a blocked send"),
        }
        // Keep this same future and its original owner borrow alive while
        // recording the refusal. No replacement plan or second poll is made.
        let after = capture("04-refused-original-future-retained");
        let actual = records.take();
        let delta = &actual[before as usize..after as usize];
        assert_eq!(
            delta.len(),
            1,
            "only the actual resolver callback is recorded"
        );
        let refusal = delta[0];
        assert_eq!(refusal.id(), tap::RESOLVER_AUDIT);
        assert_eq!(refusal.arg0(), session.raw());
        assert_eq!(refusal.arg1() as u16, 1716);
        assert_eq!(refusal.causal_key() >> 8, 1);
        assert_eq!(refusal.causal_key() as u8, 254);
        assert!(!delta.iter().any(|row| {
            matches!(
                row.id(),
                tap::SEND_POLL
                    | tap::ENDPOINT_SEND
                    | tap::ENDPOINT_RECV
                    | tap::ROUTE_ARM_SELECTION
                    | tap::SCOPE_REENTRY
            )
        }));
        // With no receive or transport poll during this interval, an empty
        // queue before and after also excludes an accepted Head frame.
        assert!(network.queue_is_empty());
        if let Some(directory) = std::env::var_os("HIBANA_NULLABLE_RESOLVER_CAPTURE_DIR") {
            std::fs::write(
                std::path::Path::new(&directory).join("refusal.json"),
                std::format!(
                    "{{\"session\":1716,\"before_checkpoint\":{},\"after_checkpoint\":{},\"actual_loaded_payload\":0,\"resolver_audits\":1,\"unavailable_audits\":1,\"transport_polls\":0,\"accepted_frames\":0,\"sender_commits\":0,\"receiver_commits\":0,\"route_selections\":0,\"scope_reentries\":0,\"original_future_retained_during_capture\":true}}\n",
                    before, after,
                ),
            )
            .unwrap();
        }
        records.set(actual);
    }
    suffix_and_tail(&mut resource, &mut peer, &mut observer, 202);
    assert!(network.queue_is_empty());
    capture("05-second-tail-after-refusal");

    // A third actual B visit can supply new data for a real second C visit.
    // The rejected call contributed no visit; only this Right publication
    // and actual loan/use/reply/return produce the second C occurrence.
    received_load.set(Some(load_actual(&mut resource, &mut seed, &mut peer, 2)));
    ready(owner.send::<HeadRight>(&301)).unwrap();
    assert_eq!(ready(borrower.recv::<HeadRight>()).unwrap(), 301);
    ready(owner.send::<Loan>(resource)).unwrap();
    let mut borrowed = ready(borrower.recv::<Loan>()).unwrap();
    capture("06-second-loan-right-received");
    ready(peer.send::<Suffix>(&302)).unwrap();
    assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), 302);
    ready(borrowed.send::<Use>(&303)).unwrap();
    assert_eq!(ready(peer.recv::<Use>()).unwrap(), 303);
    ready(peer.send::<Reply>(&304)).unwrap();
    assert_eq!(ready(borrowed.recv::<Reply>()).unwrap(), 304);
    ready(borrower.send::<Loan>(borrowed)).unwrap();
    resource = ready(owner.recv::<Loan>()).unwrap();
    ready(resource.send::<Tail>(&305)).unwrap();
    assert_eq!(ready(peer.recv::<Tail>()).unwrap(), 305);
    assert!(network.queue_is_empty());
    capture("07-third-tail-after-real-second-visit");
    // These are unfiltered prefixes before destruction. The two source
    // terminal returns remain unexecuted and no completion is asserted.
}
