//! Public interest and cancellation control at a real nullable-body continuation.
//! Uses the same three actual loan/return cycles as the literal RED/GREEN fixture.

use core::{
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
pub use hibana::runtime;
use hibana::{Endpoint, g};
use runtime::{SessionKitStorage, ids::SessionId};
#[path = "../common/mod.rs"]
mod common;
use common::TestTransport;

type Loan<'r> = g::Msg<30, Endpoint<'r, 10>>;
type SeedLoan<'r> = g::Msg<31, Endpoint<'r, 11>>;
type Seed = g::Msg<40, u32>;
type Request = g::Msg<41, u32>;
type Permit = g::Msg<42, u32>;
type WrongPermitSchema = g::Msg<42, u16>;
type WrongPermitLabel = g::Msg<51, u32>;
type Loaded = g::Msg<43, u32>;
type Suffix = g::Msg<44, u32>;
type Tail = g::Msg<45, u32>;
type Head = g::Msg<46, u32>;
type Use = g::Msg<47, u32>;
type Reply = g::Msg<48, u32>;
type Preamble = g::Msg<49, u32>;
type OtherHead = g::Msg<50, u32>;

#[track_caller]
fn ready<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("this exact scheduled public call must complete in one poll"),
    }
}

#[test]
fn typed_offer_continuation_preserves_interest_and_preview_cancellation() {
    let body = g::seq(
        g::send::<11, 2, Seed>(),
        g::seq(
            g::send::<2, 10, Request>(),
            g::seq(
                g::send::<10, 2, Permit>(),
                g::seq(
                    g::send::<2, 10, Loaded>(),
                    g::seq(g::send::<2, 3, Suffix>(), g::send::<10, 2, Tail>()),
                ),
            ),
        ),
    );
    let loan_cycle = g::seq(
        g::send::<1, 4, Loan>(),
        g::seq(
            g::send::<10, 2, Use>(),
            g::seq(g::send::<2, 10, Reply>(), g::send::<4, 1, Loan>()),
        ),
    );
    let continuation = g::seq(
        g::send::<1, 4, Preamble>(),
        g::route(
            g::seq(g::send::<1, 4, Head>(), loan_cycle),
            g::seq(g::send::<1, 4, OtherHead>(), loan_cycle),
        ),
    );
    let source = g::seq(
        g::send::<0, 1, Loan>(),
        g::seq(
            g::send::<0, 1, SeedLoan>(),
            g::seq(
                body.roll().allow_empty(),
                g::seq(
                    continuation.roll(),
                    g::seq(g::send::<1, 0, Loan>(), g::send::<1, 0, SeedLoan>()),
                ),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = runtime::program::project::<0>(&source);
    let p1 = runtime::program::project::<1>(&source);
    let p2 = runtime::program::project::<2>(&source);
    let p3 = runtime::program::project::<3>(&source);
    let p4 = runtime::program::project::<4>(&source);
    let p10 = runtime::program::project::<10>(&source);
    let p11 = runtime::program::project::<11>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rendezvous = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2121);
    let mut issuer = rendezvous.enter(session, &p0).unwrap();
    let mut owner = rendezvous.enter(session, &p1).unwrap();
    let mut peer = rendezvous.enter(session, &p2).unwrap();
    let mut observer = rendezvous.enter(session, &p3).unwrap();
    let mut borrower = rendezvous.enter(session, &p4).unwrap();
    let resource = rendezvous.enter(session, &p10).unwrap();
    let seed = rendezvous.enter(session, &p11).unwrap();
    ready(issuer.send::<Loan>(resource)).unwrap();
    let mut resource = ready(owner.recv::<Loan>()).unwrap();
    ready(issuer.send::<SeedLoan>(seed)).unwrap();
    let mut seed = ready(owner.recv::<SeedLoan>()).unwrap();
    let mut context = Context::from_waker(Waker::noop());

    for (value, opposite_arm) in [(7u32, false), (11u32, false), (13u32, true)] {
        // The first visit skips B completely. The next visit has an actual old
        // U receipt: its enclosing continuation reset must not reuse that U.
        ready(owner.send::<Preamble>(&value)).unwrap();
        assert_eq!(ready(borrower.recv::<Preamble>()).unwrap(), value);
        if opposite_arm {
            ready(owner.send::<OtherHead>(&value)).unwrap();
            assert_eq!(ready(borrower.recv::<OtherHead>()).unwrap(), value);
        } else {
            ready(owner.send::<Head>(&value)).unwrap();
            assert_eq!(ready(borrower.recv::<Head>()).unwrap(), value);
        }

        {
            let mut same_seed = pin!(seed.send::<Seed>(&value));
            // H is already received, R is still home, and no outgoing branch
            // has been offered. Exclusion here depends on the active H cut.
            assert!(same_seed.as_mut().poll(&mut context).is_pending());
            assert!(network.queue_is_empty());
            let branch = ready(owner.offer()).unwrap();
            assert!(branch.is::<Loan>());
            assert!(same_seed.as_mut().poll(&mut context).is_pending());
            assert!(network.queue_is_empty());
            ready(branch.send::<Loan>(resource)).unwrap();
            assert!(same_seed.as_mut().poll(&mut context).is_pending());
            let mut actual = ready(borrower.recv::<Loan>()).unwrap();
            assert!(same_seed.as_mut().poll(&mut context).is_pending());
            ready(actual.send::<Use>(&value)).unwrap();
            assert_eq!(ready(peer.recv::<Use>()).unwrap(), value);
            ready(peer.send::<Reply>(&value)).unwrap();
            assert_eq!(ready(actual.recv::<Reply>()).unwrap(), value);
            ready(borrower.send::<Loan>(actual)).unwrap();
            // An accepted return without the owner's receive is not restored
            // custody. The same original Seed call must still be Pending.
            assert!(same_seed.as_mut().poll(&mut context).is_pending());
            let returning = ready(owner.offer()).unwrap();
            assert!(returning.is::<Loan>());
            // The actual incoming return branch is now held. Its staged
            // receive still cannot release this same original Seed call.
            assert!(same_seed.as_mut().poll(&mut context).is_pending());
            resource = ready(returning.recv::<Loan>()).unwrap();
            assert!(matches!(
                same_seed.as_mut().poll(&mut context),
                Poll::Ready(Ok(()))
            ));
        }
        assert_eq!(ready(peer.recv::<Seed>()).unwrap(), value);
        ready(peer.send::<Request>(&value)).unwrap();
        assert_eq!(ready(resource.recv::<Request>()).unwrap(), value);
        // Request has actually been received, so there is no incoming branch
        // to select at this cut. Wrong interest must not publish any frame.
        assert!(network.queue_is_empty());
        {
            let mut wrong_label = pin!(resource.offer_with_send::<WrongPermitLabel>());
            assert!(wrong_label.as_mut().poll(&mut context).is_pending());
            assert!(network.queue_is_empty());
        }
        assert!(network.queue_is_empty());
        {
            let mut wrong_schema = pin!(resource.offer_with_send::<WrongPermitSchema>());
            assert!(wrong_schema.as_mut().poll(&mut context).is_pending());
            assert!(network.queue_is_empty());
        }
        assert!(network.queue_is_empty());

        // A correctly typed ready preview remains cancellable without
        // publishing Permit or consuming its real source continuation.
        let cancelled = ready(resource.offer_with_send::<Permit>()).unwrap();
        assert!(cancelled.is::<Permit>());
        assert_eq!(cancelled.label(), 42);
        assert!(network.queue_is_empty());
        drop(cancelled);
        assert!(network.queue_is_empty());

        let permit = ready(resource.offer_with_send::<Permit>()).unwrap();
        assert!(permit.is::<Permit>());
        assert_eq!(permit.label(), 42);
        assert!(network.queue_is_empty());
        ready(permit.send::<Permit>(&value)).unwrap();
        // Exactly one actual packet was accepted for peer. This observation
        // copies existing transport evidence and does not consume or requeue it.
        let first = network.accepted_frame(2, 0);
        let last = network.newest_accepted_frame(2);
        assert_eq!(first.witness, last.witness);
        // Public typed receive establishes the message identity; the transport
        // frame label is an internal source ordinal, not the public label.
        assert_eq!(ready(peer.recv::<Permit>()).unwrap(), value);
        assert!(network.queue_is_empty());
        ready(peer.send::<Loaded>(&value)).unwrap();
        assert_eq!(ready(resource.recv::<Loaded>()).unwrap(), value);
        ready(peer.send::<Suffix>(&value)).unwrap();
        assert_eq!(ready(observer.recv::<Suffix>()).unwrap(), value);
        ready(resource.send::<Tail>(&value)).unwrap();
        assert_eq!(ready(peer.recv::<Tail>()).unwrap(), value);
        assert!(network.queue_is_empty());
    }

    // Both literal arms had their own real loan and return; no selected arm
    // supplies progress or a restoration receipt for the other arm.
    ready(owner.send::<Loan>(resource)).unwrap();
    let returned = ready(issuer.recv::<Loan>()).unwrap();
    ready(owner.send::<SeedLoan>(seed)).unwrap();
    let returned_seed = ready(issuer.recv::<SeedLoan>()).unwrap();
    assert!(network.queue_is_empty());
    drop(returned_seed);
    drop(returned);
}
