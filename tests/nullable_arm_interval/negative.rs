//! A larger original arm contains a smaller head-only Route before D and U.
//! The narrow interval certificate must reject their different reset domains.

use core::{
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use hibana::runtime::{SessionKitStorage, ids::SessionId};
use hibana::{Endpoint, g};
#[path = "../common/mod.rs"]
mod common;
use common::TestTransport;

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
type Preamble = g::Msg<49, u32>;
type OtherHead = g::Msg<50, u32>;
type SmallerHead = g::Msg<51, u32>;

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
fn a_smaller_head_route_cannot_supply_the_larger_arm_reset_certificate() {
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
    // D is really inside the larger left arm. Both possible heads dominate
    // D/U but have an additional original Route context: D->H and U->H fail.
    let continuation = g::seq(
        g::send::<1, 4, Preamble>(),
        g::route(
            g::seq(
                g::route(g::send::<1, 4, Head>(), g::send::<1, 4, SmallerHead>()),
                loan_cycle,
            ),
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
    let p0 = hibana::runtime::program::project::<0>(&source);
    let p1 = hibana::runtime::program::project::<1>(&source);
    let p4 = hibana::runtime::program::project::<4>(&source);
    let p10 = hibana::runtime::program::project::<10>(&source);
    let p11 = hibana::runtime::program::project::<11>(&source);
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rendezvous = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let session = SessionId::new(2122);
    let mut issuer = rendezvous.enter(session, &p0).unwrap();
    let mut owner = rendezvous.enter(session, &p1).unwrap();
    let mut borrower = rendezvous.enter(session, &p4).unwrap();
    let resource = rendezvous.enter(session, &p10).unwrap();
    let seed = rendezvous.enter(session, &p11).unwrap();
    ready(issuer.send::<Loan>(resource)).unwrap();
    let _held_resource = ready(owner.recv::<Loan>()).unwrap();
    ready(issuer.send::<SeedLoan>(seed)).unwrap();
    let _held_seed = ready(owner.recv::<SeedLoan>()).unwrap();
    ready(owner.send::<Preamble>(&7)).unwrap();
    assert_eq!(ready(borrower.recv::<Preamble>()).unwrap(), 7);
    ready(owner.send::<Head>(&7)).unwrap();
    assert_eq!(ready(borrower.recv::<Head>()).unwrap(), 7);
    assert!(network.queue_is_empty());
    {
        let mut original_offer = pin!(owner.offer());
        assert!(
            original_offer
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
                .is_pending()
        );
    }
    assert!(network.queue_is_empty());
    // This deliberately unfinished refused continuation does not certify
    // session completion or release of its still-held resources.
}
