//! Public regression for a quiet nullable borrowed view.
//! No completion state is fabricated; every witness is an actual Endpoint call.

use super::{
    Context, Endpoint, Future, SessionId, SessionKitStorage, TestTransport, Waker, g, pin, ready,
};

type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
type Start = g::Msg<40, u32>;
type Work = g::Msg<41, u32>;
type Receipt = g::Msg<42, u32>;
type Independent = g::Msg<43, u32>;
type Stop = g::Msg<44, u32>;

#[test]
fn quiet_nullable_borrow_drops_after_its_real_head_returns() {
    let body = g::seq(
        g::send::<11, 2, Start>(),
        g::seq(g::send::<2, 3, Work>(), g::send::<3, 12, Receipt>()),
    );
    let source = g::seq(
        g::send::<0, 1, Loan<11>>(),
        g::seq(
            g::send::<0, 1, Loan<12>>(),
            g::seq(
                g::par(body.roll().allow_empty(), g::send::<12, 3, Independent>()),
                g::seq(
                    g::send::<1, 0, Loan<11>>(),
                    g::seq(g::send::<1, 4, Stop>(), g::send::<1, 0, Loan<12>>()),
                ),
            ),
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p2 = crate::runtime::program::project::<2>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let network = TestTransport::new();
    let mut slab = [0; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    let sid = SessionId::new(2081);
    let mut issuer = rv.enter(sid, &p0).unwrap();
    let mut owner = rv.enter(sid, &p1).unwrap();
    let _peer = rv.enter(sid, &p2).unwrap();
    let mut worker = rv.enter(sid, &p3).unwrap();
    let mut consumer = rv.enter(sid, &p4).unwrap();
    let head = rv.enter(sid, &p11).unwrap();
    let sink = rv.enter(sid, &p12).unwrap();
    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<12>>(sink)).unwrap();
    let mut sink = ready(owner.recv::<Loan<12>>()).unwrap();
    let returned_head;
    {
        let [mut listener, mut independent] = sink.par().unwrap();
        ready(independent.send::<Independent>(&8)).unwrap();
        assert_eq!(ready(worker.recv::<Independent>()).unwrap(), 8);
        drop(independent);
        {
            let mut listening = pin!(listener.offer_incoming());
            assert!(
                listening
                    .as_mut()
                    .poll(&mut Context::from_waker(Waker::noop()))
                    .is_pending()
            );
            assert!(network.queue_is_empty());
            ready(owner.send::<Loan<11>>(head)).unwrap();
            returned_head = ready(issuer.recv::<Loan<11>>()).unwrap();
        }
        // Cancelling the empty future is distinct from dropping the borrow.
        // The actual head has left permanently; no invocation was accepted.
        drop(listener);
    }
    ready(owner.send::<Stop>(&9)).unwrap();
    assert_eq!(ready(consumer.recv::<Stop>()).unwrap(), 9);
    ready(owner.send::<Loan<12>>(sink)).unwrap();
    let returned_sink = ready(issuer.recv::<Loan<12>>()).unwrap();
    assert!(network.queue_is_empty());
    drop(returned_sink);
    drop(returned_head);
}
