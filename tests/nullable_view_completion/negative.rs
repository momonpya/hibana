//! Public boundaries that the quiet-body completion rule must keep rejecting.
use super::{Endpoint, SessionId, SessionKitStorage, TestTransport, g, ready};

type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
type Start = g::Msg<40, u32>;
type Work = g::Msg<41, u32>;
type Receipt = g::Msg<42, u32>;
type Independent = g::Msg<43, u32>;
type Stop = g::Msg<44, u32>;
type Body = g::Seq<g::Send<11, 2, Start>, g::Seq<g::Send<2, 3, Work>, g::Send<3, 12, Receipt>>>;
fn body() -> g::Program<Body> {
    g::seq(
        g::send::<11, 2, Start>(),
        g::seq(g::send::<2, 3, Work>(), g::send::<3, 12, Receipt>()),
    )
}

fn with_endpoints<const MIN: u8>(
    body: g::Program<g::Roll<Body, MIN>>,
    run: impl for<'r> FnOnce(
        Endpoint<'r, 0>,
        Endpoint<'r, 1>,
        Endpoint<'r, 2>,
        Endpoint<'r, 3>,
        Endpoint<'r, 11>,
        Endpoint<'r, 12>,
        &TestTransport,
    ),
) {
    let source = g::seq(
        g::send::<0, 1, Loan<11>>(),
        g::seq(
            g::send::<0, 1, Loan<12>>(),
            g::seq(
                g::par(body, g::send::<12, 3, Independent>()),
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
    let sid = SessionId::new(2082 + u32::from(MIN));
    let mut issuer = rv.enter(sid, &p0).unwrap();
    let mut owner = rv.enter(sid, &p1).unwrap();
    let peer = rv.enter(sid, &p2).unwrap();
    let worker = rv.enter(sid, &p3).unwrap();
    let _consumer = rv.enter(sid, &p4).unwrap();
    let head = rv.enter(sid, &p11).unwrap();
    let sink = rv.enter(sid, &p12).unwrap();
    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<12>>(sink)).unwrap();
    let sink = ready(owner.recv::<Loan<12>>()).unwrap();
    run(issuer, owner, peer, worker, head, sink, &network);
}

#[test]
fn retained_head_keeps_the_quiet_nullable_borrow_unfinished() {
    with_endpoints(
        body().roll().allow_empty(),
        |_issuer, mut owner, _peer, mut worker, _head, mut sink, network| {
            {
                let [listener, mut independent] = sink.par().unwrap();
                ready(independent.send::<Independent>(&8)).unwrap();
                assert_eq!(ready(worker.recv::<Independent>()).unwrap(), 8);
                drop(independent);
                drop(listener);
            }
            let error = ready(owner.send::<Stop>(&9)).unwrap_err();
            assert_eq!(
                format!("{error:?}"),
                "EndpointError { operation: \"send\", kind: SessionFault(EndpointDropped) }"
            );
            assert!(network.queue_is_empty());
        },
    );
}

#[test]
fn accepted_unreceived_body_keeps_the_borrow_unfinished_after_head_return() {
    with_endpoints(
        body().roll().allow_empty(),
        |mut issuer, mut owner, mut peer, mut worker, mut head, mut sink, network| {
            let returned_head;
            {
                let [listener, mut independent] = sink.par().unwrap();
                ready(independent.send::<Independent>(&8)).unwrap();
                assert_eq!(ready(worker.recv::<Independent>()).unwrap(), 8);
                drop(independent);
                ready(head.send::<Start>(&1)).unwrap();
                assert_eq!(ready(peer.recv::<Start>()).unwrap(), 1);
                ready(owner.send::<Loan<11>>(head)).unwrap();
                returned_head = ready(issuer.recv::<Loan<11>>()).unwrap();
                drop(listener);
            }
            let error = ready(owner.send::<Stop>(&9)).unwrap_err();
            assert_eq!(
                format!("{error:?}"),
                "EndpointError { operation: \"send\", kind: SessionFault(EndpointDropped) }"
            );
            assert!(network.queue_is_empty());
            drop(returned_head);
        },
    );
}

#[test]
fn positive_roll_still_requires_its_original_body() {
    with_endpoints(
        body().roll(),
        |_issuer, mut owner, _peer, mut worker, _head, mut sink, network| {
            {
                let [listener, mut independent] = sink.par().unwrap();
                ready(independent.send::<Independent>(&8)).unwrap();
                assert_eq!(ready(worker.recv::<Independent>()).unwrap(), 8);
                drop(independent);
                drop(listener);
            }
            let error = ready(owner.send::<Stop>(&9)).unwrap_err();
            assert_eq!(
                format!("{error:?}"),
                "EndpointError { operation: \"send\", kind: SessionFault(EndpointDropped) }"
            );
            assert!(network.queue_is_empty());
        },
    );
}
