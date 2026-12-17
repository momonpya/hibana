//! Reduced source-boundary control only; no physical RPC or whole-task claim.
//! A child of core/nullable/tests.rs using public projection,
//! real TestTransport, actual values and the ready() helper.
use super::*;

#[test]
fn nullable_actual14_return_precedes_current194_and_the_same_late_public_receiver() {
    type Growth = g::Msg<60, u32>;
    type AlignmentInput = g::Msg<101, u32>;
    type Release = g::Msg<105, u32>;
    type Exit = g::Msg<240, i32>;
    type Completion = g::Msg<194, u64>;
    type ProducerClosed = g::Msg<192, i32>;
    type PatternClosed = g::Msg<239, i32>;
    type HeadLoan<'r> = g::Msg<47, Endpoint<'r, 14>>;
    type ServiceLoan<'r> = g::Msg<47, Endpoint<'r, 32>>;
    type SinkLoan<'r> = g::Msg<47, Endpoint<'r, 78>>;
    type PatternHeadLoan<'r> = g::Msg<47, Endpoint<'r, 65>>;
    type PatternServiceLoan<'r> = g::Msg<47, Endpoint<'r, 44>>;

    let boot = g::seq(
        g::send::<15, 67, HeadLoan>(),
        g::seq(
            g::send::<15, 67, ServiceLoan>(),
            g::seq(
                g::send::<11, 67, SinkLoan>(),
                g::seq(
                    g::send::<11, 67, PatternHeadLoan>(),
                    g::send::<45, 67, PatternServiceLoan>(),
                ),
            ),
        ),
    );
    let visit = g::seq(
        g::send::<14, 32, Growth>(),
        g::par(
            g::send::<32, 78, Completion>(),
            g::send::<14, 32, AlignmentInput>(),
        ),
    );
    let close = g::route(
        g::seq(g::send::<14, 32, Release>(), g::send::<14, 32, Exit>()),
        g::send::<14, 32, Exit>(),
    );
    let retirement = g::seq(
        g::send::<67, 15, HeadLoan>(),
        g::seq(
            g::send::<32, 78, ProducerClosed>(),
            g::send::<78, 14, ProducerClosed>(),
        ),
    );
    let dep_lifetime = g::seq(visit.roll().allow_empty(), g::seq(close, retirement));
    let returns = g::par(
        g::send::<67, 15, ServiceLoan>(),
        g::par(
            g::send::<67, 11, SinkLoan>(),
            g::par(
                g::send::<67, 11, PatternHeadLoan>(),
                g::send::<67, 45, PatternServiceLoan>(),
            ),
        ),
    );
    let source = g::seq(
        boot,
        g::seq(
            g::par(dep_lifetime, g::send::<65, 44, PatternClosed>()),
            returns,
        ),
    );
    assert_eq!(g::diagnose(&source), None);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p14 = crate::runtime::program::project::<14>(&source);
    let p15 = crate::runtime::program::project::<15>(&source);
    let p32 = crate::runtime::program::project::<32>(&source);
    let p44 = crate::runtime::program::project::<44>(&source);
    let p45 = crate::runtime::program::project::<45>(&source);
    let p65 = crate::runtime::program::project::<65>(&source);
    let p67 = crate::runtime::program::project::<67>(&source);
    let p78 = crate::runtime::program::project::<78>(&source);

    for (active, incomplete) in [(false, false), (true, false), (true, true)] {
        let network = TestTransport::new();
        let mut slab = [0u8; 256 * 1024];
        let mut storage = SessionKitStorage::<TestTransport>::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, network.clone())
            .unwrap();
        let session = SessionId::new(if incomplete {
            2616
        } else if active {
            2615
        } else {
            2614
        });
        let mut metadata11 = rv.enter(session, &p11).unwrap();
        let mut metadata15 = rv.enter(session, &p15).unwrap();
        let mut metadata45 = rv.enter(session, &p45).unwrap();
        let mut operator = rv.enter(session, &p67).unwrap();
        let head = rv.enter(session, &p14).unwrap();
        let service = rv.enter(session, &p32).unwrap();
        let sink = rv.enter(session, &p78).unwrap();
        let pattern_head = rv.enter(session, &p65).unwrap();
        let pattern_service = rv.enter(session, &p44).unwrap();
        ready(metadata15.send::<HeadLoan>(head)).unwrap();
        let mut head = ready(operator.recv::<HeadLoan>()).unwrap();
        ready(metadata15.send::<ServiceLoan>(service)).unwrap();
        let mut service = ready(operator.recv::<ServiceLoan>()).unwrap();
        ready(metadata11.send::<SinkLoan>(sink)).unwrap();
        let mut sink = ready(operator.recv::<SinkLoan>()).unwrap();
        ready(metadata11.send::<PatternHeadLoan>(pattern_head)).unwrap();
        let mut pattern_head = ready(operator.recv::<PatternHeadLoan>()).unwrap();
        ready(metadata45.send::<PatternServiceLoan>(pattern_service)).unwrap();
        let mut pattern_service = ready(operator.recv::<PatternServiceLoan>()).unwrap();

        if active {
            ready(head.send::<Growth>(&60)).unwrap();
            assert_eq!(ready(service.recv::<Growth>()).unwrap(), 60);
            if !incomplete {
                ready(head.send::<AlignmentInput>(&101)).unwrap();
                assert_eq!(ready(service.recv::<AlignmentInput>()).unwrap(), 101);
                ready(head.send::<Release>(&105)).unwrap();
                assert_eq!(ready(service.recv::<Release>()).unwrap(), 105);
            }
        }
        ready(head.send::<Exit>(&0)).unwrap();
        assert_eq!(ready(service.recv::<Exit>()).unwrap(), 0);
        assert!(network.queue_is_empty());

        if incomplete {
            // A separate incomplete session retains the original loan future.
            // It cannot erase the still-required actual14 use in selected B.
            let mut outgoing = pin!(operator.send::<HeadLoan>(head));
            for _ in 0..2 {
                assert!(
                    outgoing
                        .as_mut()
                        .poll(&mut Context::from_waker(Waker::noop()))
                        .is_pending()
                );
                assert!(network.queue_is_empty());
            }
            std::println!(
                "EARLY14 negative=true incomplete14_use=true original_loan_pending=true accepted_frames=0 complete=false"
            );
            continue;
        }

        // This original receive is started before the one real transfer.
        let mut returned = {
            let mut incoming = pin!(metadata15.recv::<HeadLoan>());
            assert!(
                incoming
                    .as_mut()
                    .poll(&mut Context::from_waker(Waker::noop()))
                    .is_pending()
            );
            let mut outgoing = pin!(operator.send::<HeadLoan>(head));
            match outgoing
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
            {
                Poll::Ready(Ok(())) => (),
                other => panic!("real14 return waited for non14 tail194: {other:?}"),
            }
            match incoming
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
            {
                Poll::Ready(Ok(actual)) => actual,
                Poll::Ready(Err(error)) => panic!("same15 receive failed: {error:?}"),
                Poll::Pending => panic!("same15 receive did not obtain the real14"),
            }
        };
        std::println!(
            "EARLY14 actual_received_at15=true active_G={active} completion194_unsent=true peer_P_EOF_unsent=true"
        );
        {
            let mut public_eof = pin!(returned.recv::<ProducerClosed>());
            assert!(
                public_eof
                    .as_mut()
                    .poll(&mut Context::from_waker(Waker::noop()))
                    .is_pending()
            );
            // The peer EOF is still a genuine independent operation, and was
            // not required before actual14 arrived at metadata owner15.
            ready(pattern_head.send::<PatternClosed>(&0)).unwrap();
            assert_eq!(ready(pattern_service.recv::<PatternClosed>()).unwrap(), 0);
            if active {
                ready(service.send::<Completion>(&0x194)).unwrap();
                assert_eq!(ready(sink.recv::<Completion>()).unwrap(), 0x194);
            }
            ready(service.send::<ProducerClosed>(&0)).unwrap();
            assert_eq!(ready(sink.recv::<ProducerClosed>()).unwrap(), 0);
            ready(sink.send::<ProducerClosed>(&0)).unwrap();
            match public_eof
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
            {
                Poll::Ready(Ok(0)) => (),
                other => panic!("same15-owned14 public EOF did not complete: {other:?}"),
            }
        }
        let [mut return32, mut return78, mut return65, mut return44] = operator.par().unwrap();
        ready(return32.send::<ServiceLoan>(service)).unwrap();
        let _service = ready(metadata15.recv::<ServiceLoan>()).unwrap();
        ready(return78.send::<SinkLoan>(sink)).unwrap();
        let _sink = ready(metadata11.recv::<SinkLoan>()).unwrap();
        ready(return65.send::<PatternHeadLoan>(pattern_head)).unwrap();
        let _pattern_head = ready(metadata11.recv::<PatternHeadLoan>()).unwrap();
        ready(return44.send::<PatternServiceLoan>(pattern_service)).unwrap();
        let _pattern_service = ready(metadata45.recv::<PatternServiceLoan>()).unwrap();
        assert!(network.queue_is_empty());
        std::println!(
            "EARLY14 complete=true active_G={active} actual_loans=10 same_public_future=true physical_effects=0"
        );
    }
}
