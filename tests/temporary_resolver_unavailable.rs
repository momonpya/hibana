//! Actual Endpoint boundaries for the distinct pre-admission resolver refusal.
mod common;

use common::TestTransport;
use core::{
    cell::{Cell, RefCell},
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
use hibana::{
    Endpoint,
    g::{self, Msg},
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::project,
        resolver::{DecisionArm, ResolverError, ResolverRef},
        tap,
        wire::{CodecError, Payload, ReceivedPayload, WireEncode, WirePayload},
    },
};

std::thread_local! {
    static ENCODE_CALLS: Cell<usize> = const { Cell::new(0) };
}

struct CountedWire(u32);

impl WireEncode for CountedWire {
    fn encode_into(&self, out: &mut [u8]) -> Result<usize, CodecError> {
        ENCODE_CALLS.with(|calls| calls.set(calls.get() + 1));
        self.0.encode_into(out)
    }
}

impl WirePayload for CountedWire {
    const SCHEMA_ID: u32 = 0x4000_01b1;
    type Decoded<'a> = u32;

    fn validate_payload(input: Payload<'_>) -> Result<(), CodecError> {
        if input.as_bytes().len() == 4 {
            Ok(())
        } else {
            Err(CodecError::Malformed)
        }
    }

    fn decode_validated_payload<'a>(input: ReceivedPayload<'a, Self>) -> Self::Decoded<'a> {
        let bytes = input.as_bytes();
        u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
    }
}

fn ready<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("fixture operation unexpectedly pending"),
    }
}

fn audit_results(events: &[tap::TapEvent]) -> Vec<u16> {
    events
        .iter()
        .filter(|event| event.id() == tap::RESOLVER_AUDIT)
        .map(|event| event.causal_key() & 0xff)
        .collect()
}

fn assert_no_admission(events: &[tap::TapEvent]) {
    assert!(
        !events.iter().any(|event| matches!(
            event.id(),
            tap::SEND_POLL
                | tap::ENDPOINT_SEND
                | tap::ENDPOINT_RECV
                | tap::ENDPOINT_SESSION
                | tap::ROUTE_ARM_SELECTION
                | tap::SCOPE_REENTRY
        )),
        "refusal must not admit an operation or publish a choice: {events:?}"
    );
}

#[test]
fn actual_input_can_retry_fresh_visits_without_overriding_a_live_choice() {
    ENCODE_CALLS.with(|calls| calls.set(0));
    let source = g::par(
        g::route(
            g::seq(
                g::send::<0, 1, Msg<10, CountedWire>>(),
                g::send::<0, 1, Msg<12, u32>>(),
            ),
            g::seq(
                g::send::<0, 1, Msg<11, CountedWire>>(),
                g::send::<0, 1, Msg<12, u32>>(),
            ),
        )
        .resolve::<770>()
        .roll(),
        g::send::<2, 0, Msg<20, u32>>().roll(),
    );
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let input = Cell::new(None::<u32>);
    let calls = Cell::new(0usize);
    let state = (&input, &calls);
    let transport = TestTransport::new();
    let events = RefCell::new(Vec::new());
    let capture = |event| events.borrow_mut().push(event);
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.observe(&capture);
    rv.set_resolver(
        &p0,
        ResolverRef::<770>::decision_state(&state, |(input, calls)| {
            calls.set(calls.get() + 1);
            match input.get() {
                Some(value) if value != 0 => Ok(DecisionArm::Left),
                _ => Err(ResolverError::unavailable()),
            }
        }),
    )
    .unwrap();
    let sid = SessionId::new(177000);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let mut peer = rv.enter(sid, &p1).unwrap();
    let mut producer = rv.enter(sid, &p2).unwrap();
    let [mut requests, mut incoming] = origin.par().unwrap();

    for visit in 0..2 {
        let cut = events.borrow().len();
        let encoded = ENCODE_CALLS.with(Cell::get);
        let before_calls = calls.get();
        let error = ready(requests.send::<Msg<10, CountedWire>>(&CountedWire(1)))
            .expect_err("missing actual input must be recoverable");
        assert!(error.is_unavailable(), "{error:?}");
        assert_eq!(calls.get(), before_calls + 1);
        assert_eq!(ENCODE_CALLS.with(Cell::get), encoded);
        assert!(transport.queue_is_empty());
        let refused = events.borrow()[cut..].to_vec();
        assert_eq!(audit_results(&refused), [0xfe]);
        assert_no_admission(&refused);

        ready(producer.send::<Msg<20, u32>>(&(visit + 1))).unwrap();
        let actual = ready(
            ready(incoming.offer_incoming())
                .unwrap()
                .recv::<Msg<20, u32>>(),
        )
        .unwrap();
        input.set(Some(actual));
        ready(requests.send::<Msg<10, CountedWire>>(&CountedWire(actual))).unwrap();
        assert_eq!(ready(peer.recv::<Msg<10, CountedWire>>()).unwrap(), actual);

        ready(producer.send::<Msg<20, u32>>(&0)).unwrap();
        input.set(Some(ready(incoming.recv::<Msg<20, u32>>()).unwrap()));
        let selected_calls = calls.get();
        ready(requests.send::<Msg<12, u32>>(&actual)).unwrap();
        assert_eq!(ready(peer.recv::<Msg<12, u32>>()).unwrap(), actual);
        assert_eq!(
            calls.get(),
            selected_calls,
            "the live visit remains selected"
        );
        assert!(transport.queue_is_empty());
    }
    assert_eq!(ENCODE_CALLS.with(Cell::get), 2);
}

#[test]
fn unavailable_from_offer_keeps_the_terminal_reject_boundary() {
    let source = g::route(
        g::send::<0, 1, Msg<30, u32>>(),
        g::send::<0, 1, Msg<31, u32>>(),
    )
    .resolve::<771>();
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<771>::decision_state(&(), |()| Err(ResolverError::unavailable())),
    )
    .unwrap();
    let sid = SessionId::new(177100);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let peer = rv.enter(sid, &p1).unwrap();
    core::hint::black_box(&peer);
    let _ = rv.tap().collect::<Vec<_>>();
    let error = match ready(origin.offer()) {
        Ok(_) => panic!("offer cannot consume temporary refusal"),
        Err(error) => error,
    };
    assert!(format!("{error:?}").contains("ResolverReject"));
    let events = rv.tap().collect::<Vec<_>>();
    assert_eq!(audit_results(&events), [0xff]);
    assert_no_admission(&events);
    assert!(transport.queue_is_empty());
    let followup = ready(origin.send::<Msg<30, u32>>(&30)).unwrap_err();
    assert!(format!("{followup:?}").contains("SessionFault"));
}

#[test]
fn a_materialized_branch_keeps_its_original_decision() {
    let source = g::route(
        g::send::<0, 1, Msg<40, u32>>(),
        g::send::<0, 1, Msg<41, u32>>(),
    )
    .resolve::<772>();
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let permitted = Cell::new(true);
    let calls = Cell::new(0usize);
    let state = (&permitted, &calls);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<772>::decision_state(&state, |(permitted, calls)| {
            calls.set(calls.get() + 1);
            if permitted.get() {
                Ok(DecisionArm::Left)
            } else {
                Err(ResolverError::unavailable())
            }
        }),
    )
    .unwrap();
    let sid = SessionId::new(177200);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let mut peer = rv.enter(sid, &p1).unwrap();
    let branch = ready(origin.offer()).unwrap();
    assert_eq!(branch.label(), 40);
    assert_eq!(calls.get(), 1);
    permitted.set(false);
    ready(branch.send::<Msg<40, u32>>(&40)).unwrap();
    assert_eq!(ready(peer.recv::<Msg<40, u32>>()).unwrap(), 40);
    assert_eq!(calls.get(), 1);
    assert!(!audit_results(&rv.tap().collect::<Vec<_>>()).contains(&0xfe));
    assert!(transport.queue_is_empty());
}

#[test]
fn moved_endpoint_payload_cannot_be_temporarily_refused() {
    type Loan<'a> = Msg<50, Endpoint<'a, 3>>;
    let source =
        g::route(g::send::<0, 1, Loan>(), g::send::<0, 1, Msg<51, u32>>()).resolve::<773>();
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p3 = project::<3>(&source);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<773>::decision_state(&(), |()| Err(ResolverError::unavailable())),
    )
    .unwrap();
    let sid = SessionId::new(177300);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let peer = rv.enter(sid, &p1).unwrap();
    let resource = rv.enter(sid, &p3).unwrap();
    core::hint::black_box(&peer);
    let _ = rv.tap().collect::<Vec<_>>();
    let error = ready(origin.send::<Loan>(resource)).unwrap_err();
    assert!(!error.is_unavailable());
    assert!(format!("{error:?}").contains("ResolverReject"));
    let events = rv.tap().collect::<Vec<_>>();
    assert_eq!(audit_results(&events), [0xff]);
    assert_no_admission(&events);
    assert!(transport.queue_is_empty());
    let followup = ready(origin.send::<Msg<51, u32>>(&51)).unwrap_err();
    assert!(format!("{followup:?}").contains("SessionFault"));
}

#[test]
fn invalid_full_contract_cannot_be_masked_as_unavailable() {
    for wrong_schema in [false, true] {
        let source = g::route(
            g::send::<0, 1, Msg<60, u32>>(),
            g::send::<0, 1, Msg<61, u32>>(),
        )
        .resolve::<774>();
        let p0 = project::<0>(&source);
        let p1 = project::<1>(&source);
        let calls = Cell::new(0usize);
        let transport = TestTransport::new();
        let mut slab = [0; 64 * 1024];
        let mut storage = SessionKitStorage::uninit();
        let rv = storage
            .init()
            .rendezvous(&mut slab, transport.clone())
            .unwrap();
        rv.set_resolver(
            &p0,
            ResolverRef::<774>::decision_state(&calls, |calls| {
                calls.set(calls.get() + 1);
                Err(ResolverError::unavailable())
            }),
        )
        .unwrap();
        let sid = SessionId::new(177400 + u32::from(wrong_schema));
        let mut origin = rv.enter(sid, &p0).unwrap();
        let peer = rv.enter(sid, &p1).unwrap();
        core::hint::black_box(&peer);
        let _ = rv.tap().collect::<Vec<_>>();
        let error = if wrong_schema {
            ready(origin.send::<Msg<60, u64>>(&60)).unwrap_err()
        } else {
            ready(origin.send::<Msg<62, u32>>(&62)).unwrap_err()
        };
        assert!(!error.is_unavailable(), "invalid contract: {error:?}");
        let events = rv.tap().collect::<Vec<_>>();
        let audits = audit_results(&events);
        assert!(audits.iter().all(|result| *result == 0xff));
        assert_eq!(calls.get(), audits.len());
        assert_no_admission(&events);
        assert!(transport.queue_is_empty());
        let followup = ready(origin.send::<Msg<60, u32>>(&60)).unwrap_err();
        assert!(format!("{followup:?}").contains("SessionFault"));
    }
}

#[test]
fn a_parallel_sibling_cannot_borrow_another_resolver_head() {
    let source = g::par(
        g::route(
            g::send::<0, 1, Msg<70, u32>>(),
            g::send::<0, 1, Msg<71, u32>>(),
        )
        .resolve::<775>(),
        g::send::<0, 1, Msg<72, u32>>(),
    );
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let calls = Cell::new(0usize);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<775>::decision_state(&calls, |calls| {
            calls.set(calls.get() + 1);
            Err(ResolverError::unavailable())
        }),
    )
    .unwrap();
    let sid = SessionId::new(177500);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let peer = rv.enter(sid, &p1).unwrap();
    core::hint::black_box(&peer);
    let [_choice, mut independent] = origin.par().unwrap();
    let _ = rv.tap().collect::<Vec<_>>();
    let error = ready(independent.send::<Msg<70, u32>>(&70)).unwrap_err();
    assert!(!error.is_unavailable());
    assert_eq!(calls.get(), 0);
    let events = rv.tap().collect::<Vec<_>>();
    assert!(audit_results(&events).is_empty());
    assert_no_admission(&events);
    assert!(transport.queue_is_empty());
}

#[test]
fn a_genuine_coowned_head_can_retry_after_an_independent_actual_input() {
    type Loan<'a> = Msg<80, Endpoint<'a, 2>>;
    let source = g::seq(
        g::send::<3, 0, Loan>(),
        g::seq(
            g::par(
                g::route(
                    g::send::<2, 1, Msg<81, CountedWire>>(),
                    g::send::<0, 1, Msg<82, CountedWire>>(),
                )
                .resolve::<776>(),
                g::send::<3, 0, Msg<83, u32>>(),
            ),
            g::send::<0, 3, Loan>(),
        ),
    );
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let p2 = project::<2>(&source);
    let p3 = project::<3>(&source);
    let input = Cell::new(None::<u32>);
    let transport = TestTransport::new();
    let events = RefCell::new(Vec::new());
    let capture = |event| events.borrow_mut().push(event);
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.observe(&capture);
    rv.set_resolver(
        &p0,
        ResolverRef::<776>::decision_state(&input, |input| {
            if input.get().is_some() {
                Ok(DecisionArm::Left)
            } else {
                Err(ResolverError::unavailable())
            }
        }),
    )
    .unwrap();
    let sid = SessionId::new(177600);
    let mut owner = rv.enter(sid, &p0).unwrap();
    let mut peer = rv.enter(sid, &p1).unwrap();
    let mut lender = rv.enter(sid, &p3).unwrap();
    let resource = rv.enter(sid, &p2).unwrap();
    ready(lender.send::<Loan>(resource)).unwrap();
    let mut guest = ready(owner.recv::<Loan>()).unwrap();
    let cut = events.borrow().len();
    ENCODE_CALLS.with(|calls| calls.set(0));
    let error = ready(guest.send::<Msg<81, CountedWire>>(&CountedWire(81))).unwrap_err();
    assert!(error.is_unavailable(), "{error:?}");
    assert_eq!(ENCODE_CALLS.with(Cell::get), 0);
    assert!(transport.queue_is_empty());
    let refused = events.borrow()[cut..].to_vec();
    assert_eq!(audit_results(&refused), [0xfe]);
    assert_no_admission(&refused);
    ready(lender.send::<Msg<83, u32>>(&83)).unwrap();
    input.set(Some(ready(owner.recv::<Msg<83, u32>>()).unwrap()));
    ready(guest.send::<Msg<81, CountedWire>>(&CountedWire(81))).unwrap();
    assert_eq!(ready(peer.recv::<Msg<81, CountedWire>>()).unwrap(), 81);
    ready(owner.send::<Loan>(guest)).unwrap();
    let returned = ready(lender.recv::<Loan>()).unwrap();
    core::hint::black_box(&returned);
    assert!(transport.queue_is_empty());
}
