//! Public Endpoint regressions for refusal before any borrowed send is admitted.
use crate::common::TestTransport;
use core::cell::Cell;
use hibana::{
    Endpoint,
    g::{self, Msg},
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::project,
        resolver::{DecisionArm, ResolverRef},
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
    const SCHEMA_ID: u32 = 0x4000_01a9;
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

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn declared_inactive_send_keeps_selected_continuation_usable() {
    ENCODE_CALLS.with(|calls| calls.set(0));
    let global = g::route(
        g::send::<0, 1, Msg<105, CountedWire>>(),
        g::send::<0, 1, Msg<240, CountedWire>>(),
    )
    .resolve::<1522>();
    let origin_program = project::<0>(&global);
    let peer_program = project::<1>(&global);
    let decision_calls = Cell::new(0_u32);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let cluster = storage.init();
    let rv = cluster.rendezvous(&mut slab, transport.clone()).unwrap();
    rv.set_resolver(
        &origin_program,
        ResolverRef::<1522>::decision_state(&decision_calls, |calls: &Cell<u32>| {
            calls.set(calls.get() + 1);
            Ok(DecisionArm::Right)
        }),
    )
    .unwrap();
    let sid = SessionId::new(152201);
    let mut origin = rv.enter(sid, &origin_program).unwrap();
    let mut peer = rv.enter(sid, &peer_program).unwrap();
    let _ = rv.tap().collect::<Vec<_>>();
    let refused = origin
        .send::<Msg<105, CountedWire>>(&CountedWire(105))
        .await
        .unwrap_err();
    assert!(
        transport.queue_is_empty(),
        "refusal must not transmit a frame"
    );
    assert_eq!(
        ENCODE_CALLS.with(Cell::get),
        0,
        "refusal must precede payload encoding"
    );
    assert_eq!(decision_calls.get(), 1);
    let rejected_events = rv.tap().collect::<Vec<_>>();
    assert!(
        !rejected_events
            .iter()
            .any(|event| event.id() == tap::ROUTE_ARM_SELECTION),
        "a valid resolver answer does not commit a refused request: {rejected_events:?}"
    );
    let selected = origin
        .send::<Msg<240, CountedWire>>(&CountedWire(240))
        .await;
    eprintln!("DECLARED_INACTIVE={refused:?}; SELECTED_FOLLOWUP={selected:?}");
    assert!(
        refused.is_unavailable(),
        "declared inactive borrowed send: {refused:?}"
    );
    selected.expect("the same Endpoint must retain its legitimate selected continuation");
    assert_eq!(peer.recv::<Msg<240, CountedWire>>().await.unwrap(), 240);
    assert!(transport.queue_is_empty());
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn inactive_send_does_not_consume_rolled_choice_or_independent_view() {
    ENCODE_CALLS.with(|calls| calls.set(0));
    let global = g::par(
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
        .resolve::<1523>()
        .roll(),
        g::send::<0, 2, Msg<20, u32>>(),
    );
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let p2 = project::<2>(&global);
    let selected_arm = Cell::new(DecisionArm::Right);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let cluster = storage.init();
    let rv = cluster.rendezvous(&mut slab, transport.clone()).unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<1523>::decision_state(&selected_arm, |arm: &Cell<DecisionArm>| Ok(arm.get())),
    )
    .unwrap();
    let sid = SessionId::new(152301);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let mut peer = rv.enter(sid, &p1).unwrap();
    let mut independent_peer = rv.enter(sid, &p2).unwrap();
    let [mut choice, mut independent] = origin.par().unwrap();
    let refused = choice
        .send::<Msg<10, CountedWire>>(&CountedWire(1))
        .await
        .unwrap_err();
    assert!(refused.is_unavailable(), "wrong first arm: {refused:?}");
    assert!(transport.queue_is_empty());
    assert_eq!(ENCODE_CALLS.with(Cell::get), 0);
    independent.send::<Msg<20, u32>>(&20).await.unwrap();
    assert_eq!(independent_peer.recv::<Msg<20, u32>>().await.unwrap(), 20);
    choice
        .send::<Msg<11, CountedWire>>(&CountedWire(11))
        .await
        .unwrap();
    assert_eq!(peer.recv::<Msg<11, CountedWire>>().await.unwrap(), 11);
    choice.send::<Msg<12, u32>>(&121).await.unwrap();
    assert_eq!(peer.recv::<Msg<12, u32>>().await.unwrap(), 121);

    selected_arm.set(DecisionArm::Left);
    let encoded = ENCODE_CALLS.with(Cell::get);
    let refused = choice
        .send::<Msg<11, CountedWire>>(&CountedWire(2))
        .await
        .unwrap_err();
    assert!(
        refused.is_unavailable(),
        "wrong arm on the next visit: {refused:?}"
    );
    assert_eq!(ENCODE_CALLS.with(Cell::get), encoded);
    assert!(transport.queue_is_empty());
    choice
        .send::<Msg<10, CountedWire>>(&CountedWire(10))
        .await
        .unwrap();
    assert_eq!(peer.recv::<Msg<10, CountedWire>>().await.unwrap(), 10);
    choice.send::<Msg<12, u32>>(&122).await.unwrap();
    assert_eq!(peer.recv::<Msg<12, u32>>().await.unwrap(), 122);
    assert!(transport.queue_is_empty());
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn same_label_schema_mismatch_keeps_terminal_boundary() {
    let global = g::route(
        g::send::<0, 1, Msg<30, u32>>(),
        g::send::<0, 1, Msg<30, u64>>(),
    )
    .resolve::<1524>();
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let cluster = storage.init();
    let rv = cluster.rendezvous(&mut slab, transport.clone()).unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<1524>::decision_state(&(), |_: &()| Ok(DecisionArm::Right)),
    )
    .unwrap();
    let sid = SessionId::new(152401);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let peer = rv.enter(sid, &p1).unwrap();
    core::hint::black_box(&peer);
    let mismatch = origin.send::<Msg<30, u32>>(&30).await.unwrap_err();
    assert!(!mismatch.is_unavailable());
    assert!(format!("{mismatch:?}").contains("PayloadMismatch"));
    let followup = origin.send::<Msg<30, u64>>(&30).await.unwrap_err();
    assert!(format!("{followup:?}").contains("SessionFault"));
    assert!(transport.queue_is_empty());
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn inactive_owned_send_keeps_terminal_boundary() {
    type Loan<'a> = Msg<40, Endpoint<'a, 3>>;
    let global =
        g::route(g::send::<0, 1, Loan>(), g::send::<0, 1, Msg<41, u32>>()).resolve::<1525>();
    let p0 = project::<0>(&global);
    let p1 = project::<1>(&global);
    let p3 = project::<3>(&global);
    let transport = TestTransport::new();
    let mut slab = [0; 64 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let cluster = storage.init();
    let rv = cluster.rendezvous(&mut slab, transport.clone()).unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<1525>::decision_state(&(), |_: &()| Ok(DecisionArm::Right)),
    )
    .unwrap();
    let sid = SessionId::new(152501);
    let mut origin = rv.enter(sid, &p0).unwrap();
    let peer = rv.enter(sid, &p1).unwrap();
    let resource = rv.enter(sid, &p3).unwrap();
    core::hint::black_box(&peer);
    let refused = origin.send::<Loan>(resource).await.unwrap_err();
    assert!(
        !refused.is_unavailable(),
        "a moved owned resource is not restored"
    );
    let followup = origin.send::<Msg<41, u32>>(&41).await.unwrap_err();
    assert!(format!("{followup:?}").contains("SessionFault"));
    assert!(transport.queue_is_empty());
}
