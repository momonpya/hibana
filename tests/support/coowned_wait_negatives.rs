use super::*;
use hibana::runtime::program::Projectable;

type Loan9<'r> = Msg<31, hibana::Endpoint<'r, 9>>;
type Loan10<'r> = Msg<32, hibana::Endpoint<'r, 10>>;
type First = Msg<33, u32>;
type Second = Msg<34, u32>;
type ToWaitingView = Msg<35, ()>;
type ToOtherView = Msg<36, ()>;
type MoveWaiting<'r> = Msg<37, hibana::Endpoint<'r, 10>>;
type ReturnWaiting<'r> = Msg<38, hibana::Endpoint<'r, 10>>;
type FirstAck = Msg<41, ()>;
type SecondAck = Msg<42, ()>;
const CHOOSE: u16 = 8204;

fn bootstrap(body: impl Projectable) -> impl Projectable {
    g::seq(
        g::send::<0, 2, Loan9>(),
        g::seq(g::send::<0, 2, Loan10>(), body),
    )
}

#[derive(Clone, Copy)]
enum Preparation {
    Fresh,
    Parked,
    Committed,
}

async fn assert_wire_unavailable(
    source: impl Projectable,
    preparation: Preparation,
) -> Result<(), hibana::EndpointError> {
    let p0 = project::<0>(&source);
    let p2 = project::<2>(&source);
    let p9 = project::<9>(&source);
    let p10 = project::<10>(&source);
    let transport = TestTransport::new();
    let mut slab = [0; 128 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p10,
        ResolverRef::<CHOOSE>::decision_state(&LEFT_ARM, choose_arm),
    )
    .unwrap();
    let sid = SessionId::new(8204);
    let mut owner = rv.enter(sid, &p0).unwrap();
    let mut service = rv.enter(sid, &p2).unwrap();
    let file9 = rv.enter(sid, &p9).unwrap();
    let file10 = rv.enter(sid, &p10).unwrap();
    owner.send::<Loan9>(file9).await?;
    let mut file9 = service.recv::<Loan9>().await?;
    owner.send::<Loan10>(file10).await?;
    let mut file10 = service.recv::<Loan10>().await?;
    if matches!(preparation, Preparation::Committed) {
        file9.send::<First>(&11).await?;
        assert_eq!(owner.recv::<First>().await?, 11);
        owner.send::<FirstAck>(&()).await?;
        service.recv::<FirstAck>().await?;
    }
    let parked = if matches!(preparation, Preparation::Parked) {
        Some(file9.offer().await?)
    } else {
        None
    };
    let mut future = pin!(file10.send::<Second>(&77));
    let mut cx = Context::from_waker(std::task::Waker::noop());
    let result = future.as_mut().poll(&mut cx);
    assert!(
        matches!(result, Poll::Ready(Err(error)) if error.is_unavailable()),
        "this case must preserve its existing Unavailable result: {result:?}"
    );
    assert!(
        transport.queue_is_empty(),
        "rejection must not emit another view's message"
    );
    drop(parked);
    Ok(())
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_nonrepeating_coowned_route_keeps_unavailable() -> Result<(), hibana::EndpointError> {
    assert_wire_unavailable(
        bootstrap(
            g::route(g::send::<9, 0, First>(), g::send::<10, 0, Second>()).resolve::<CHOOSE>(),
        ),
        Preparation::Fresh,
    )
    .await
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_parked_coowned_choice_keeps_unavailable() -> Result<(), hibana::EndpointError> {
    assert_wire_unavailable(
        bootstrap(
            g::route(
                g::seq(g::send::<9, 0, First>(), g::send::<0, 2, FirstAck>()),
                g::seq(g::send::<10, 0, Second>(), g::send::<0, 2, SecondAck>()),
            )
            .resolve::<CHOOSE>()
            .roll(),
        ),
        Preparation::Parked,
    )
    .await
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_committed_coowned_choice_keeps_unavailable() -> Result<(), hibana::EndpointError> {
    assert_wire_unavailable(
        bootstrap(
            g::route(
                g::seq(g::send::<9, 0, First>(), g::send::<0, 2, FirstAck>()),
                g::seq(g::send::<10, 0, Second>(), g::send::<0, 2, SecondAck>()),
            )
            .resolve::<CHOOSE>()
            .roll(),
        ),
        Preparation::Committed,
    )
    .await
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_selected_arm_receiving_on_the_waiting_view_keeps_unavailable()
-> Result<(), hibana::EndpointError> {
    let body = g::route(
        g::seq(g::send::<9, 0, First>(), g::send::<0, 10, ToWaitingView>()),
        g::seq(g::send::<10, 0, Second>(), g::send::<0, 9, ToOtherView>()),
    )
    .resolve::<CHOOSE>()
    .roll();
    assert_wire_unavailable(bootstrap(body), Preparation::Fresh).await
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn a_selected_arm_moving_the_waiting_endpoint_keeps_unavailable()
-> Result<(), hibana::EndpointError> {
    let body = g::route(
        g::seq(
            g::send::<9, 0, First>(),
            g::seq(
                g::send::<2, 0, MoveWaiting>(),
                g::send::<0, 2, ReturnWaiting>(),
            ),
        ),
        g::seq(g::send::<10, 0, Second>(), g::send::<0, 2, SecondAck>()),
    )
    .resolve::<CHOOSE>()
    .roll();
    assert_wire_unavailable(bootstrap(body), Preparation::Fresh).await
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn an_owned_input_in_an_unselected_coowned_arm_remains_terminal()
-> Result<(), hibana::EndpointError> {
    type Move11<'r> = Msg<39, hibana::Endpoint<'r, 11>>;
    type Return11<'r> = Msg<40, hibana::Endpoint<'r, 11>>;
    let source = bootstrap(
        g::route(
            g::seq(g::send::<9, 0, First>(), g::send::<0, 2, FirstAck>()),
            g::seq(g::send::<10, 0, Move11>(), g::send::<0, 2, Return11>()),
        )
        .resolve::<CHOOSE>()
        .roll(),
    );
    let p0 = project::<0>(&source);
    let p2 = project::<2>(&source);
    let p9 = project::<9>(&source);
    let p10 = project::<10>(&source);
    let p11 = project::<11>(&source);
    let transport = TestTransport::new();
    let mut slab = [0; 128 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p10,
        ResolverRef::<CHOOSE>::decision_state(&LEFT_ARM, choose_arm),
    )
    .unwrap();
    let sid = SessionId::new(8205);
    let mut owner = rv.enter(sid, &p0).unwrap();
    let mut service = rv.enter(sid, &p2).unwrap();
    let file9 = rv.enter(sid, &p9).unwrap();
    let file10 = rv.enter(sid, &p10).unwrap();
    owner.send::<Loan9>(file9).await?;
    let _file9 = service.recv::<Loan9>().await?;
    owner.send::<Loan10>(file10).await?;
    let mut file10 = service.recv::<Loan10>().await?;
    let resource = rv.enter(sid, &p11).unwrap();
    let mut future = pin!(file10.send::<Move11>(resource));
    let mut cx = Context::from_waker(std::task::Waker::noop());
    let result = future.as_mut().poll(&mut cx);
    assert!(
        matches!(result, Poll::Ready(Err(error)) if !error.is_unavailable()),
        "an owned input must never obtain the Wire wait or recoverable refusal: {result:?}"
    );
    assert!(transport.queue_is_empty());
    Ok(())
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn an_ordinary_single_view_inactive_wire_arm_keeps_unavailable()
-> Result<(), hibana::EndpointError> {
    let source = g::route(g::send::<0, 1, First>(), g::send::<0, 1, Second>())
        .resolve::<CHOOSE>()
        .roll();
    let p0 = project::<0>(&source);
    let p1 = project::<1>(&source);
    let transport = TestTransport::new();
    let mut slab = [0; 32 * 1024];
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, transport.clone())
        .unwrap();
    rv.set_resolver(
        &p0,
        ResolverRef::<CHOOSE>::decision_state(&LEFT_ARM, choose_arm),
    )
    .unwrap();
    let sid = SessionId::new(8206);
    let mut sender = rv.enter(sid, &p0).unwrap();
    let _receiver = rv.enter(sid, &p1).unwrap();
    let mut future = pin!(sender.send::<Second>(&77));
    let mut cx = Context::from_waker(std::task::Waker::noop());
    let result = future.as_mut().poll(&mut cx);
    assert!(
        matches!(result, Poll::Ready(Err(error)) if error.is_unavailable()),
        "{result:?}"
    );
    assert!(transport.queue_is_empty());
    Ok(())
}
