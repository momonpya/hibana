//! Actual Endpoint regression for a same-contract Exit in an excluded input
//! arm and a live parallel continuation. The public contract is unchanged.
use crate::common::TestTransport;
use core::{
    cell::Cell,
    future::{Future, poll_fn},
    task::Poll,
};
use hibana::{
    Endpoint, g,
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::{Projectable, project},
        resolver::{DecisionArm, ResolverError, ResolverRef},
    },
};

const FILES: u8 = 0;
const OWNER: u8 = 1;
const DEP: u8 = 2;
const WORK: u8 = 3;
const PEER: u8 = 4;
const PROBE: u8 = 5;
const MONITOR: u8 = 6;
const MET: u8 = 7;
type Loan<'a, const R: u8> = g::Msg<20, Endpoint<'a, R>>;
type Rate<'a> = g::Msg<21, &'a [u8]>;
type RateResult<'a> = g::Msg<22, &'a [u8]>;
type ReadAlignment<'a> = g::Msg<23, &'a [u8]>;
type Exit = g::Msg<24, i32>;
type Closed = g::Msg<25, i32>;
type Eof = g::Msg<26, i32>;
type Complete = g::Msg<27, i32>;
type Aligned<'a> = g::Msg<28, &'a [u8]>;
type Release<'a> = g::Msg<29, &'a [u8]>;
type Film<'a> = g::Msg<30, &'a [u8]>;
type FilmDone = g::Msg<31, i32>;
const ALIGNMENT_ARGS: &[u8] = br#"{"process":"read_alignment_sensors","inputs":[81,82]}"#;

fn source() -> impl Projectable + Copy {
    let rate = g::seq(
        g::send::<DEP, OWNER, Rate>(),
        g::send::<OWNER, DEP, RateResult>(),
    );
    let eof = g::send::<PROBE, MONITOR, Eof>();
    let close = g::seq(
        g::send::<DEP, OWNER, Exit>(),
        g::seq(eof, g::send::<OWNER, PEER, Exit>()),
    );
    let input = g::route(
        g::seq(
            rate.roll(),
            g::route(g::seq(g::send::<DEP, OWNER, ReadAlignment>(), eof), close),
        ),
        close,
    );
    let aligned = g::seq(
        g::send::<OWNER, PEER, ReadAlignment>(),
        g::seq(
            g::send::<PEER, OWNER, Aligned>(),
            g::seq(
                g::send::<DEP, OWNER, Release>(),
                g::seq(
                    g::send::<OWNER, MET, Film>(),
                    g::par(
                        g::send::<MET, OWNER, FilmDone>(),
                        g::seq(
                            g::send::<DEP, OWNER, Exit>(),
                            g::send::<OWNER, MET, Closed>(),
                        ),
                    ),
                ),
            ),
        ),
    );
    let tail = g::route(aligned, g::send::<OWNER, MET, Closed>()).resolve::<500>();
    g::seq(
        g::send::<FILES, OWNER, Loan<PEER>>(),
        g::seq(
            g::send::<FILES, OWNER, Loan<DEP>>(),
            g::seq(
                g::send::<FILES, OWNER, Loan<PROBE>>(),
                g::par(input, g::seq(g::send::<WORK, OWNER, Complete>(), tail)),
            ),
        ),
    )
}

fn requested_tail(input: &Cell<Option<Vec<u8>>>) -> Result<DecisionArm, ResolverError> {
    let actual = input.take();
    let decision = match actual.as_deref() {
        Some(ALIGNMENT_ARGS) => Ok(DecisionArm::Left),
        _ => Err(ResolverError::reject()),
    };
    input.set(actual);
    decision
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn an_excluded_nonrepeating_exit_does_not_hide_the_parallel_terminal_exit()
-> Result<(), hibana::EndpointError> {
    let source = source();
    assert!(g::diagnose(&source).is_none());
    let session = SessionId::new(191);
    let wire = TestTransport::new();
    let actual_input = Cell::new(None);
    let mut slabs = std::array::from_fn::<_, 8, _>(|_| vec![0; 192 * 1024]);
    let mut storage = std::array::from_fn::<_, 8, _>(|_| SessionKitStorage::uninit());
    let rvs = storage
        .iter_mut()
        .zip(slabs.iter_mut())
        .map(|(s, b)| s.init().rendezvous(b, wire.clone()))
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    rvs[OWNER as usize]
        .set_resolver(
            &project::<OWNER>(&source),
            ResolverRef::<500>::decision_state(&actual_input, requested_tail),
        )
        .unwrap();
    let mut files = rvs[FILES as usize]
        .enter(session, &project::<FILES>(&source))
        .unwrap();
    let mut owner = rvs[OWNER as usize]
        .enter(session, &project::<OWNER>(&source))
        .unwrap();
    let dep = rvs[FILES as usize]
        .enter(session, &project::<DEP>(&source))
        .unwrap();
    let probe = rvs[FILES as usize]
        .enter(session, &project::<PROBE>(&source))
        .unwrap();
    let mut work = rvs[WORK as usize]
        .enter(session, &project::<WORK>(&source))
        .unwrap();
    let peer = rvs[FILES as usize]
        .enter(session, &project::<PEER>(&source))
        .unwrap();
    let mut monitor = rvs[MONITOR as usize]
        .enter(session, &project::<MONITOR>(&source))
        .unwrap();
    let mut met = rvs[MET as usize]
        .enter(session, &project::<MET>(&source))
        .unwrap();
    files.send::<Loan<PEER>>(peer).await?;
    let mut peer = owner.recv::<Loan<PEER>>().await?;
    files.send::<Loan<DEP>>(dep).await?;
    let mut dep = owner.recv::<Loan<DEP>>().await?;
    files.send::<Loan<PROBE>>(probe).await?;
    let mut probe = owner.recv::<Loan<PROBE>>().await?;
    let rate = br#"{"check_type":"deposition_rate","film_receipt":81}"#.as_slice();
    let result = br#"{"success":true,"receipt":83,"inputs":[81,82]}"#.as_slice();
    dep.send::<Rate>(&rate).await?;
    assert_eq!(owner.recv::<Rate>().await?, rate);
    owner.send::<RateResult>(&result).await?;
    assert_eq!(dep.recv::<RateResult>().await?, result);
    dep.send::<ReadAlignment>(&ALIGNMENT_ARGS).await?;
    let received = owner.recv::<ReadAlignment>().await?;
    actual_input.set(Some(received.to_vec()));
    probe.send::<Eof>(&0).await?;
    assert_eq!(monitor.recv::<Eof>().await?, 0);
    work.send::<Complete>(&0).await?;
    assert_eq!(owner.recv::<Complete>().await?, 0);
    owner.send::<ReadAlignment>(&ALIGNMENT_ARGS).await?;
    assert_eq!(peer.recv::<ReadAlignment>().await?, ALIGNMENT_ARGS);
    peer.send::<Aligned>(&result).await?;
    assert_eq!(owner.recv::<Aligned>().await?, result);
    dep.send::<Release>(&result).await?;
    assert_eq!(owner.recv::<Release>().await?, result);
    owner.send::<Film>(&result).await?;
    assert_eq!(met.recv::<Film>().await?, result);
    met.send::<FilmDone>(&0).await?;
    let last_frame = wire.accepted_frame(OWNER, 0).witness;
    assert_eq!(owner.recv::<FilmDone>().await?, 0);
    assert!(wire.queue_is_empty());
    let observed = {
        let mut original = core::pin::pin!(dep.send::<Exit>(&0));
        poll_fn(|cx| Poll::Ready(original.as_mut().poll(cx))).await
    };
    assert!(matches!(observed, Poll::Ready(Ok(()))), "{observed:?}");
    assert_eq!(wire.accepted_frame(OWNER, 0).witness, last_frame + 1);
    assert_eq!(owner.recv::<Exit>().await?, 0);
    assert!(wire.queue_is_empty());
    owner.send::<Closed>(&0).await?;
    assert_eq!(met.recv::<Closed>().await?, 0);
    assert!(wire.queue_is_empty());
    Ok(())
}

type ChooseShared = g::Msg<70, ()>;
type ChooseOther = g::Msg<71, ()>;
type Shared = g::Msg<72, ()>;
type Need = g::Msg<73, ()>;

fn competing_program<const ROLE: u8>(
    repeated: bool,
) -> hibana::runtime::program::RoleProgram<ROLE> {
    let choice = g::route(
        g::seq(g::send::<0, 1, ChooseShared>(), g::send::<0, 1, Shared>()),
        g::send::<0, 1, ChooseOther>(),
    );
    let continuation = g::seq(g::send::<2, 0, Need>(), g::send::<0, 1, Shared>());
    if repeated {
        project(&g::par(choice.roll(), continuation))
    } else {
        project(&g::par(choice, continuation))
    }
}

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn parallel_alias_filter_keeps_unknown_blocked_and_repeatable_contracts()
-> Result<(), hibana::EndpointError> {
    for repeated in [false, true] {
        for committed in [None, Some(false), Some(true)] {
            let wire = TestTransport::new();
            let mut slabs = [vec![0; 64 * 1024], vec![0; 64 * 1024], vec![0; 64 * 1024]];
            let mut storage = [const { SessionKitStorage::uninit() }; 3];
            let rvs = storage
                .iter_mut()
                .zip(slabs.iter_mut())
                .map(|(s, b)| s.init().rendezvous(b, wire.clone()))
                .collect::<Result<Vec<_>, _>>()
                .unwrap();
            let sid = SessionId::new(192);
            let mut owner = rvs[0]
                .enter(sid, &competing_program::<0>(repeated))
                .unwrap();
            let mut peer = rvs[1]
                .enter(sid, &competing_program::<1>(repeated))
                .unwrap();
            let mut prerequisite = rvs[2]
                .enter(sid, &competing_program::<2>(repeated))
                .unwrap();
            prerequisite.send::<Need>(&()).await?;
            owner.recv::<Need>().await?;
            match committed {
                Some(false) => {
                    owner.send::<ChooseShared>(&()).await?;
                    peer.recv::<ChooseShared>().await?;
                }
                Some(true) => {
                    owner.send::<ChooseOther>(&()).await?;
                    peer.recv::<ChooseOther>().await?;
                }
                None => {}
            }
            assert!(wire.queue_is_empty());
            let observed = {
                let mut original = core::pin::pin!(owner.send::<Shared>(&()));
                poll_fn(|cx| Poll::Ready(original.as_mut().poll(cx))).await
            };
            if !repeated && committed == Some(true) {
                assert!(matches!(observed, Poll::Ready(Ok(()))), "{observed:?}");
                peer.recv::<Shared>().await?;
            } else {
                let Poll::Ready(Err(error)) = observed else {
                    panic!(
                        "ambiguous contract: repeated={repeated}, choice={committed:?}, {observed:?}"
                    );
                };
                assert!(error.is_unavailable(), "{error:?}");
            }
            assert!(
                wire.queue_is_empty(),
                "no ambiguous send may accept a frame"
            );
        }
    }
    Ok(())
}
