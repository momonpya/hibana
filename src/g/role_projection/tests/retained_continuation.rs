//! A retained nonrepeating choice cannot cover a restarted earlier roll.
//! Both a first send and a repeated send keep the original Future and offer.
#[cfg(not(miri))]
use crate::endpoint::proof_snapshot::{
    actor_admission_layers, actor_snapshot, observation_json, observation_source,
};
#[cfg(not(miri))]
use crate::global::compiled::images::RoleDescriptorRef;
use crate::test_support::transport::TestTransport;
#[cfg(not(miri))]
use crate::test_support::{lean_choreo::LeanChoreo, lean_descriptor::descriptor_source};
use crate::{
    Endpoint, g,
    runtime::{
        SessionKitStorage,
        ids::SessionId,
        program::project,
        resolver::{DecisionArm, ResolverError, ResolverRef},
    },
};
use core::{
    future::{Future, poll_fn},
    task::Poll,
};
#[cfg(not(miri))]
use std::{format, string::String};
use std::{println, vec, vec::Vec};
type Loan<'r, const ROLE: u8> = g::Msg<47, Endpoint<'r, ROLE>>;
#[cfg(not(miri))]
fn lean_source_of<Source: LeanChoreo>(_: &g::Program<Source>) -> String {
    Source::lean_source()
}
const FILES: u8 = 0;
const OWNER: u8 = 1;
const CVD: u8 = 2;
const DEP: u8 = 3;
const FILM: u8 = 4;
const GDATA: u8 = 5;
const DOSE: u8 = 6;
const MET: u8 = 7;
const STEP: u8 = 8;
const STAGE: u8 = 9;
type Load = g::Msg<201, u32>;
type Alignment = g::Msg<202, u32>;
type FirstFilm = g::Msg<203, u32>;
type Measure = g::Msg<204, u32>;
type Done = g::Msg<205, i32>;
type FilmNotice = g::Msg<206, u32>;
type Gdone = g::Msg<207, u32>;
type AlignRequest = g::Msg<208, u32>;
type Rate = g::Msg<209, u32>;
type RateReading = g::Msg<210, u32>;
type AlignmentFailed = g::Msg<211, u32>;
type StagePermit = g::Msg<212, u32>;
type ActualExit = g::Msg<213, i32>;
type Closed = g::Msg<214, i32>;

fn actual_continuation(
    actual: &core::cell::Cell<Option<u32>>,
) -> Result<DecisionArm, ResolverError> {
    Ok(match actual.get() {
        Some(0) => DecisionArm::Right,
        _ => DecisionArm::Left,
    })
}

fn actual_film(actual: &core::cell::Cell<Option<u32>>) -> Result<DecisionArm, ResolverError> {
    match actual.get() {
        Some(0) => Ok(DecisionArm::Right),
        Some(_) => Ok(DecisionArm::Left),
        None => Err(ResolverError::reject()),
    }
}

async fn one_poll<F: Future>(mut future: core::pin::Pin<&mut F>) -> Poll<F::Output> {
    poll_fn(|cx| Poll::Ready(future.as_mut().poll(cx))).await
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn a_first_send_after_a_retained_choice_waits_for_current_predecessors()
-> Result<(), crate::EndpointError> {
    run_retained_once_continuation(false).await
}

#[hibana_runtime::main(crate::test_support::in_process::InProcess::default())]
#[test]
async fn a_repeated_send_after_a_retained_choice_waits_for_current_predecessors()
-> Result<(), crate::EndpointError> {
    run_retained_once_continuation(true).await
}

async fn run_retained_once_continuation(seed_measure: bool) -> Result<(), crate::EndpointError> {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    struct CountWake(AtomicUsize);
    impl std::task::Wake for CountWake {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    let loans = g::seq(
        g::send::<FILES, OWNER, Loan<CVD>>(),
        g::seq(
            g::send::<FILES, CVD, Loan<DEP>>(),
            g::seq(
                g::send::<FILES, CVD, Loan<FILM>>(),
                g::seq(
                    g::send::<FILES, OWNER, Loan<GDATA>>(),
                    g::seq(
                        g::send::<FILES, STEP, Loan<DOSE>>(),
                        g::send::<FILES, STEP, Loan<MET>>(),
                    ),
                ),
            ),
        ),
    );
    let loans = g::seq(g::send::<FILES, OWNER, Loan<STEP>>(), loans);
    let rate = g::seq(
        g::send::<DEP, CVD, Rate>(),
        g::send::<CVD, DEP, RateReading>(),
    )
    .roll();
    let outcome = g::route(
        g::send::<DOSE, CVD, Alignment>(),
        g::send::<DOSE, CVD, AlignmentFailed>(),
    );
    let alignment = g::seq(
        g::send::<STEP, DOSE, Loan<STAGE>>(),
        g::seq(
            g::send::<STAGE, DOSE, StagePermit>(),
            g::seq(outcome, g::send::<DOSE, STEP, Loan<STAGE>>()),
        ),
    );
    let load = g::seq(
        g::send::<DEP, CVD, Load>(),
        g::par(
            g::send::<CVD, GDATA, Gdone>(),
            g::seq(
                rate,
                g::seq(g::send::<DEP, DOSE, AlignRequest>(), alignment),
            ),
        ),
    );
    let returned = g::seq(
        g::send::<OWNER, FILES, Loan<DEP>>(),
        g::seq(
            g::send::<OWNER, FILES, Loan<FILM>>(),
            g::seq(
                g::send::<OWNER, FILES, Loan<GDATA>>(),
                g::seq(
                    g::send::<OWNER, FILES, Loan<DOSE>>(),
                    g::seq(
                        g::send::<OWNER, FILES, Loan<MET>>(),
                        g::send::<OWNER, FILES, Loan<CVD>>(),
                    ),
                ),
            ),
        ),
    );
    let returned = g::seq(returned, g::send::<OWNER, FILES, Loan<STEP>>());
    let retry = g::seq(g::send::<DEP, DOSE, AlignRequest>(), alignment);
    let load_or_retry = g::route(load, retry).resolve::<1501>();
    let released = g::seq(
        g::send::<DEP, CVD, FirstFilm>(),
        g::seq(
            g::send::<CVD, MET, Alignment>(),
            g::seq(
                g::send::<MET, FILM, FilmNotice>(),
                g::seq(
                    g::send::<FILM, MET, Measure>().roll(),
                    g::send::<FILM, MET, Done>(),
                ),
            ),
        ),
    );
    let failed_close = g::seq(
        g::send::<DEP, CVD, ActualExit>(),
        g::seq(
            g::send::<CVD, MET, Closed>(),
            g::seq(
                g::send::<MET, FILM, FilmNotice>(),
                g::send::<FILM, MET, Done>(),
            ),
        ),
    );
    let once = g::route(released, failed_close).resolve::<1502>();
    let source = g::seq(loans, g::seq(load_or_retry.roll(), g::seq(once, returned)));
    assert!(g::diagnose(&source).is_none());
    let program = project::<OWNER>(&source);
    let image = program.role_image_ref();
    assert_eq!(image.local_step_count(), 64);
    let dependency = image
        .dependency_for_index(45)
        .expect("actual compact M dependency");
    println!(
        "ACTUAL_M_DEPENDENCY scope={} range=[{}, {})",
        dependency.scope().raw(),
        dependency.start(),
        dependency.end()
    );
    assert_eq!((dependency.start(), dependency.end()), (39, 45));
    #[cfg(not(miri))]
    let output = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/lean-proof/retained-continuation")
        .join(if seed_measure { "repeated" } else { "first" });
    let projected: Vec<_> = crate::runtime::tap::projected(&program).collect();
    assert_eq!(projected.len(), 181);
    #[cfg(not(miri))]
    {
        std::fs::create_dir_all(&output).unwrap();
        let projection: Vec<_> = projected
            .iter()
            .flat_map(|event| <[u8; 16]>::from(*event))
            .collect();
        std::fs::write(output.join("projection.tap"), &projection).unwrap();
    }
    let captured = core::cell::Cell::new(Vec::new());
    let capture = |event| {
        let mut records = captured.take();
        records.push(event);
        captured.set(records);
    };
    let network = TestTransport::new();
    let mut slab = vec![0; 1024 * 1024];
    let actual = core::cell::Cell::new(None);
    let mut storage = SessionKitStorage::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&capture);
    rv.set_resolver(
        &program,
        ResolverRef::<1501>::decision_state(&actual, actual_continuation),
    )
    .unwrap();
    rv.set_resolver(
        &program,
        ResolverRef::<1502>::decision_state(&actual, actual_film),
    )
    .unwrap();
    let session = SessionId::new(15508);
    macro_rules! enter {
        ($role:ident) => {
            rv.enter(session, &project::<$role>(&source)).unwrap()
        };
    }
    let mut files = enter!(FILES);
    let mut owner = enter!(OWNER);
    let step = enter!(STEP);
    files.send::<Loan<STEP>>(step).await?;
    let mut step = owner.recv::<Loan<STEP>>().await?;
    let cvd = enter!(CVD);
    files.send::<Loan<CVD>>(cvd).await?;
    let mut cvd = owner.recv::<Loan<CVD>>().await?;
    let dep = enter!(DEP);
    files.send::<Loan<DEP>>(dep).await?;
    let mut dep = cvd.recv::<Loan<DEP>>().await?;
    let film = enter!(FILM);
    files.send::<Loan<FILM>>(film).await?;
    let mut film = cvd.recv::<Loan<FILM>>().await?;
    let gdata = enter!(GDATA);
    files.send::<Loan<GDATA>>(gdata).await?;
    let mut gdata = owner.recv::<Loan<GDATA>>().await?;
    let dose = enter!(DOSE);
    files.send::<Loan<DOSE>>(dose).await?;
    let mut dose = step.recv::<Loan<DOSE>>().await?;
    let met = enter!(MET);
    files.send::<Loan<MET>>(met).await?;
    let mut met = step.recv::<Loan<MET>>().await?;
    let mut stage_value = Some(enter!(STAGE));
    dep.send::<Load>(&1).await?;
    assert_eq!(cvd.recv::<Load>().await?, 1);
    cvd.send::<Gdone>(&10).await?;
    assert_eq!(gdata.recv::<Gdone>().await?, 10);
    dep.send::<Rate>(&12).await?;
    assert_eq!(cvd.recv::<Rate>().await?, 12);
    cvd.send::<RateReading>(&12).await?;
    assert_eq!(dep.recv::<RateReading>().await?, 12);
    dep.send::<AlignRequest>(&11).await?;
    assert_eq!(dose.recv::<AlignRequest>().await?, 11);
    println!("ELASTIC_STAGE_A1_LOAN");
    step.send::<Loan<STAGE>>(stage_value.take().expect("actual initial Stage"))
        .await?;
    let mut stage = dose.recv::<Loan<STAGE>>().await?;
    stage.send::<StagePermit>(&11).await?;
    assert_eq!(dose.recv::<StagePermit>().await?, 11);
    dose.send::<Alignment>(&11).await?;
    let actual_a1 = cvd.recv::<Alignment>().await?;
    assert_eq!(actual_a1, 11);
    dose.send::<Loan<STAGE>>(stage).await?;
    stage_value = Some(step.recv::<Loan<STAGE>>().await?);
    actual.set(Some(actual_a1));
    println!("ELASTIC_STAGE_A1_RETURNED");
    dep.send::<FirstFilm>(&11).await?;
    assert_eq!(cvd.recv::<FirstFilm>().await?, 11);
    cvd.send::<Alignment>(&11).await?;
    assert_eq!(met.recv::<Alignment>().await?, 11);
    met.send::<FilmNotice>(&11).await?;
    assert_eq!(film.recv::<FilmNotice>().await?, 11);
    assert!(network.queue_is_empty());
    if seed_measure {
        film.send::<Measure>(&111).await?;
        assert_eq!(met.recv::<Measure>().await?, 111);
    }
    let m_transport_polls = || {
        let records = captured.take();
        let count = records
            .iter()
            .filter(|event| {
                event.id() == crate::runtime::tap::SEND_POLL && event.arg1() & 0xffff == 26
            })
            .count();
        captured.set(records);
        count
    };
    let baseline_m_polls = m_transport_polls();
    let wake = Arc::new(CountWake(AtomicUsize::new(0)));
    let waker = std::task::Waker::from(wake.clone());
    let mut cx = core::task::Context::from_waker(&waker);
    {
        let mut original_offer = core::pin::pin!(met.offer());
        assert!(matches!(
            one_poll(original_offer.as_mut()).await,
            Poll::Pending
        ));
        dep.send::<Load>(&2).await?;
        {
            let mut original_m = core::pin::pin!(film.send::<Measure>(&222));
            let first = original_m.as_mut().poll(&mut cx);
            println!("REPAIRED_M_AFTER_GSEND same_future=true result={first:?}");
            assert!(matches!(first, Poll::Pending));
            assert_eq!(m_transport_polls(), baseline_m_polls);
            #[cfg(not(miri))]
            let (before, before_admission) = {
                // SAFETY: owner retains this pinned TestTransport actor,
                // between polls. Observations cannot perform operations.
                let snapshot = unsafe { actor_snapshot(&owner) };
                let admission = unsafe { actor_admission_layers(&owner) };
                assert!(!snapshot.steps[8].done);
                assert!(!admission.cursor[45]);
                (snapshot, admission)
            };
            assert_eq!(cvd.recv::<Load>().await?, 2);
            assert!(network.queue_is_empty());
            #[cfg(not(miri))]
            let inputs = {
                // SAFETY: the same actor remains pinned between polls.
                let after = unsafe { actor_snapshot(&owner) };
                let after_admission = unsafe { actor_admission_layers(&owner) };
                assert!(after.steps[8].done);
                assert!(!after.steps[9].done, "fresh publication has not been sent");
                assert!(!after.steps[11].done, "fresh Rate has not been sent");
                assert!(after.steps[39..45].iter().all(|row| row.done));
                assert!(!after_admission.cursor[45]);
                std::fs::write(output.join("before.json"), observation_json(&before)).unwrap();
                std::fs::write(output.join("after.json"), observation_json(&after)).unwrap();
                format!(
                    "import Hibana.RetainedCurrentPredecessor\n\nnamespace RetainedContinuation\nopen Hibana\nset_option maxRecDepth 100000\n\ndef protocol : Choreo := {}\n\ndef image : RustDescriptorImage := {}\n\ndef before : ActorProgressObservation := {}\n\ndef after : ActorProgressObservation := {}\n\ndef retainedBefore : List Nat := {:?}\ndef retainedAfter : List Nat := {:?}\ndef actualBeforeCursor : List Bool := {:?}\ndef actualAfterCursor : List Bool := {:?}\ndef measuredMGuard : Nat × Nat × Nat := ({}, {}, {})\n\nend RetainedContinuation\n",
                    lean_source_of(&source),
                    descriptor_source(RoleDescriptorRef::from_resident(image)),
                    observation_source(&before),
                    observation_source(&after),
                    before.retained_rolls,
                    after.retained_rolls,
                    before_admission.cursor,
                    after_admission.cursor,
                    dependency.scope().raw(),
                    dependency.start(),
                    dependency.end()
                )
            };
            macro_rules! still_pending {
                ($cut:literal) => {{
                    let result = original_m.as_mut().poll(&mut cx);
                    println!("REPAIRED_M cut={} same_future=true seed={} result={result:?} extra_transport_polls={}",
                        $cut, seed_measure, m_transport_polls() - baseline_m_polls);
                    assert!(matches!(result, Poll::Pending), $cut);
                    assert_eq!(m_transport_polls(), baseline_m_polls, "pending never enters transport");
                }};
            }
            still_pending!("after actual G2 receive before Gdone/Rate/A");
            assert!(network.queue_is_empty());
            cvd.send::<Gdone>(&20).await?;
            assert_eq!(gdata.recv::<Gdone>().await?, 20);
            still_pending!("after only actual Gdone");
            dep.send::<Rate>(&22).await?;
            assert_eq!(cvd.recv::<Rate>().await?, 22);
            cvd.send::<RateReading>(&22).await?;
            assert_eq!(dep.recv::<RateReading>().await?, 22);
            still_pending!("after actual fresh Rate before A");
            dep.send::<AlignRequest>(&21).await?;
            assert_eq!(dose.recv::<AlignRequest>().await?, 21);
            step.send::<Loan<STAGE>>(stage_value.take().expect("actual returned Stage"))
                .await?;
            let mut stage = dose.recv::<Loan<STAGE>>().await?;
            stage.send::<StagePermit>(&21).await?;
            assert_eq!(dose.recv::<StagePermit>().await?, 21);
            dose.send::<Alignment>(&21).await?;
            let actual_a2 = cvd.recv::<Alignment>().await?;
            assert_eq!(actual_a2, 21);
            still_pending!("after actual A before actual Stage return");
            dose.send::<Loan<STAGE>>(stage).await?;
            still_pending!("before actual Stage return receive");
            let before_return_wake = wake.0.load(Ordering::SeqCst);
            stage_value = Some(step.recv::<Loan<STAGE>>().await?);
            actual.set(Some(actual_a2));
            assert!(
                wake.0.load(Ordering::SeqCst) > before_return_wake,
                "actual predecessor completion wakes the retained measurement Future"
            );
            #[cfg(not(miri))]
            {
                // SAFETY: no operation is polled while these values are read.
                let ready_snapshot = unsafe { actor_snapshot(&owner) };
                let ready_admission = unsafe { actor_admission_layers(&owner) };
                assert!(ready_snapshot.steps[11].done);
                assert!(ready_admission.cursor[45]);
                std::fs::write(
                    output.join("current-ready.json"),
                    observation_json(&ready_snapshot),
                )
                .unwrap();
                let generated_inputs = format!(
                    "{inputs}\nnamespace RetainedContinuation\nopen Hibana\ndef currentReady : ActorProgressObservation := {}\ndef actualReadyCursor : List Bool := {:?}\nend RetainedContinuation\n{}",
                    observation_source(&ready_snapshot),
                    ready_admission.cursor,
                    include_str!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/.github/ci-tests/retained_continuation/inputs.lean"
                    ))
                );
                std::fs::write(
                    output.join("RetainedContinuationInputs.lean"),
                    generated_inputs,
                )
                .unwrap();
                for (name, template) in [
                    (
                        "RetainedContinuationPending.lean",
                        include_str!(concat!(
                            env!("CARGO_MANIFEST_DIR"),
                            "/.github/ci-tests/retained_continuation/pending.lean"
                        )),
                    ),
                    (
                        "RetainedContinuationReady.lean",
                        include_str!(concat!(
                            env!("CARGO_MANIFEST_DIR"),
                            "/.github/ci-tests/retained_continuation/ready.lean"
                        )),
                    ),
                    (
                        "RetainedContinuationGenerated.lean",
                        include_str!(concat!(
                            env!("CARGO_MANIFEST_DIR"),
                            "/.github/ci-tests/retained_continuation/bridge.lean"
                        )),
                    ),
                ] {
                    std::fs::write(output.join(name), template).unwrap();
                }
            }
            let result = original_m.as_mut().poll(&mut cx);
            println!(
                "REPAIRED_M_AFTER_CURRENT_PREFIX seed={} same_future=true result={result:?}",
                seed_measure
            );
            assert_eq!(m_transport_polls(), baseline_m_polls + 1);
            #[cfg(not(miri))]
            {
                let records = captured.take();
                let bytes: Vec<_> = records
                    .iter()
                    .flat_map(|event| <[u8; 16]>::from(*event))
                    .collect();
                std::fs::write(output.join("capture.tap"), bytes).unwrap();
                std::fs::write(
                    output.join("capture-count.txt"),
                    format!(
                        "records={} checkpoint={:?}\n",
                        records.len(),
                        rv.tap().checkpoint()
                    ),
                )
                .unwrap();
                captured.set(records);
            }
            assert!(
                matches!(result, Poll::Ready(Ok(()))),
                "the same Future resumes only after current prerequisites"
            );
            let (frame, _) = network.queued_frame(MET);
            assert_eq!(frame.label().raw(), 26);
        }
        let offered = original_offer.await?;
        assert_eq!(offered.recv::<Measure>().await?, 222);
    }
    film.send::<Done>(&0).await?;
    assert_eq!(met.recv::<Done>().await?, 0);
    owner.send::<Loan<DEP>>(dep).await?;
    let _dep_returned = files.recv::<Loan<DEP>>().await?;
    owner.send::<Loan<FILM>>(film).await?;
    let _film_returned = files.recv::<Loan<FILM>>().await?;
    owner.send::<Loan<GDATA>>(gdata).await?;
    let _gdata_returned = files.recv::<Loan<GDATA>>().await?;
    owner.send::<Loan<DOSE>>(dose).await?;
    let _dose_returned = files.recv::<Loan<DOSE>>().await?;
    owner.send::<Loan<MET>>(met).await?;
    let _met_returned = files.recv::<Loan<MET>>().await?;
    owner.send::<Loan<CVD>>(cvd).await?;
    let _cvd_returned = files.recv::<Loan<CVD>>().await?;
    owner.send::<Loan<STEP>>(step).await?;
    let _step_returned = files.recv::<Loan<STEP>>().await?;
    assert!(stage_value.is_some(), "actual returned Stage remains owned");
    assert!(network.queue_is_empty());
    #[cfg(not(miri))]
    {
        let records = captured.take();
        let bytes: Vec<_> = records
            .iter()
            .flat_map(|event| <[u8; 16]>::from(*event))
            .collect();
        std::fs::write(output.join("complete-capture.tap"), bytes).unwrap();
        std::fs::write(
            output.join("complete-capture-count.txt"),
            format!(
                "records={} checkpoint={:?}\n",
                records.len(),
                rv.tap().checkpoint()
            ),
        )
        .unwrap();
    }
    println!(
        "REPAIRED_ONCE_PREFIX_AND_RETURNS_COMPLETE seed={} source_events=39 local_rows=64",
        seed_measure
    );
    Ok(())
}
