//! A completed child choice must not hide an admitted forward parallel group.
use super::common;
use hibana::{
    Endpoint, g,
    runtime::{SessionKitStorage, ids::SessionId, program::project},
};

type Loan<'r> = g::Msg<20, Endpoint<'r, 4>>;
type Begin = g::Msg<21, u32>;
type Published = g::Msg<22, u32>;
type Refused = g::Msg<23, u32>;
type Reply = g::Msg<24, u32>;
type FinishInput = g::Msg<25, u32>;
type Finish = g::Msg<26, u32>;
type LeftDone = g::Msg<27, u32>;
type RightDone = g::Msg<28, u32>;

#[hibana_runtime::main(crate::in_process::InProcess::default())]
#[test]
async fn an_old_completed_child_choice_does_not_hide_parallel_owned_cleanup()
-> Result<(), hibana::EndpointError> {
    let finish = g::seq(g::send::<4, 2, FinishInput>(), g::send::<2, 1, Finish>());
    let update = g::seq(
        g::send::<4, 2, Begin>(),
        g::seq(
            g::route(g::send::<2, 1, Published>(), g::send::<2, 1, Refused>()),
            g::send::<2, 4, Reply>(),
        ),
    );
    let authorized = g::seq(
        g::send::<2, 1, Published>(),
        g::par(
            g::send::<1, 3, Published>(),
            g::seq(
                g::send::<2, 4, Reply>(),
                g::route(g::seq(update.roll(), finish), finish),
            ),
        ),
    );
    let declined = g::seq(
        g::send::<2, 1, Refused>(),
        g::par(g::send::<1, 3, Refused>(), g::send::<2, 4, Reply>()),
    );
    let withdraw = g::seq(finish, g::send::<1, 3, Finish>());
    let attempt = g::route(
        g::seq(g::send::<4, 2, Begin>(), g::route(authorized, declined)),
        withdraw,
    )
    .roll();
    let source = g::seq(
        g::send::<0, 1, Loan>(),
        g::seq(
            attempt,
            g::par(
                g::send::<1, 0, Loan>(),
                g::par(g::send::<1, 2, LeftDone>(), g::send::<1, 3, RightDone>()),
            ),
        ),
    );
    for decline_first in [false, true] {
        for update_refused in [false, true] {
            for parked_preview in [false, true] {
                let sid = SessionId::new(
                    17220
                        + 4 * u32::from(decline_first)
                        + 2 * u32::from(update_refused)
                        + u32::from(parked_preview),
                );
                let network = common::TestTransport::new();
                let [mut aa, mut bb, mut cc, mut dd] = [[0; 32 * 1024]; 4];
                let [mut a, mut b, mut c, mut d] =
                    core::array::from_fn(|_| SessionKitStorage::uninit());
                let owner = a.init().rendezvous(&mut aa, network.clone()).unwrap();
                let pub_rv = b.init().rendezvous(&mut bb, network.clone()).unwrap();
                let report_rv = c.init().rendezvous(&mut cc, network.clone()).unwrap();
                let worker_rv = d.init().rendezvous(&mut dd, network.clone()).unwrap();
                let mut initial = owner.enter(sid, &project::<0>(&source)).unwrap();
                let mut publisher = pub_rv.enter(sid, &project::<1>(&source)).unwrap();
                let mut reporter = report_rv.enter(sid, &project::<2>(&source)).unwrap();
                let mut worker = worker_rv.enter(sid, &project::<3>(&source)).unwrap();
                initial
                    .send::<Loan>(owner.enter(sid, &project::<4>(&source)).unwrap())
                    .await?;
                let mut control = publisher.recv::<Loan>().await?;
                if decline_first {
                    control.send::<Begin>(&0).await?;
                    reporter.recv::<Begin>().await?;
                    reporter.send::<Refused>(&0).await?;
                    publisher.recv::<Refused>().await?;
                    publisher.send::<Refused>(&0).await?;
                    worker.recv::<Refused>().await?;
                    reporter.send::<Reply>(&0).await?;
                    control.recv::<Reply>().await?;
                }
                control.send::<Begin>(&1).await?;
                reporter.recv::<Begin>().await?;
                reporter.send::<Published>(&1).await?;
                publisher.recv::<Published>().await?;
                publisher.send::<Published>(&1).await?;
                worker.recv::<Published>().await?;
                reporter.send::<Reply>(&1).await?;
                control.recv::<Reply>().await?;
                control.send::<Begin>(&2).await?;
                reporter.recv::<Begin>().await?;
                if update_refused {
                    reporter.send::<Refused>(&2).await?;
                } else {
                    reporter.send::<Published>(&2).await?;
                }
                if parked_preview {
                    let label = publisher.offer().await?.label();
                    assert_eq!(label, if update_refused { 23 } else { 22 });
                    // The accepted incoming frame belongs to the old current
                    // group. A future three-arm cleanup must not strand it.
                    assert!(publisher.par::<3>().is_err());
                    {
                        let [left, mut right] = publisher.par()?;
                        if update_refused {
                            assert_eq!(right.recv::<Refused>().await?, 2);
                        } else {
                            assert_eq!(right.recv::<Published>().await?, 2);
                        }
                        // Only the update's message was committed. Its real
                        // reply and Finish remain on this fragment, below.
                        reporter.send::<Reply>(&2).await?;
                        control.recv::<Reply>().await?;
                        control.send::<FinishInput>(&3).await?;
                        reporter.recv::<FinishInput>().await?;
                        reporter.send::<Finish>(&3).await?;
                        assert_eq!(right.recv::<Finish>().await?, 3);
                        drop(left);
                    }
                } else {
                    if update_refused {
                        publisher.recv::<Refused>().await?;
                    } else {
                        publisher.recv::<Published>().await?;
                    }
                    // This view's current Finish is still required. Merely
                    // retaining an earlier declined visit cannot skip it.
                    assert!(publisher.par::<3>().is_err());
                    reporter.send::<Reply>(&2).await?;
                    control.recv::<Reply>().await?;
                    control.send::<FinishInput>(&3).await?;
                    reporter.recv::<FinishInput>().await?;
                    reporter.send::<Finish>(&3).await?;
                    publisher.recv::<Finish>().await?;
                }
                // Width remains a check on the selected forward group. It
                // cannot choose an old two-arm repeat to fit the request.
                assert!(publisher.par::<2>().is_err());
                {
                    let [mut file, mut left, mut right] = publisher.par()?;
                    file.send::<Loan>(control).await?;
                    drop(initial.recv::<Loan>().await?);
                    left.send::<LeftDone>(&4).await?;
                    assert_eq!(reporter.recv::<LeftDone>().await?, 4);
                    right.send::<RightDone>(&5).await?;
                    assert_eq!(worker.recv::<RightDone>().await?, 5);
                }
                assert!(network.queue_is_empty());
            }
        }
    }
    Ok(())
}
