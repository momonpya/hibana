//! Actual Endpoint observation using the parent's unchanged Steps.
use super::*;
use crate::runtime::tap::TapEvent;
use std::vec::Vec;

#[test]
fn nullable_later_foreign_resource_records_fresh_earlier_child_before_termination() {
    let source = g::Program::<Steps>::new();
    let p0 = crate::runtime::program::project::<0>(&source);
    let p1 = crate::runtime::program::project::<1>(&source);
    let p3 = crate::runtime::program::project::<3>(&source);
    let p4 = crate::runtime::program::project::<4>(&source);
    let p11 = crate::runtime::program::project::<11>(&source);
    let p12 = crate::runtime::program::project::<12>(&source);
    let p13 = crate::runtime::program::project::<13>(&source);
    let p15 = crate::runtime::program::project::<15>(&source);
    let projection: Vec<_> = crate::runtime::tap::projected(&p1).collect();
    let records = core::cell::Cell::new(Vec::<TapEvent>::new());
    let observe = |event| {
        let mut prior = records.take();
        prior.push(event);
        records.set(prior);
    };
    let network = TestTransport::new();
    let mut slab = [0u8; 128 * 1024];
    let mut storage = SessionKitStorage::<TestTransport>::uninit();
    let rv = storage
        .init()
        .rendezvous(&mut slab, network.clone())
        .unwrap();
    rv.observe(&observe);
    let capture = |name: &str| {
        let checkpoint = rv.tap().checkpoint().expect("unexhausted actual producer");
        let actual = records.take();
        super::save_later_prefix(
            &projection,
            &actual,
            checkpoint,
            1722,
            "retained-child",
            name,
            None,
        );
        records.set(actual);
    };
    let session = SessionId::new(1722);
    let mut issuer = rv.enter(session, &p0).unwrap();
    let mut owner = rv.enter(session, &p1).unwrap();
    let mut foreign = rv.enter(session, &p3).unwrap();
    let mut consumer = rv.enter(session, &p4).unwrap();
    let head = rv.enter(session, &p11).unwrap();
    let sink = rv.enter(session, &p12).unwrap();
    let resource = rv.enter(session, &p13).unwrap();
    let later = rv.enter(session, &p15).unwrap();
    ready(issuer.send::<Loan<11>>(head)).unwrap();
    let mut head = ready(owner.recv::<Loan<11>>()).unwrap();
    ready(issuer.send::<Loan<12>>(sink)).unwrap();
    let mut sink = ready(owner.recv::<Loan<12>>()).unwrap();
    ready(issuer.send::<Loan<15>>(later)).unwrap();
    let mut later = ready(owner.recv::<Loan<15>>()).unwrap();
    ready(head.send::<Start>(&1)).unwrap();
    assert_eq!(ready(foreign.recv::<Start>()).unwrap(), 1);
    ready(sink.send::<Loan<13>>(resource)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    ready(resource.send::<Trial>(&2)).unwrap();
    assert_eq!(ready(sink.recv::<Trial>()).unwrap(), 2);
    ready(sink.send::<TrialReply>(&3)).unwrap();
    assert_eq!(ready(resource.recv::<TrialReply>()).unwrap(), 3);
    ready(foreign.send::<Loan<13>>(resource)).unwrap();
    let returned = ready(sink.recv::<Loan<13>>()).unwrap();
    ready(foreign.send::<Receipt>(&4)).unwrap();
    assert_eq!(ready(sink.recv::<Receipt>()).unwrap(), 4);
    ready(owner.send::<Loan<11>>(head)).unwrap();
    let _retired_head = ready(issuer.recv::<Loan<11>>()).unwrap();
    ready(later.send::<LaterStart>(&10)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterStart>()).unwrap(), 10);
    ready(later.send::<LaterRate>(&11)).unwrap();
    assert_eq!(ready(foreign.recv::<LaterRate>()).unwrap(), 11);
    ready(foreign.send::<LaterRateReply>(&12)).unwrap();
    assert_eq!(ready(later.recv::<LaterRateReply>()).unwrap(), 12);
    ready(owner.send::<Loan<15>>(later)).unwrap();
    let _retired_later = ready(issuer.recv::<Loan<15>>()).unwrap();
    let mut cx = Context::from_waker(Waker::noop());
    let mut stop = pin!(owner.send::<Stop>(&-1));
    let mut receiving = pin!(consumer.recv::<Stop>());
    assert!(stop.as_mut().poll(&mut cx).is_pending());
    assert!(receiving.as_mut().poll(&mut cx).is_pending());
    ready(sink.send::<Loan<13>>(returned)).unwrap();
    let mut resource = ready(foreign.recv::<Loan<13>>()).unwrap();
    assert!(network.queue_is_empty());
    capture("00-later-resource-received");
    {
        let mut trial = pin!(resource.send::<Trial>(&20));
        let observed = trial.as_mut().poll(&mut cx);
        std::println!("LATER_OLD_CHILD cut=trial-send observed={observed:?}");
        capture("01-trial-original-poll");
        match observed {
            Poll::Ready(Ok(())) => (),
            Poll::Pending => {
                assert!(network.queue_is_empty());
                std::println!("LATER_OLD_CHILD complete=false trial_admitted=false result=Pending");
                return;
            }
            Poll::Ready(Err(error)) => {
                assert!(network.queue_is_empty());
                assert!(
                    error.is_unavailable()
                        || std::format!("{error:?}")
                            == "EndpointError { operation: \"send\", kind: OutOfOrder }"
                );
                std::println!(
                    "LATER_OLD_CHILD complete=false trial_admitted=false error={error:?}"
                );
                return;
            }
        }
    }
    // TestTransport's queue is identified by the logical target, not actor1.
    let trial_frame = network.queued_frame(12);
    std::println!("LATER_OLD_CHILD actual_trial_header={:?}", trial_frame.0);
    assert!(stop.as_mut().poll(&mut cx).is_pending());
    capture("01-stop-before-trial-receive");
    {
        let mut later_reply = pin!(resource.send::<LaterReply>(&21));
        let original_poll = later_reply.as_mut().poll(&mut cx);
        std::println!(
            "LATER_OLD_CHILD cut=later-reply-before-trial-receive observed={original_poll:?}"
        );
        capture("01-later-reply-original-poll");
        if let Poll::Ready(Err(error)) = &original_poll {
            assert!(
                error.is_unavailable()
                    || std::format!("{error:?}")
                        == "EndpointError { operation: \"send\", kind: OutOfOrder }"
            );
            std::println!(
                "LATER_OLD_CHILD complete=false trial_admitted=true later_reply_refused={error:?}"
            );
            return;
        }
        // Read existing source/cursor facts only; this does not admit an event.
        super::super::kernel(&sink, 12, |kernel| {
            let first = super::super::event(kernel, 11, 3, 100);
            let body = kernel
                .context
                .program
                .source_roll_containing(first, first + 1)
                .unwrap();
            let (_, _, end) = kernel.context.program.source_scope_bounds(body).unwrap();
            let departure = (end..kernel.context.program.columns.atom_count())
                .find(|&index| {
                    let atom = kernel.context.program.event_atom_at(index);
                    atom.from == 12
                        && atom.to == 3
                        && atom.payload == crate::eff::EventPayload::Endpoint(13)
                })
                .unwrap();
            let interval = kernel.nullable_interval(departure);
            std::println!(
                "LATER_OLD_CHILD owner_entry_local={:?} interval={:?}",
                kernel.nullable_entry_owner_is_local(body, 13),
                interval.map(|value| (
                    value.first,
                    value.departure,
                    value.returned,
                    kernel.nullable_interval_active(value)
                ))
            );
        });
        let next = {
            let mut offered = pin!(sink.offer_incoming());
            let observed = offered.as_mut().poll(&mut cx);
            capture("02-current-trial-offer-poll");
            match observed {
                Poll::Ready(Ok(next)) => next,
                Poll::Pending => {
                    std::println!(
                        "LATER_OLD_CHILD complete=false trial_accepted=true offer=Pending"
                    );
                    return;
                }
                Poll::Ready(Err(error)) => panic!("actual Trial offer failed: {error:?}"),
            }
        };
        assert_eq!(next.label(), 101);
        capture("03-current-trial-staged");
        {
            let mut actual_trial = pin!(next.recv::<Trial>());
            let observed = actual_trial.as_mut().poll(&mut cx);
            std::println!("LATER_OLD_CHILD cut=actual-trial-receive observed={observed:?}");
            capture("04-current-trial-receive-original-poll");
            let observed = match observed {
                Poll::Pending => {
                    let terminal = stop.as_mut().poll(&mut cx);
                    std::println!(
                        "LATER_OLD_CHILD cut=stop-while-trial-staged observed={terminal:?}"
                    );
                    capture("05-current-trial-pending-stop-poll");
                    assert!(terminal.is_pending());
                    let resumed = actual_trial.as_mut().poll(&mut cx);
                    std::println!(
                        "LATER_OLD_CHILD cut=same-trial-receive-repoll observed={resumed:?}"
                    );
                    capture("06-same-current-trial-receive-repoll");
                    resumed
                }
                ready => ready,
            };
            match observed {
                Poll::Ready(Ok(value)) => assert_eq!(value, 20),
                Poll::Pending => {
                    std::println!(
                        "LATER_OLD_CHILD complete=false trial_accepted=true trial_received=false same_receive=Pending reverse_reply_sent=false"
                    );
                    return;
                }
                Poll::Ready(Err(error)) => {
                    std::println!(
                        "LATER_OLD_CHILD complete=false trial_received=false receive={error:?}"
                    );
                    assert!(
                        error.is_unavailable()
                            || std::format!("{error:?}")
                                == "EndpointError { operation: \"recv\", kind: OutOfOrder }"
                    );
                    return;
                }
            }
        }
        capture("07-current-trial-received");
        ready(sink.send::<TrialReply>(&22)).unwrap();
        capture("08-current-trial-reply-queued-unreceived");
        // Only Pending is repolled; completed Futures are never polled twice.
        let resumed = match original_poll {
            Poll::Pending => later_reply.as_mut().poll(&mut cx),
            Poll::Ready(Ok(())) => Poll::Ready(Ok(())),
            Poll::Ready(Err(_)) => unreachable!(),
        };
        std::println!("LATER_OLD_CHILD cut=later-reply-after-trial-receive observed={resumed:?}");
        capture("09-later-reply-after-current-trial");
        match resumed {
            Poll::Ready(Ok(())) => (),
            Poll::Pending => {
                std::println!(
                    "LATER_OLD_CHILD complete=false current_reply_unreceived=true later_reply=Pending"
                );
                return;
            }
            Poll::Ready(Err(error)) => {
                assert!(
                    error.is_unavailable()
                        || std::format!("{error:?}")
                            == "EndpointError { operation: \"send\", kind: OutOfOrder }"
                );
                std::println!(
                    "LATER_OLD_CHILD complete=false current_reply_unreceived=true later_reply={error:?}"
                );
                return;
            }
        }
    }
    let unreceived_reply = network.queued_frame(13);
    {
        let mut actual_later = pin!(sink.recv::<LaterReply>());
        let observed = actual_later.as_mut().poll(&mut cx);
        std::println!("LATER_OLD_CHILD cut=actual-later-reply-receive observed={observed:?}");
        capture("10-later-reply-receive-poll");
        match observed {
            Poll::Ready(Ok(value)) => assert_eq!(value, 21),
            Poll::Pending => {
                std::println!("LATER_OLD_CHILD complete=false later_receive=Pending");
                return;
            }
            Poll::Ready(Err(error)) => {
                assert!(
                    error.is_unavailable()
                        || std::format!("{error:?}")
                            == "EndpointError { operation: \"recv\", kind: OutOfOrder }"
                );
                std::println!("LATER_OLD_CHILD complete=false later_receive={error:?}");
                return;
            }
        }
    }
    assert_eq!(network.queued_frame(13), unreceived_reply);
    {
        let mut handback = pin!(foreign.send::<Loan<13>>(resource));
        let observed = handback.as_mut().poll(&mut cx);
        std::println!("LATER_OLD_CHILD cut=actual-resource-return-send observed={observed:?}");
        capture("11-resource-return-poll");
        match observed {
            Poll::Ready(Ok(())) => (),
            Poll::Pending => {
                assert_eq!(network.queued_frame(13), unreceived_reply);
                std::println!(
                    "LATER_OLD_CHILD complete=false current_reply_unreceived=true return=Pending"
                );
                return;
            }
            Poll::Ready(Err(error)) => {
                assert!(
                    error.is_unavailable()
                        || std::format!("{error:?}")
                            == "EndpointError { operation: \"send\", kind: OutOfOrder }"
                );
                std::println!(
                    "LATER_OLD_CHILD complete=false current_reply_unreceived=true return={error:?}"
                );
                return;
            }
        }
    }
    let _returned = {
        let mut actual_return = pin!(sink.recv::<Loan<13>>());
        let observed = actual_return.as_mut().poll(&mut cx);
        capture("12-resource-return-receive-original-poll");
        match observed {
            Poll::Ready(Ok(value)) => value,
            Poll::Pending => {
                std::println!(
                    "LATER_OLD_CHILD complete=false return_receive=Pending current_reply_unreceived=true"
                );
                return;
            }
            Poll::Ready(Err(error)) => {
                std::println!("LATER_OLD_CHILD complete=false return_receive={error:?}");
                assert!(error.is_unavailable());
                return;
            }
        }
    };
    assert_eq!(network.queued_frame(13), unreceived_reply);
    capture("12-resource-return-received-current-child-reply-unreceived");
    let observed_stop = stop.as_mut().poll(&mut cx);
    std::println!("LATER_OLD_CHILD cut=same-terminal-stop observed={observed_stop:?}");
    capture("13-terminal-stop-original-poll");
    match observed_stop {
        Poll::Ready(Ok(())) => {
            panic!("an unreceived current child Reply cannot be certified by an old outer Receipt")
        }
        Poll::Pending => assert!(receiving.as_mut().poll(&mut cx).is_pending()),
        Poll::Ready(Err(error)) => {
            assert!(
                error.is_unavailable()
                    || std::format!("{error:?}")
                        == "EndpointError { operation: \"send\", kind: OutOfOrder }"
            );
        }
    }
    std::println!(
        "LATER_OLD_CHILD complete=false current_reply_unreceived=true stop_accepted=false"
    );
}
