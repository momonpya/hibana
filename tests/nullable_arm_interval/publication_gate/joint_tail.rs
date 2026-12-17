#[derive(Default)]
struct WakeCounter(AtomicUsize);
impl Wake for WakeCounter {
    fn wake(self: Arc<Self>) { self.0.fetch_add(1, Ordering::SeqCst); }
    fn wake_by_ref(self: &Arc<Self>) { self.0.fetch_add(1, Ordering::SeqCst); }
}

// Retain both actual endpoint futures. Poll each initially, then only after
// its own actual wake. Never recreate the owned send or omit its receiver.
fn drive_final_return<S: Future, R: Future>(sender: S, receiver: R,
    events: &RefCell<Vec<tap::TapEvent>>, network: &TestTransport) -> (S::Output, R::Output) {
    let sender_wakes=Arc::new(WakeCounter::default());
    let receiver_wakes=Arc::new(WakeCounter::default());
    let sender_waker=Waker::from(sender_wakes.clone());
    let receiver_waker=Waker::from(receiver_wakes.clone());
    let mut sender=pin!(sender);
    let mut receiver=pin!(receiver);
    let mut sent=None;
    let mut received=None;
    let mut sender_seen=0;
    let mut receiver_seen=0;
    for round in 0..64 {
        let mut polled=false;
        if sent.is_none() && (round==0 || sender_seen!=sender_wakes.0.load(Ordering::SeqCst)) {
            sender_seen=sender_wakes.0.load(Ordering::SeqCst);
            let before=events.borrow().len();
            let result=sender.as_mut().poll(&mut Context::from_waker(&sender_waker));
            println!("AB_TAIL round={round} side=send ready={} wakes_before={} wakes_after={} new_events={}",
                result.is_ready(),sender_seen,sender_wakes.0.load(Ordering::SeqCst),events.borrow().len()-before);
            if let Poll::Ready(value)=result { sent=Some(value); }
            polled=true;
        }
        if received.is_none() && (round==0 || receiver_seen!=receiver_wakes.0.load(Ordering::SeqCst)) {
            receiver_seen=receiver_wakes.0.load(Ordering::SeqCst);
            let before=events.borrow().len();
            let result=receiver.as_mut().poll(&mut Context::from_waker(&receiver_waker));
            println!("AB_TAIL round={round} side=receive ready={} wakes_before={} wakes_after={} new_events={}",
                result.is_ready(),receiver_seen,receiver_wakes.0.load(Ordering::SeqCst),events.borrow().len()-before);
            if let Poll::Ready(value)=result { received=Some(value); }
            polled=true;
        }
        if sent.is_some() && received.is_some() { return (sent.take().unwrap(),received.take().unwrap()); }
        if !polled {
            for event in events.borrow().iter() {
                println!("AB_EVENT {} {} {} {} {}",event.ts(),event.id(),event.causal_key(),event.arg0(),event.arg1());
            }
            panic!("bounded joint-tail observation: quiescent after round={round}; send_ready={} recv_ready={} send_wakes={} recv_wakes={} queue_empty={}; not a general deadlock claim",
                sent.is_some(),received.is_some(),sender_seen,receiver_seen,network.queue_is_empty());
        }
    }
    panic!("bounded joint-tail observation exhausted 64 actual wake rounds; not a general deadlock claim");
}
