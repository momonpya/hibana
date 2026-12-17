use core::{
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};
pub use hibana::runtime;
use hibana::{Endpoint, g};
use runtime::{SessionKitStorage, ids::SessionId};
mod common;
use common::TestTransport;
fn ready<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => {
            panic!("expected this exact scheduled public call to complete in one poll")
        }
    }
}
#[path = "nullable_view_completion/negative.rs"]
mod negatives;
#[path = "nullable_view_completion/positive.rs"]
mod regression;
