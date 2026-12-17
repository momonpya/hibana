use super::{
    BranchRecvPollRequest, Context, NonNull, OperationHandle, OutSlot, Poll, RawRecvOutput,
    WaiterTransfer,
};
impl<'cfg, T> crate::runtime::SessionKit<'cfg, T>
where
    T: crate::transport::Transport + 'cfg,
{
    pub(super) unsafe fn preview_payload_public_endpoint(
        ptr: NonNull<()>,
        effect: crate::eff::EffIndex,
        label: u8,
    ) -> Option<crate::eff::EventPayload> {
        // SAFETY: a completed RouteBranch retains its exclusive target borrow
        // and live actor allocation. Recover the actor through the original
        // stored pointer, without widening a shared header reborrow. Progress
        // and I/O remain untouched; the original program is immutable.
        let program = unsafe {
            ptr.cast::<super::KernelEndpointHeader>()
                .as_ref()
                .actor()
                .cast::<crate::endpoint::kernel::ResidentActor<'cfg, T>>()
                .as_ref()
                .context
                .program
        };
        let index = effect.dense_ordinal();
        if index >= program.columns.atom_count() {
            return None;
        }
        let atom = program.event_atom_at(index);
        (atom.label == label).then_some(atom.payload)
    }

    pub(super) unsafe fn init_public_offer_state_raw(
        ptr: NonNull<()>,
        handle: OperationHandle,
    ) -> crate::endpoint::kernel::PublicOpLease {
        unsafe {
            // SAFETY: offer-state initialization owns the carrier endpoint slot
            // selected by `handle` and installs only the public offer state.
            Self::initialize_public_lease(
                ptr,
                handle,
                super::recv::LeaseSource::Fresh,
                |endpoint| endpoint.init_public_offer_state(),
            )
        }
    }

    pub(super) unsafe fn begin_public_branch_recv_state_raw(
        ptr: NonNull<()>,
        handle: OperationHandle,
    ) -> crate::endpoint::kernel::PublicOpLease {
        unsafe {
            // SAFETY: branch-recv decode initialization owns the carrier
            // endpoint slot selected by `handle` and arms only public decode
            // state.
            Self::initialize_public_lease(
                ptr,
                handle,
                super::recv::LeaseSource::Preview,
                |kernel| kernel.begin_public_branch_recv_state(),
            )
        }
    }

    pub(super) unsafe fn poll_offer_public_endpoint(
        ptr: NonNull<()>,
        handle: OperationHandle,
        mode: crate::endpoint::OfferMode,
        cx: &mut Context<'_>,
        out: *mut Poll<crate::endpoint::RecvResult<crate::endpoint::public_types::PreviewMessage>>,
    ) {
        let mut waiters = WaiterTransfer::with_replacement(cx.waker());
        unsafe {
            // SAFETY: offer polling owns the carrier endpoint slot selected by
            // `handle`; the immutable preview snapshot is copied into the out slot
            // after the callback returns.
            Self::with_public_endpoint_mut_publish::<'cfg, _, _>(
                ptr,
                handle,
                Poll::Ready(Err(crate::endpoint::RecvError::Transport(
                    crate::transport::TransportError::Failed,
                ))),
                |kernel| kernel.poll_public_offer(mode, cx, &mut waiters),
                |poll| {
                    OutSlot::new(out).write(poll);
                    ((), false)
                },
            )
        };
    }

    pub(super) unsafe fn poll_branch_recv_public_endpoint(request: BranchRecvPollRequest<'_, '_>) {
        let BranchRecvPollRequest {
            ptr,
            handle,
            logical_label,
            payload_kind,
            validate,
            cx,
            out,
        } = request;
        let mut waiters = WaiterTransfer::with_replacement(cx.waker());
        unsafe {
            // SAFETY: branch recv polling owns the carrier endpoint slot
            // selected by `handle`; validation and payload staging stay inside
            // this decode poll callback.
            Self::with_public_endpoint_mut_publish::<'cfg, _, _>(
                ptr,
                handle,
                Poll::Ready(Err(crate::endpoint::RecvError::Transport(
                    crate::transport::TransportError::Failed,
                ))),
                |kernel| match kernel.poll_public_branch_recv(
                    logical_label,
                    payload_kind,
                    validate,
                    cx,
                    &mut waiters,
                ) {
                    Poll::Pending => Poll::Pending,
                    Poll::Ready(Ok(payload)) => {
                        Poll::Ready(Ok(RawRecvOutput::from_kernel(payload)))
                    }
                    Poll::Ready(Err(err)) => Poll::Ready(Err(err)),
                },
                |poll| {
                    let should_wake = poll.is_ready();
                    OutSlot::new(out).write(poll);
                    ((), should_wake)
                },
            )
        };
    }
}
