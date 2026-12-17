// # Unsafe Owner Contract
//
// This fragment owns only the public endpoint facade's carrier dispatch
// boundary. Each unsafe call dereferences the rendezvous-installed endpoint
// carrier header and forwards the issued role/generation tag to the kernel owner. The
// endpoint borrow keeps role-local aliasing exclusive; this fragment must not
// cache raw kernel pointers or publish progress without the carrier operation.

use super::{
    Endpoint, EndpointError, RecvResult, RouteBranch, SendResult, carrier, futures::OfferFuture,
    kernel,
};
use crate::transport::wire::{CodecError, Payload};
use core::task::{Context, Poll};

impl<'r, const ROLE: u8> Endpoint<'r, ROLE> {
    #[inline]
    fn new(
        ptr: core::ptr::NonNull<carrier::KernelEndpointHeader>,
        handle: carrier::EndpointHandle,
    ) -> Self {
        // SAFETY: the rendezvous attachment retains this issued actor for 'r.
        match unsafe { super::owner::EndpointOwner::new(ptr, handle).into_endpoint() } {
            Ok(endpoint) => endpoint,
            Err(_owner) => crate::invariant(),
        }
    }

    #[inline]
    pub(crate) fn from_handle(
        ptr: core::ptr::NonNull<carrier::KernelEndpointHeader>,
        handle: carrier::EndpointHandle,
    ) -> Self {
        Self::new(ptr, handle)
    }

    #[inline]
    /// Send the next message permitted by the local protocol.
    ///
    /// Ordinary payloads are borrowed. An [`Endpoint`] payload moves into the send
    /// future when it is created, so the sender can no longer use that value.
    /// Cancelling or failing the send does not return the transferred right.
    /// Dropping an unfinished owned-send future faults the local session run,
    /// including when a deadline cancels it before its first poll.
    /// An unfinished predecessor on this view or payload returns `OutOfOrder`.
    ///
    /// Success means the transport accepted the frame, not that the peer has
    /// received it. Dropping a pending send invokes the transport's cancellation
    /// contract. A protocol mismatch faults the local session run.
    pub fn send<'a, 'e, M>(
        &'e mut self,
        payload: <M::Payload as crate::global::PayloadSpec>::SendArgument<'a, 'r>,
    ) -> impl super::SendRequest + 'a + use<'a, 'e, 'r, M, ROLE>
    where
        M: crate::g::Message + 'a,
        M::Payload: 'a,
        'e: 'a,
        'r: 'e,
    {
        <M::Payload as crate::global::PayloadSpec>::send::<M, ROLE>(
            super::target::OperationTarget::new(self),
            payload,
        )
    }

    #[inline]
    /// Receive the next message permitted by the local protocol.
    ///
    /// The message label and payload format must match `M`. Fixed-size payloads
    /// reject trailing bytes. Decoded data may borrow the receive buffer until
    /// this endpoint borrow ends.
    ///
    /// An [`Endpoint`] payload returns the transferred role's continuation, tied to
    /// the receiving runtime rather than the temporary frame borrow. The caller
    /// can retain it while using this endpoint for other protocol operations.
    /// A rejected frame or transport error faults the local session run.
    pub fn recv<'e, M>(
        &'e mut self,
    ) -> impl core::future::Future<
        Output = Result<
            <M::Payload as crate::global::PayloadSpec>::Received<'e, 'r>,
            EndpointError,
        >,
    > + 'e
    where
        M: crate::g::Message + 'e,
        'r: 'e,
    {
        <M::Payload as crate::global::PayloadSpec>::recv::<M, ROLE>(
            super::target::OperationTarget::new(self),
        )
    }

    #[inline]
    /// Preview a protocol choice, input or affine transfer without advancing it.
    ///
    /// Returns a [`RouteBranch`] whose
    /// [`RouteBranch::label`] identifies the previewed operation. After a branch
    /// is selected, later calls can preview its next send or incoming receive.
    /// Dropping the future before completion leaves endpoint progress unchanged.
    /// An enabled ordinary input can also be previewed, including a roll's
    /// next visit or its continuation. Such an input makes no route decision.
    /// An enabled ordinary Endpoint transfer can also be previewed. Its typed
    /// [`RouteBranch::send`] still needs the actual owned Endpoint value and
    /// rechecks its source and custody. The preview does not reserve that value.
    /// An ordinary wire output must be sent explicitly with its actual data.
    /// Use [`Endpoint::recv`] when the expected message is known.
    /// Choices resolved by the application require a registered resolver.
    ///
    /// When independent choices are ready together, their preview order is
    /// unspecified. Use `g::seq` for a required order. Borrow `g::par` fragments
    /// with [`Endpoint::par`] and poll them concurrently to keep them independent.
    pub fn offer<'e>(
        &'e mut self,
    ) -> impl core::future::Future<
        Output = core::result::Result<RouteBranch<'e, 'r, ROLE>, EndpointError>,
    > + 'e {
        OfferFuture::new(super::target::OperationTarget::new(self))
    }

    #[inline]
    /// Preview inputs and source-enabled outputs with the exact message types in `Messages`.
    ///
    /// Keeps incoming operations, affine outputs, local actions and terminal
    /// arms supported by [`Endpoint::offer`]. Wire outputs require a listed
    /// label and payload schema, including outputs exposed by an already
    /// resolved route. `Messages` is one message type or a sealed tuple of
    /// message types. An empty tuple omits all unframed wire output previews.
    /// The original source and resolver still determine each route arm;
    /// interest cannot select a different arm. This lets actual output data
    /// remain pending while independent inputs and available outputs proceed.
    ///
    /// Interest does not create a frame, advance progress, satisfy a predecessor,
    /// or supply a payload. [`RouteBranch::send`] still requires the real typed
    /// argument and rechecks the current source, borrow and custody conditions.
    /// Preview order among independently enabled operations is unspecified.
    pub fn offer_with_send<'e, Messages>(
        &'e mut self,
    ) -> impl core::future::Future<
        Output = core::result::Result<RouteBranch<'e, 'r, ROLE>, EndpointError>,
    > + 'e
    where
        Messages: super::MessageSet + 'e,
    {
        OfferFuture::with_send::<Messages>(super::target::OperationTarget::new(self))
    }

    #[inline]
    /// Preview an actually arriving protocol input without advancing it.
    ///
    /// Uses the same source, ownership, frame and predecessor checks as
    /// [`Endpoint::offer`], but does not select an outgoing operation or resolve
    /// a choice without incoming evidence. This lets one data owner wait for
    /// another input while it retains an unanswered request and its own queue.
    /// Pending and cancellation retain the ordinary offer contract.
    ///
    /// The returned branch is a transport receive, including an Endpoint
    /// transfer. Local actions and terminal arms require [`Endpoint::offer`].
    /// An already parked outgoing/local/terminal preview is incompatible with
    /// this operation and produces the usual protocol-invariant failure.
    pub fn offer_incoming<'e>(
        &'e mut self,
    ) -> impl core::future::Future<
        Output = core::result::Result<RouteBranch<'e, 'r, ROLE>, EndpointError>,
    > + 'e {
        OfferFuture::incoming(super::target::OperationTarget::new(self))
    }

    /// Wait for an incoming operation with one of the exact contracts in `Messages`.
    ///
    /// Uses the same source, custody, frame, predecessor and borrow checks as
    /// [`Endpoint::offer_incoming`]. The sealed set narrows this wait's interest;
    /// it grants no operation. Unlisted inputs remain on their original lanes
    /// for later receives, even when already observed. Outgoing, local and
    /// terminal operations are not selected. Pending cancellation preserves
    /// the ordinary offer contract. An empty set has no interested input.
    ///
    /// `Messages` is one message type or a sealed tuple. Matching includes the
    /// logical label and exact payload schema. This is the complement of
    /// [`Endpoint::offer_incoming_except`]'s exclusion set, with the same handling
    /// of an incompatible already parked preview.
    pub fn offer_incoming_for<'e, Messages>(
        &'e mut self,
    ) -> impl core::future::Future<
        Output = core::result::Result<RouteBranch<'e, 'r, ROLE>, EndpointError>,
    > + 'e
    where
        Messages: super::MessageSet + 'e,
    {
        OfferFuture::incoming_for::<Messages>(super::target::OperationTarget::new(self))
    }

    /// Wait for an incoming operation except the exact message types in `Messages`.
    ///
    /// Uses the same source, custody, frame, predecessor and borrow checks as
    /// [`Endpoint::offer_incoming`]. The sealed set narrows only this wait's
    /// interest. An excluded input is not received, decoded or committed;
    /// any observed preamble is retained on its original lane while independent
    /// interested inputs remain polled. Later typed receives or offers can
    /// consume that same input normally. An empty tuple preserves incoming-only
    /// behavior. Pending cancellation keeps the ordinary offer contract.
    ///
    /// Exclusion compares both the label and payload schema. It cannot select
    /// outgoing/local/terminal operations or authorize an effect. An incompatible
    /// already parked route preview is a protocol-invariant error, as with
    /// incoming-only offers; this operation does not undo a prior preview.
    pub fn offer_incoming_except<'e, Messages>(
        &'e mut self,
    ) -> impl core::future::Future<
        Output = core::result::Result<RouteBranch<'e, 'r, ROLE>, EndpointError>,
    > + 'e
    where
        Messages: super::MessageSet + 'e,
    {
        OfferFuture::incoming_except::<Messages>(super::target::OperationTarget::new(self))
    }
}

impl<'e, 'r, const ROLE: u8, D> super::target::OperationTarget<'e, 'r, ROLE, D> {
    #[inline]
    fn ops(&self) -> &carrier::EndpointOps {
        /* SAFETY: `Endpoint::from_handle` stores a non-null `KernelEndpointHeader`
        pointer installed by the rendezvous carrier; the header remains pinned for
        `'r`, and this shared read exposes only the immutable ops table. */
        unsafe { self.parts().0.as_ref().ops() }
    }

    #[inline]
    fn erased_ptr(&self) -> core::ptr::NonNull<()> {
        self.parts().0.cast()
    }

    #[inline]
    pub(super) fn preview_payload(
        &self,
        effect: crate::eff::EffIndex,
        label: u8,
    ) -> Option<crate::eff::EventPayload> {
        // SAFETY: the target retains its Endpoint or parallel arm's exclusive
        // borrow and pinned actor. This private accessor reads only the same
        // immutable compiled program, without entering a mutable kernel lease.
        unsafe { (self.ops().preview_payload)(self.erased_ptr(), effect, label) }
    }

    #[inline]
    pub(super) fn release_public_operation(&mut self) {
        unsafe {
            /* SAFETY: this target retains its exclusive whole-view or arm
            borrow. The carrier validates the issued generation and the
            compiled region, and serializes synchronous kernel entries. */
            (self.ops().release_operation)(self.erased_ptr(), self.parts().1);
        }
    }

    #[inline]
    #[must_use]
    fn call_lease_op(
        &mut self,
        op: unsafe fn(core::ptr::NonNull<()>, carrier::OperationHandle) -> kernel::PublicOpLease,
    ) -> kernel::PublicOpLease {
        unsafe {
            /* SAFETY: this target retains its exclusive whole-view or arm
            borrow. The carrier validates the issued generation and compiled
            region before installing this operation's resident state. */
            op(self.erased_ptr(), self.parts().1)
        }
    }

    #[inline]
    #[must_use]
    pub(super) fn init_public_offer_state(&mut self) -> kernel::PublicOpLease {
        self.call_lease_op(self.ops().init_public_offer_state)
    }

    #[inline]
    pub(super) fn begin_public_send_state(
        &mut self,
        logical_label: u8,
        payload_kind: crate::eff::EventPayload,
        acquisition: carrier::SendAcquisition<'_>,
    ) -> SendResult<()> {
        // SAFETY: the issued handle and pinned carrier belong to this uniquely
        // borrowed Endpoint. The callback only records acquisition and never calls user code.
        unsafe {
            (self.ops().init_public_send_state)(
                self.erased_ptr(),
                self.parts().1,
                logical_label,
                payload_kind,
                acquisition,
            )
        }
    }

    #[inline]
    #[must_use]
    pub(super) fn init_public_recv_state(
        &mut self,
        logical_label: u8,
        payload_kind: crate::eff::EventPayload,
    ) -> kernel::PublicOpLease {
        // SAFETY: this target owns the operation borrow for its live view.
        unsafe {
            (self.ops().init_public_recv_state)(
                self.erased_ptr(),
                self.parts().1,
                logical_label,
                payload_kind,
            )
        }
    }

    #[inline]
    #[must_use]
    pub(super) fn begin_public_branch_recv_state(&mut self) -> kernel::PublicOpLease {
        self.call_lease_op(self.ops().begin_public_branch_recv_state)
    }
}

struct PollBoundary<T, E, F: FnMut()> {
    out: Poll<Result<T, E>>,
    admission: bool,
    interrupt: F,
}

impl<T, E, F: FnMut()> Drop for PollBoundary<T, E, F> {
    fn drop(&mut self) {
        if matches!(self.out, Poll::Ready(Err(_))) || (!self.admission && self.out.is_ready()) {
            (self.interrupt)();
        }
    }
}

impl<'e, 'r, const ROLE: u8, D: Copy> super::target::OperationTarget<'e, 'r, ROLE, D> {
    /// Raw callbacks publish into an initialized Pending slot before any further
    /// drain or wake. If publication was terminal, an unwind records interruption
    /// before dropping the owned result. Normal return moves the result out.
    fn poll_at_boundary<T, E>(
        &mut self,
        admission: bool,
        dispatch: impl FnOnce(
            &carrier::EndpointOps,
            core::ptr::NonNull<()>,
            carrier::OperationHandle,
            *mut Poll<Result<T, E>>,
        ),
    ) -> Poll<Result<T, E>> {
        let (ptr, handle) = self.parts();
        // SAFETY: the exclusive target borrow keeps the immutable vtable installed
        // for this operation. Changing its local discriminant does not change ptr.
        let ops = unsafe { ptr.as_ref().ops() };
        let mut boundary = PollBoundary {
            out: Poll::Pending,
            admission,
            interrupt: || self.interrupt(),
        };
        dispatch(ops, ptr.cast(), handle, &raw mut boundary.out);
        core::mem::replace(&mut boundary.out, Poll::Pending)
    }
    #[inline]
    pub(super) fn poll_recv(
        &mut self,
        logical_label: u8,
        payload_kind: crate::eff::EventPayload,
        validate: for<'a> fn(Payload<'a>) -> Result<(), CodecError>,
        cx: &mut Context<'_>,
    ) -> Poll<RecvResult<carrier::RawRecvOutput>> {
        self.poll_at_boundary(false, |ops, ptr, handle, out| {
            // SAFETY: the unique borrow selects this live carrier. The output
            // slot is initialized and remains valid throughout the callback.
            unsafe {
                (ops.poll_recv)(carrier::RecvPollRequest {
                    ptr,
                    handle,
                    logical_label,
                    payload_kind,
                    validate,
                    cx,
                    out,
                });
            }
        })
    }

    #[inline]
    pub(super) fn poll_offer(
        &mut self,
        mode: super::OfferMode,
        cx: &mut Context<'_>,
    ) -> Poll<RecvResult<super::public_types::PreviewMessage>> {
        self.poll_at_boundary(false, |ops, ptr, handle, out| {
            // SAFETY: the live operation target and output slot span this call.
            unsafe { (ops.poll_offer)(ptr, handle, mode, cx, out) }
        })
    }

    #[inline]
    pub(super) fn poll_branch_recv(
        &mut self,
        logical_label: u8,
        payload_kind: crate::eff::EventPayload,
        validate: for<'a> fn(Payload<'a>) -> Result<(), CodecError>,
        cx: &mut Context<'_>,
    ) -> Poll<RecvResult<carrier::RawRecvOutput>> {
        self.poll_at_boundary(false, |ops, ptr, handle, out| {
            // SAFETY: the unique borrow selects this live carrier. The output
            // slot is initialized and remains valid throughout the callback.
            unsafe {
                (ops.poll_branch_recv)(carrier::BranchRecvPollRequest {
                    ptr,
                    handle,
                    logical_label,
                    payload_kind,
                    validate,
                    cx,
                    out,
                });
            }
        })
    }

    #[inline]
    pub(crate) fn poll_send_admission(
        &mut self,
        waiters: carrier::WaiterTransfer,
    ) -> Poll<SendResult<()>> {
        self.poll_at_boundary(true, |ops, ptr, handle, out| {
            // SAFETY: the erased slot has the type selected by this send callback.
            unsafe { (ops.poll_send_admission)(ptr, handle, waiters, out.cast()) }
        })
    }

    #[inline]
    pub(crate) fn poll_send(
        &mut self,
        cx: &mut Context<'_>,
        waiters: carrier::WaiterTransfer,
    ) -> Poll<SendResult<kernel::SendCommitOutcome<'r>>> {
        self.poll_at_boundary(false, |ops, ptr, handle, out| {
            // SAFETY: the erased slot has the type selected by this send callback.
            unsafe { (ops.poll_send)(ptr, handle, cx, waiters, out.cast()) }
        })
    }
}
