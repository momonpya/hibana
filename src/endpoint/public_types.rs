/// Exclusive access to one logical role's local protocol.
///
/// Successful operations advance the protocol. [`Endpoint::offer`] previews a
/// choice or an enabled input without advancing it, and [`Endpoint::par`]
/// borrows independent parts for concurrent execution.
///
/// An endpoint cannot be cloned. It can be moved as a message payload when the
/// global protocol permits, transferring the same role's continuation. A failed
/// or cancelled send never returns that transferred right to the sender.
///
/// The value borrows its local runtime for `'r` and is neither `Send` nor `Sync`.
/// Communication with another runtime goes through the transport.
pub struct Endpoint<'r, const ROLE: u8> {
    pub(super) owner: super::owner::EndpointOwner,
    pub(super) _borrow: core::marker::PhantomData<&'r mut ()>,
}

/// Preview of a selected branch or enabled input returned by [`Endpoint::offer`].
///
/// Inspect [`RouteBranch::label`] or [`RouteBranch::is`], then use
/// [`RouteBranch::recv`] or [`RouteBranch::send`] for the previewed operation.
/// Dropping a preview does not
/// advance the protocol. A self-role unit step is consumed with `recv` as a
/// local operation, without transport I/O.
pub struct RouteBranch<'e, 'r, const ROLE: u8> {
    pub(super) target: super::target::OperationTarget<'e, 'r, ROLE, PreviewMessage>,
}

// The original public surface bound also applies to no_std 32-bit builds.
const _: () = assert!(
    core::mem::size_of::<RouteBranch<'static, 'static, 0>>() <= 2 * core::mem::size_of::<usize>(),
    "RouteBranch<'_, '_, ROLE> must stay within the 2-word budget"
);

/// Immutable original-row identity copied from the selected resident event.
/// The existing reserved effect sentinel denotes no contract. This carries no
/// commit authority; the full payload remains in the pinned compiled program.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct PreviewMessage {
    pub(crate) label: u8,
    effect: [u8; 2],
}

impl PreviewMessage {
    #[inline]
    pub(crate) fn new(label: u8, effect: Option<crate::eff::EffIndex>) -> Self {
        let encoded = effect.map_or(u16::MAX, |effect| effect.dense_ordinal() as u16);
        Self {
            label,
            effect: encoded.to_le_bytes(),
        }
    }

    #[inline]
    pub(crate) fn effect(self) -> Option<crate::eff::EffIndex> {
        let encoded = u16::from_le_bytes(self.effect);
        (encoded != u16::MAX).then(|| crate::eff::EffIndex::from_dense_ordinal(encoded as usize))
    }
}
