use super::EndpointLeaseId;
use core::cell::Cell;

#[cfg(kani)]
#[path = "access_state/kani.rs"]
mod proofs;

#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(kani, derive(::kani::Arbitrary))]
pub(crate) enum RendezvousAccessState {
    Available = 0,
    RegistryLease = 1,
    ScratchLease = 2,
    EndpointOperation(EndpointLeaseId) = 3,
    EndpointScratchLease(EndpointLeaseId) = 4,
    AvailableWake = 5,
    RegistryLeaseWake = 6,
    ScratchLeaseWake = 7,
    EndpointOperationWake(EndpointLeaseId) = 8,
    EndpointScratchLeaseWake(EndpointLeaseId) = 9,
}

impl RendezvousAccessState {
    /// Deferred disposal notification shares the existing access-state word.
    /// It is independent of authority, source progress and lease identity.
    #[inline]
    pub(crate) const fn without_wake(self) -> Self {
        match self {
            Self::AvailableWake => Self::Available,
            Self::RegistryLeaseWake => Self::RegistryLease,
            Self::ScratchLeaseWake => Self::ScratchLease,
            Self::EndpointOperationWake(actor) => Self::EndpointOperation(actor),
            Self::EndpointScratchLeaseWake(actor) => Self::EndpointScratchLease(actor),
            state => state,
        }
    }

    #[inline]
    pub(crate) const fn has_pending_wake(self) -> bool {
        matches!(
            self,
            Self::AvailableWake
                | Self::RegistryLeaseWake
                | Self::ScratchLeaseWake
                | Self::EndpointOperationWake(_)
                | Self::EndpointScratchLeaseWake(_)
        )
    }

    #[inline]
    pub(crate) const fn request_wake(self) -> Self {
        match self {
            Self::Available => Self::AvailableWake,
            Self::RegistryLease => Self::RegistryLeaseWake,
            Self::ScratchLease => Self::ScratchLeaseWake,
            Self::EndpointOperation(actor) => Self::EndpointOperationWake(actor),
            Self::EndpointScratchLease(actor) => Self::EndpointScratchLeaseWake(actor),
            state => state,
        }
    }

    #[inline]
    const fn carry_wake_to(self, next: Self) -> Self {
        if self.has_pending_wake() {
            next.request_wake()
        } else {
            next
        }
    }

    #[inline]
    pub(crate) const fn is_available(self) -> bool {
        matches!(self, Self::Available | Self::AvailableWake)
    }

    #[inline]
    pub(crate) const fn begin_registry(self) -> Option<Self> {
        if self.is_available() {
            Some(self.carry_wake_to(Self::RegistryLease))
        } else {
            None
        }
    }

    #[inline]
    pub(crate) const fn finish_registry(self) -> Option<Self> {
        match self {
            Self::RegistryLease => Some(Self::Available),
            Self::RegistryLeaseWake => Some(Self::AvailableWake),
            _ => None,
        }
    }

    #[inline]
    pub(crate) const fn begin_endpoint_operation(self, actor: EndpointLeaseId) -> Option<Self> {
        if self.is_available() {
            Some(self.carry_wake_to(Self::EndpointOperation(actor)))
        } else {
            None
        }
    }

    #[inline]
    pub(crate) const fn finish_endpoint_operation(self, actor: EndpointLeaseId) -> Option<Self> {
        match self.without_wake() {
            Self::EndpointOperation(owner) if owner.0 == actor.0 => {
                Some(self.carry_wake_to(Self::Available))
            }
            _ => None,
        }
    }

    #[inline]
    pub(crate) const fn begin_scratch(self) -> Option<(Self, Self)> {
        match self.without_wake() {
            Self::Available => Some((self.carry_wake_to(Self::ScratchLease), self)),
            Self::EndpointOperation(actor) => {
                Some((self.carry_wake_to(Self::EndpointScratchLease(actor)), self))
            }
            _ => None,
        }
    }

    #[inline]
    pub(crate) const fn finish_scratch(self) -> Option<Self> {
        match self.without_wake() {
            Self::ScratchLease => Some(self.carry_wake_to(Self::Available)),
            Self::EndpointScratchLease(actor) => {
                Some(self.carry_wake_to(Self::EndpointOperation(actor)))
            }
            _ => None,
        }
    }
}

pub(crate) struct EndpointOperationLease<'r> {
    state: &'r Cell<RendezvousAccessState>,
    actor: EndpointLeaseId,
}

impl<'r> EndpointOperationLease<'r> {
    const fn new(state: &'r Cell<RendezvousAccessState>, actor: EndpointLeaseId) -> Self {
        Self { state, actor }
    }

    pub(crate) fn try_acquire(
        state: &'r Cell<RendezvousAccessState>,
        actor: EndpointLeaseId,
    ) -> Option<Self> {
        let next = state.get().begin_endpoint_operation(actor)?;
        state.set(next);
        Some(Self::new(state, actor))
    }

    pub(crate) fn protects(
        &self,
        state: &Cell<RendezvousAccessState>,
        actor: EndpointLeaseId,
    ) -> bool {
        core::ptr::eq(self.state, state)
            && self.actor == actor
            && state.get().without_wake() == RendezvousAccessState::EndpointOperation(actor)
    }
}

impl Drop for EndpointOperationLease<'_> {
    #[inline]
    fn drop(&mut self) {
        let next = crate::invariant_some(self.state.get().finish_endpoint_operation(self.actor));
        self.state.set(next);
    }
}

pub(crate) struct ScratchLease<'r> {
    state: &'r Cell<RendezvousAccessState>,
    restore: RendezvousAccessState,
}

impl<'r> ScratchLease<'r> {
    pub(super) fn try_acquire(state: &'r Cell<RendezvousAccessState>) -> Option<Self> {
        let (leased, restore) = state.get().begin_scratch()?;
        state.set(leased);
        Some(Self { state, restore })
    }

    pub(super) fn authorizes(&self, state: &Cell<RendezvousAccessState>) -> bool {
        core::ptr::eq(self.state, state)
    }
}

impl Drop for ScratchLease<'_> {
    fn drop(&mut self) {
        let next = crate::invariant_some(self.state.get().finish_scratch());
        if next.without_wake() != self.restore.without_wake()
            || (self.restore.has_pending_wake() && !next.has_pending_wake())
        {
            crate::invariant();
        }
        self.state.set(next);
    }
}
