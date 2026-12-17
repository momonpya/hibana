use super::super::{Rendezvous, Sidecar, Transport};
use super::{PersistentSidecarLease, ResidentSidecarKind};
use crate::{
    rendezvous::core::{
        EndpointLeaseId, EndpointLeaseRecord, EndpointLeaseSlot, RendezvousAccessState,
    },
    session::cluster::error::ResourceScope,
};

/// Keep the current actor's notification if a Waker unwinds. The slot and its
/// generation are revalidated rather than retaining a relocatable record.
struct PendingEndpointWake<'a, 'rv, 'cfg, T: Transport> {
    rendezvous: &'a Rendezvous<'rv, 'cfg, T>,
    actor: EndpointLeaseId,
    generation: u32,
    finished: bool,
}

impl<T: Transport> Drop for PendingEndpointWake<'_, '_, '_, T> {
    fn drop(&mut self) {
        if !self.finished {
            self.rendezvous
                .request_endpoint_wake(self.actor, self.generation);
            // The callback may destroy this actor before the sweep reaches
            // another dirty actor. Preserve that remaining notification too.
            let state = &self.rendezvous.access_state;
            state.set(state.get().request_wake());
        }
    }
}

pub(in crate::rendezvous::core) enum EndpointLeaseCapacityPlan {
    Retained,
    Replace {
        required_slots: usize,
        lease: PersistentSidecarLease,
    },
}

pub(in crate::rendezvous::core) const fn next_endpoint_lease_generation(
    current: u32,
) -> Option<u32> {
    current.checked_add(1)
}

#[inline]
pub(super) fn endpoint_lease_storage_bytes(capacity: usize) -> Option<usize> {
    capacity.checked_mul(core::mem::size_of::<EndpointLeaseRecord>())
}

impl EndpointLeaseRecord {
    pub(crate) fn seal_session_membership(
        storage: &core::cell::Cell<Sidecar<Self>>,
        sid: crate::session::types::SessionId,
    ) {
        let storage = storage.get();
        let slot_count = Self::storage_slot_count(storage);
        let records = storage.ptr();
        let mut found = false;
        let mut idx = 0usize;
        while idx < slot_count {
            /* SAFETY: the barrier bounds one initialized owner record without a mutable alias. */
            let record = unsafe { &*records.add(idx) };
            let slot = record.slot();
            if slot.sid == sid && slot.is_published() {
                record.set_slot(EndpointLeaseSlot {
                    state: crate::invariant_some(slot.state.seal_membership()),
                    ..slot
                });
                found = true;
            }
            idx += 1;
        }
        if !found {
            crate::invariant();
        }
    }
}

impl<'rv, 'cfg, T: Transport> Rendezvous<'rv, 'cfg, T>
where
    'cfg: 'rv,
{
    #[inline]
    pub(crate) fn endpoint_lease_slot_count(&self) -> usize {
        EndpointLeaseRecord::storage_slot_count(self.endpoint_lease_storage.get())
    }

    #[inline]
    fn with_endpoint_lease_record_at<R>(
        &self,
        idx: usize,
        f: impl FnOnce(&EndpointLeaseRecord) -> R,
    ) -> Option<R> {
        if idx >= self.endpoint_lease_slot_count() {
            return None;
        }
        let records = self.endpoint_lease_records_ptr();
        Some(unsafe {
            /* SAFETY: `idx` is within the initialized record table. The scoped
            callback result cannot borrow this relocatable record, and callers
            invoke no Waker callback while it runs. */
            f(&*records.add(idx))
        })
    }

    #[inline]
    pub(crate) fn endpoint_lease_slot_by_index(&self, idx: usize) -> Option<EndpointLeaseSlot> {
        self.with_endpoint_lease_record_at(idx, EndpointLeaseRecord::slot)
    }

    #[inline]
    pub(crate) fn write_endpoint_lease_slot(&self, idx: usize, slot: EndpointLeaseSlot) {
        if idx >= self.endpoint_lease_slot_count() {
            crate::invariant();
        }
        crate::invariant_some(
            self.with_endpoint_lease_record_at(idx, |record| record.set_slot(slot)),
        );
    }

    #[inline]
    fn with_endpoint_lease_record<R>(
        &self,
        lease_slot: EndpointLeaseId,
        generation: u32,
        f: impl FnOnce(&EndpointLeaseRecord) -> R,
    ) -> Option<R> {
        let idx = usize::from(lease_slot);
        self.with_endpoint_lease_record_at(idx, |record| {
            let slot = record.slot();
            (slot.is_published() && slot.generation == generation).then(|| f(record))
        })?
    }

    #[inline]
    fn endpoint_lease(
        &self,
        lease_slot: EndpointLeaseId,
        generation: u32,
    ) -> Option<EndpointLeaseSlot> {
        self.with_endpoint_lease_record(lease_slot, generation, EndpointLeaseRecord::slot)
    }

    /// A released view can enable other views only in its own actor. Keep the
    /// actor identity in the existing slot state, plus a rendezvous summary for
    /// an O(1) fast path. No mutable record or callback spans this update.
    pub(crate) fn request_endpoint_wake(&self, actor: EndpointLeaseId, generation: u32) {
        let marked = self
            .with_endpoint_lease_record(actor, generation, |record| {
                let slot = record.slot();
                record.set_slot(EndpointLeaseSlot {
                    state: slot.state.request_wake(),
                    ..slot
                });
            })
            .is_some();
        if marked {
            self.access_state
                .set(self.access_state.get().request_wake());
        }
    }

    /// Call only at an outer boundary. Busy access preserves all notifications.
    /// A Pending poll without disposal does not scan or wake. Return whether
    /// `observed` was notified, so a normal Ready actor wake can be coalesced.
    pub(crate) fn flush_pending_endpoint_wakes(
        &self,
        observed: Option<(EndpointLeaseId, u32)>,
    ) -> bool {
        if self.access_state.get() != RendezvousAccessState::AvailableWake {
            return false;
        }
        self.access_state.set(RendezvousAccessState::Available);
        let mut observed_woken = false;
        let limit = self.endpoint_lease_slot_count();
        for actor_index in 0..limit {
            let Some(slot) = self.endpoint_lease_slot_by_index(actor_index) else {
                break;
            };
            if !slot.state.has_pending_wake() {
                continue;
            }
            let actor = crate::invariant_some(EndpointLeaseId::try_from(actor_index).ok());
            self.write_endpoint_lease_slot(
                actor_index,
                EndpointLeaseSlot {
                    state: slot.state.without_wake(),
                    ..slot
                },
            );
            let mut pending = PendingEndpointWake {
                rendezvous: self,
                actor,
                generation: slot.generation,
                finished: false,
            };
            self.wake_actor_endpoint_waiters(actor, slot.generation, None);
            pending.finished = true;
            observed_woken |= observed == Some((actor, slot.generation));
        }
        observed_woken
    }

    pub(crate) fn wake_session_endpoint_waiters(
        &self,
        sid: crate::session::types::SessionId,
        excluded_role: u8,
    ) {
        let mut actor_index = 0;
        while actor_index < self.endpoint_lease_slot_count() {
            let slot = crate::invariant_some(self.endpoint_lease_slot_by_index(actor_index));
            if !slot.is_published() || slot.sid != sid {
                actor_index += 1;
                continue;
            }
            self.wake_actor_endpoint_waiters(
                crate::invariant_some(EndpointLeaseId::try_from(actor_index).ok()),
                slot.generation,
                Some(excluded_role),
            );
            actor_index += 1;
        }
    }

    /// Consume wake owners only after the actor's operation lease is released.
    /// Reload the published allocation after every arbitrary Waker callback.
    pub(crate) fn wake_actor_endpoint_waiters(
        &self,
        lease_slot: EndpointLeaseId,
        generation: u32,
        excluded_role: Option<u8>,
    ) {
        let mut view_index = 0;
        let mut operation_index = 0;
        while let Some(current) = self.endpoint_lease_slot_by_index(usize::from(lease_slot)) {
            // A wake can destroy another view or actor and relocate the
            // record table. Reload and validate before every view access.
            if !current.is_published() || current.generation != generation {
                break;
            }
            let (slab, slab_len) = self.slab_ptr_and_len();
            let offset = current.offset as usize;
            let len = current.len as usize;
            if offset.checked_add(len).is_none_or(|end| end > slab_len)
                || len < core::mem::size_of::<crate::endpoint::kernel::ResidentActor<'_, T>>()
            {
                crate::invariant();
            }
            let waiter = {
                // SAFETY: only a published slot addresses an initialized
                // pinned actor. No actor/view reference spans wake().
                let actor = unsafe {
                    &*slab
                        .add(offset)
                        .cast::<crate::endpoint::kernel::ResidentActor<'_, T>>()
                };
                let Some(view) = actor.views.as_slice().get(view_index) else {
                    break;
                };
                let Some(operation) = view.operation_at_slot(operation_index) else {
                    view_index += 1;
                    operation_index = 0;
                    continue;
                };
                operation_index += 1;
                if view.public_header.generation() != 0
                    && Some(view.public_header.role()) != excluded_role
                {
                    operation.waiter.take()
                } else {
                    None
                }
            };
            if let Some(waiter) = waiter {
                waiter.wake();
            }
        }
    }

    #[inline]
    pub(crate) fn next_endpoint_lease_generation(&self) -> Option<u32> {
        let next = next_endpoint_lease_generation(self.endpoint_lease_generation.get())?;
        self.endpoint_lease_generation.set(next);
        Some(next)
    }

    pub(in crate::rendezvous::core) fn plan_endpoint_lease_capacity(
        &self,
        required_slots: usize,
    ) -> Result<EndpointLeaseCapacityPlan, ResourceScope> {
        let current = self.endpoint_lease_slot_count();
        if required_slots <= current {
            return Ok(EndpointLeaseCapacityPlan::Retained);
        }
        if !EndpointLeaseId::slot_count_is_representable(required_slots) {
            return Err(ResourceScope::EndpointLease);
        }
        let bytes =
            endpoint_lease_storage_bytes(required_slots).ok_or(ResourceScope::EndpointLease)?;
        let lease = self
            .plan_persistent_sidecar_bytes(bytes, core::mem::align_of::<EndpointLeaseRecord>())
            .ok_or(ResourceScope::EndpointLease)?;
        Ok(EndpointLeaseCapacityPlan::Replace {
            required_slots,
            lease,
        })
    }

    pub(in crate::rendezvous::core) fn endpoint_lease_floor_after_capacity_plan(
        &self,
        plan: &EndpointLeaseCapacityPlan,
    ) -> Result<usize, ResourceScope> {
        let EndpointLeaseCapacityPlan::Replace { lease, .. } = plan else {
            return Ok(self.endpoint_lease_floor());
        };
        let mut sidecars = self.live_sidecars();
        if !matches!(sidecars[0].kind, ResidentSidecarKind::EndpointLeases) {
            crate::invariant();
        }
        sidecars[0].storage = lease.storage();
        self.packed_sidecar_frontier(sidecars)
            .ok_or(ResourceScope::EndpointLease)
    }

    pub(in crate::rendezvous::core) fn commit_endpoint_lease_capacity(
        &self,
        plan: EndpointLeaseCapacityPlan,
    ) {
        let EndpointLeaseCapacityPlan::Replace {
            required_slots,
            lease,
        } = plan
        else {
            return;
        };
        let current = self.endpoint_lease_slot_count();
        if required_slots <= current {
            crate::invariant();
        }
        let source_sidecar = self.endpoint_lease_storage.get();
        let lease = self.commit_persistent_sidecar_lease(lease);
        let new_ptr = lease.ptr().cast::<EndpointLeaseRecord>();
        unsafe {
            /* SAFETY: the replacement is disjoint and unpublished. The loop
            initializes its tail, then relocates allocation records. Wakers
            remain in their pinned logical-view records. */
            let mut idx = current;
            while idx < required_slots {
                new_ptr.add(idx).write(EndpointLeaseRecord::empty());
                idx += 1;
            }
            if current != 0 {
                core::ptr::copy_nonoverlapping(source_sidecar.ptr(), new_ptr, current);
            }
        }
        self.endpoint_lease_storage.set(lease.cast());
        if source_sidecar.is_empty() {
            self.compact_live_sidecars();
        } else {
            self.retire_persistent_sidecar(source_sidecar.cast());
        }
    }

    pub(crate) fn shrink_endpoint_lease_capacity(&self) {
        let current_slots = self.endpoint_lease_slot_count();
        let mut required_slots = current_slots;
        while required_slots != 0 {
            let idx = required_slots - 1;
            let slot = crate::invariant_some(self.endpoint_lease_slot_by_index(idx));
            if slot.is_occupied() {
                break;
            }
            required_slots -= 1;
        }
        if required_slots == current_slots {
            return;
        }
        let source = self.endpoint_lease_storage.get();
        if required_slots == 0 {
            self.endpoint_lease_storage.set(Sidecar::EMPTY);
            self.retire_persistent_sidecar(source.cast());
            return;
        }
        let bytes = crate::invariant_some(endpoint_lease_storage_bytes(required_slots));
        self.endpoint_lease_storage
            .set(Sidecar::from_raw_parts(source.ptr(), bytes));
        self.compact_live_sidecars();
    }

    #[inline]
    pub(crate) fn endpoint_lease_storage(
        &self,
        lease_slot: EndpointLeaseId,
        generation: u32,
    ) -> Option<(usize, usize)> {
        let slot = self.endpoint_lease(lease_slot, generation)?;
        Some((slot.offset as usize, slot.len as usize))
    }
}
