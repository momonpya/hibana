import Hibana.PublicOperationCut

namespace Hibana.SparseOperationWake

-- Runtime descriptor and resident-operation records inhabit this data universe.
variable {α : Type}

/- This is an enumeration/notification-ownership proof. It uses the existing
   descriptor-derived slot inventory without changing source semantics. It is
   not a producer/consumer conformance proof or a distributed liveness theorem.

   Production correspondence:
   * ResidentView.operations is a dense, immutable allocation in lane order.
   * operation(lane) uses ViewLanes.slot(lane), so an absent wire lane is None.
   * operationAtSlot(index), proposed here, uses the dense allocation directly.
   * The wake loop increments index, reloads/validates the actor generation
     after every callback, and leaves the view only when dense lookup is None.
   * Live/excluded status and waiter ownership are sampled when a slot is
     visited. Arbitrary wake callbacks may retire/re-register other slots.
     Coverage below does not claim to wake a waiter retired before its visit.
-/

def denseIndices (slots : List α) : List Nat := List.range slots.length

def operationAtSlot (slots : List α) (index : Nat) : Option α := slots[index]?

theorem dense_lookup_stops_exactly_at_the_allocation_end
    (slots : List α) (index : Nat) :
    operationAtSlot slots index = none ↔ slots.length ≤ index := by
  exact List.getElem?_eq_none_iff

theorem no_earlier_dense_slot_can_be_a_hole
    {slots : List α} {index : Nat} (within : index < slots.length) :
    ∃ slot, operationAtSlot slots index = some slot := by
  exact ⟨slots[index], List.getElem?_eq_getElem within⟩

theorem every_resident_slot_has_a_scheduled_lookup
    {slots : List α} {slot : α} (resident : slot ∈ slots) :
    ∃ index, index ∈ denseIndices slots ∧ operationAtSlot slots index = some slot := by
  obtain ⟨index, found⟩ := List.getElem?_of_mem resident
  have within := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨index, List.mem_range.mpr within, found⟩

theorem no_dense_slot_index_is_scheduled_twice (slots : List α) :
    (denseIndices slots).Nodup := by
  -- Use the constructive range argument already used by
  -- DistributedRollRefinement; List.nodup_range imports Classical.choice.
  have range_nodup (count : Nat) : (List.range count).Nodup := by
    induction count with
    | zero => exact .nil
    | succ count induction =>
        rw [List.range_succ, List.nodup_append]
        refine ⟨induction, by simp, ?_⟩
        intro left leftMember right rightMember
        simp only [List.mem_singleton] at rightMember
        subst right
        exact Nat.ne_of_lt (List.mem_range.mp leftMember)
  exact range_nodup slots.length

theorem every_present_dense_slot_is_scheduled_once
    {slots : List α} {index : Nat} (within : index < slots.length) :
    (denseIndices slots).count index = 1 := by
  rw [(no_dense_slot_index_is_scheduled_twice slots).count]
  simp [denseIndices, within]

/-- Bind the dense argument to the pre-existing descriptor-derived lane list,
    including the session lane and any gaps between actual logical lanes. -/
theorem every_descriptor_lane_has_one_dense_slot_visit
    {image : RustDescriptorImage} {view lane : Nat}
    (resident : lane ∈ image.operationSlotLanes view) :
    ∃ index,
      operationAtSlot (image.operationSlotLanes view) index = some lane ∧
      (denseIndices (image.operationSlotLanes view)).count index = 1 := by
  obtain ⟨index, scheduled, found⟩ := every_resident_slot_has_a_scheduled_lookup resident
  exact ⟨index, found,
    every_present_dense_slot_is_scheduled_once (List.mem_range.mp scheduled)⟩

/-- A checked cut cannot hide resident slots. This explicitly connects the
    coverage claim to PublicOperationCut.matches, rather than a chosen subset. -/
theorem every_checked_actual_slot_is_reached
    {cut : PublicOperationCut} {image : RustDescriptorImage} {key : Nat × Nat}
    (checked : cut.matches image = true)
    (resident : key ∈ image.operationSlotKeys cut.views) :
    ∃ index slot,
      index ∈ denseIndices cut.slots ∧
      operationAtSlot cut.slots index = some slot ∧ slot.key = key := by
  have inventory := a_checked_operation_cut_covers_every_resident_slot checked
  rw [← inventory] at resident
  obtain ⟨slot, member, keyEq⟩ := List.mem_map.mp resident
  obtain ⟨index, scheduled, found⟩ := every_resident_slot_has_a_scheduled_lookup member
  exact ⟨index, slot, scheduled, found, keyEq⟩

/-- Read-only facts at the actual slot visit. `live` reflects the header's
    nonzero generation; `excluded` reflects the existing excluded-role guard.
    Waiter tokens denote owned wake handles, not application permissions. -/
structure VisitSample where
  key : Nat × Nat
  live : Bool
  excluded : Bool
  waiter : Option Nat
  deriving Repr, DecidableEq

def notification (sample : VisitSample) : Option Nat :=
  if sample.live && !sample.excluded then sample.waiter else none

def notifications (samples : List VisitSample) : List Nat :=
  (denseIndices samples).filterMap fun index => do
    let sample ← operationAtSlot samples index
    notification sample

theorem every_waiter_live_at_its_visit_is_notified
    {samples : List VisitSample} {sample : VisitSample} {waiter : Nat}
    (visited : sample ∈ samples) (live : sample.live = true)
    (included : sample.excluded = false) (owned : sample.waiter = some waiter) :
    waiter ∈ notifications samples := by
  obtain ⟨index, scheduled, found⟩ := every_resident_slot_has_a_scheduled_lookup visited
  apply List.mem_filterMap.mpr
  refine ⟨index, scheduled, ?_⟩
  simp [found, notification, live, included, owned]

theorem retired_or_excluded_samples_cannot_supply_a_notification
    (sample : VisitSample) (inactive : sample.live = false ∨ sample.excluded = true) :
    notification sample = none := by
  rcases inactive with retired | excluded
  · simp [notification, retired]
  · simp [notification, excluded]

/-- The existing EndpointWaiter.take transfers the retained handle and clears
    that slot before the arbitrary callback. A later registration is new
    ownership and is not prohibited by this one-shot fact. -/
def takeWaiter (retained : Option Nat) : Option Nat × Option Nat := (retained, none)

theorem taking_a_waiter_preserves_exactly_its_owned_handle (retained : Option Nat) :
    (takeWaiter retained).1 = retained := rfl

theorem a_consumed_waiter_cannot_be_notified_again_without_registration
    (retained : Option Nat) : (takeWaiter (takeWaiter retained).2).1 = none := rfl

/-- The old loop passes wire lane numbers and stops at the first absent one.
    The concrete public reproduction has resident lanes0 and2, with a gap1. -/
def oldVisitedLanes (lanes : List Nat) : List Nat :=
  (List.range 256).takeWhile (fun lane => lanes.contains lane)

theorem actual_sparse_lane_example_exposes_the_old_omission :
    oldVisitedLanes [0, 2] = [0] ∧
    (denseIndices [0, 2]).map (operationAtSlot [0, 2]) = [some 0, some 2] := by
  decide

#print axioms dense_lookup_stops_exactly_at_the_allocation_end
#print axioms no_earlier_dense_slot_can_be_a_hole
#print axioms every_resident_slot_has_a_scheduled_lookup
#print axioms no_dense_slot_index_is_scheduled_twice
#print axioms every_present_dense_slot_is_scheduled_once
#print axioms every_descriptor_lane_has_one_dense_slot_visit
#print axioms every_checked_actual_slot_is_reached
#print axioms every_waiter_live_at_its_visit_is_notified
#print axioms retired_or_excluded_samples_cannot_supply_a_notification
#print axioms taking_a_waiter_preserves_exactly_its_owned_handle
#print axioms a_consumed_waiter_cannot_be_notified_again_without_registration
#print axioms actual_sparse_lane_example_exposes_the_old_omission

end Hibana.SparseOperationWake
