import Hibana.ImageGuardImageFacts
import Hibana.GuardResetCertificate

namespace Hibana.PositiveEntrySelector

/-- The conservative span used by a route reset includes both local arms and
holes between them. An empty slot has no span. The selected arm is irrelevant. -/
def guardRouteResetRange? (image : RustDescriptorImage) (slot : Nat) :
    Option (Option DecodedRollRow) := do
  let scope ← image.decodeRouteScope? slot
  let left ← image.decodeRouteArmEvents? slot 0
  let right ← image.decodeRouteArmEvents? slot 1
  match left ++ right with
  | [] => pure none
  | first :: rest =>
      let bounds := rest.foldl (fun (start, stop) event =>
        (min start event, max stop (event + 1))) (first, first + 1)
      pure (some {
        scope, eventStart := bounds.1, eventLength := bounds.2 - bounds.1 })

def guardRouteReentry? (image : RustDescriptorImage) (slot : Nat) :
    Option ReentryMode := do
  if slot < image.routeScopeCount then pure () else none
  let raw ← readU16LE? image.roleBytes
    (image.roleRouteScopeConflictOffset + slot * productionRoleConflictStride)
  decodeRouteConflictReentry? raw

/-- A route-only reset has no positive-entry-header premise. Every reentrant
slot must therefore be disjoint from every complete G receipt. -/
def guardRouteResetCertificate (image : RustDescriptorImage)
    (receipts : List Nat) : Bool :=
  (List.range image.routeScopeCount).all fun slot =>
    match guardRouteReentry? image slot with
    | some .singlePass => true
    | some .rolled =>
        match guardRouteResetRange? image slot with
        | some none => true
        | some (some range) => receipts.all fun event =>
            !(range.eventStart ≤ event && event < range.eventStart + range.eventLength)
        | none => false
    | none => false

/-- Only the one old linear roll may overlap a G receipt; it must require the
fixed local G view. The separate source witness excludes nested children and
alternative arms, hence the structured-entry header bypasses. This check
does not grant permission for general nested rolls. -/
def guardLinearRollResetCertificate (image : RustDescriptorImage)
    (receipts : List Nat) (oldScope role actor : Nat) : Bool :=
  match image.decodeRollRows?, image.decodeRollEntryResources? with
  | some rolls, some entries =>
      match resolveUnique? (rolls.filter fun roll => roll.scope == oldScope) with
      | none => false
      | some old =>
          (match resolveUnique? (entries.filter fun row => row.1.scope == oldScope) with
          | some (actual, required) => actual == old && required.contains (role, actor)
          | none => false) &&
          rolls.all fun roll =>
            if receipts.any (fun event =>
                roll.eventStart ≤ event && event < roll.eventStart + roll.eventLength) then
              roll == old
            else true
  | _, _ => false

theorem every_checked_reentrant_route_reset_avoids_every_catalog_receipt
    {image : RustDescriptorImage} {receipts : List Nat} {slot event : Nat}
    {range : DecodedRollRow}
    (checked : guardRouteResetCertificate image receipts = true)
    (slotBound : slot < image.routeScopeCount)
    (rolled : guardRouteReentry? image slot = some .rolled)
    (rangeAt : guardRouteResetRange? image slot = some (some range))
    (member : event ∈ receipts) :
    ¬(range.eventStart ≤ event ∧ event < range.eventStart + range.eventLength) := by
  have one := List.all_eq_true.mp checked slot (List.mem_range.mpr slotBound)
  simp only [rolled, rangeAt] at one
  have outside := List.all_eq_true.mp one event member
  intro inside
  simp only [inside.1, inside.2, decide_true, Bool.true_and, Bool.not_true,
    Bool.false_eq_true] at outside

theorem every_checked_roll_reset_that_meets_a_receipt_requires_the_guard
    {image : RustDescriptorImage} {receipts : List Nat} {oldScope role actor event : Nat}
    {rolls : List DecodedRollRow} {entries : OwnedEntryResources} {roll : DecodedRollRow}
    (checked : guardLinearRollResetCertificate image receipts oldScope role actor = true)
    (rollsAt : image.decodeRollRows? = some rolls)
    (entriesAt : image.decodeRollEntryResources? = some entries)
    (rollMember : roll ∈ rolls) (member : event ∈ receipts)
    (inside : roll.eventStart ≤ event ∧ event < roll.eventStart + roll.eventLength) :
    roll.scope = oldScope ∧ ∃ required,
      resolveUnique? (entries.filter fun row => row.1.scope == roll.scope) =
        some (roll, required) ∧ (role, actor) ∈ required := by
  simp only [guardLinearRollResetCertificate, rollsAt, entriesAt] at checked
  cases oldAt : resolveUnique? (rolls.filter fun row => row.scope == oldScope) with
  | none => simp [oldAt] at checked
  | some old =>
    have fields := Bool.and_eq_true_iff.mp (by simpa only [oldAt] using checked)
    have one := List.all_eq_true.mp fields.2 roll rollMember
    have overlaps : receipts.any (fun row =>
        roll.eventStart ≤ row && row < roll.eventStart + roll.eventLength) = true :=
      List.any_eq_true.mpr ⟨event, member, by simpa using inside⟩
    have same : roll = old := by simpa only [overlaps, if_true, beq_iff_eq] using one
    subst old
    have oldMember : roll ∈ rolls.filter fun row => row.scope == oldScope := by
      rw [resolveUnique?_eq_some_iff.mp oldAt]
      simp
    have sameScope : roll.scope = oldScope := beq_iff_eq.mp (List.mem_filter.mp oldMember).2
    refine ⟨sameScope, ?_⟩
    cases entryAt : resolveUnique? (entries.filter fun row => row.1.scope == oldScope) with
    | none => simp [entryAt] at fields
    | some entry =>
      rcases entry with ⟨actual, required⟩
      have exactEntry : actual = roll ∧ (role, actor) ∈ required := by
        simpa only [entryAt, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] using fields.1
      rcases exactEntry with ⟨rfl, requiredMember⟩
      exact ⟨required, by simpa only [sameScope] using entryAt, requiredMember⟩

/-- Complete raw receipt coverage supplies the source population used by the
actual body-reentry preservation theorem; no assumed NoGuardAcquisition or
reduced execution history occurs here. -/
theorem complete_catalog_and_linear_image_checks_supply_the_body_reset_certificate
    {image : RustDescriptorImage} {choreo : Choreo} {receipts : List Nat}
    {oldScope role actor : Nat}
    (checked : guardLinearRollResetCertificate image receipts oldScope role actor = true)
    (complete : ∀ event ∈ allGuardReceiveRows image choreo role, event ∈ receipts) :
    guardResetCertificate image choreo role actor = true := by
  cases rollsAt : image.decodeRollRows? with
  | none => simp [guardLinearRollResetCertificate, rollsAt] at checked
  | some rolls =>
    cases entriesAt : image.decodeRollEntryResources? with
    | none => simp [guardLinearRollResetCertificate, rollsAt, entriesAt] at checked
    | some entries =>
      simp only [guardResetCertificate, rollsAt, entriesAt]
      apply List.all_eq_true.mpr
      intro roll rollMember
      by_cases overlaps : (allGuardReceiveRows image choreo role).any (fun event =>
          roll.eventStart ≤ event && event < roll.eventStart + roll.eventLength) = true
      · obtain ⟨event, member, inside⟩ := List.any_eq_true.mp overlaps
        obtain ⟨_, required, entryAt, requiredMember⟩ :=
          every_checked_roll_reset_that_meets_a_receipt_requires_the_guard checked
            rollsAt entriesAt rollMember (complete event member) (by simpa using inside)
        simp only [overlaps, if_true, entryAt, beq_self_eq_true, Bool.true_and]
        exact List.contains_iff_mem.mpr requiredMember
      · simp only [overlaps, Bool.false_eq_true, if_false]

theorem every_checked_route_reset_preserves_the_complete_source_barrier
    {image : RustDescriptorImage} {choreo : Choreo} {receipts : List Nat}
    {snapshot : ActorProgressObservation} {role slot : Nat} {range : DecodedRollRow}
    (choices : List (Nat × Option RouteArm))
    (checked : guardRouteResetCertificate image receipts = true)
    (complete : ∀ event ∈ allGuardReceiveRows image choreo role, event ∈ receipts)
    (slotBound : slot < image.routeScopeCount)
    (rolled : guardRouteReentry? image slot = some .rolled)
    (rangeAt : guardRouteResetRange? image slot = some (some range))
    (barrier : receiptBarrier role (allGuardReceiveRows image choreo role) snapshot) :
    receiptBarrier role (allGuardReceiveRows image choreo role)
      (resetObservedActor snapshot range choices) := by
  refine ⟨barrier.1, ?_⟩
  intro event member
  rw [resetting_outside_a_receipt_preserves_its_actual_done_bit]
  · exact barrier.2 event member
  · exact every_checked_reentrant_route_reset_avoids_every_catalog_receipt
      checked slotBound rolled rangeAt (complete event member)

/-- The actual existing catalog validates the source population once. Both
reset checks use that same complete slice, including unobserved receipts. -/
theorem existing_catalog_and_image_check_supply_the_body_reset_certificate
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role actor oldScope first length : Nat}
    {expected : List (Nat × Nat)} {actual : List Nat}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount)
    (checked : guardLinearRollResetCertificate image ((actual.drop first).take length)
      oldScope role actor = true) :
    guardResetCertificate image choreo role actor = true := by
  apply complete_catalog_and_linear_image_checks_supply_the_body_reset_certificate checked
  intro event member
  exact the_existing_guard_slice_covers_all_normalized_source_receipts sourceChecked
    catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound member

end Hibana.PositiveEntrySelector
