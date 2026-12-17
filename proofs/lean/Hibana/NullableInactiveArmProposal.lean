import Hibana.NullableExpansionWeave

set_option autoImplicit false

/-!
Stable relocation of original, wholly unselected route-arm slots in an
observed seq/par proposal. The original Padded source, selected rows, full
occurrences, normalized Binding table and initial issuance stay fixed.

The native saved proposal consists of indivisible Original/Parallel blocks
along a top-level Sequence spine. This module models those literal blocks,
not an invented selected operation for an inactive leaf. Selection erasure
reads the original checked selectedRows table; all-slot preservation reads
the separate complete layoutRows table, including Dormant metadata.

This is a proposal theorem, not callback admission. No positive resolver
record implies operation readiness, acceptance, a visit or completion. Every
candidate must still pass the unchanged source/ownership/cut/capture checker.
The native checked-array decoding and postorder copy correspondence remain
explicit boundaries; no arbitrary Rust extraction is claimed.
-/
namespace Hibana.NullableInactiveArmProposal
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave

inductive Schedule (α : Type) where
  | original (value : α)
  | seq (left right : Schedule α)
  | par (left right : Schedule α)
  deriving Repr, DecidableEq

def Schedule.leaves {α : Type} : Schedule α → List α
  | .original value => [value]
  | .seq left right | .par left right => left.leaves ++ right.leaves

def Schedule.Before {α : Type} : Schedule α → α → α → Prop
  | .original _, _, _ => False
  | .seq left right, first, second =>
      left.Before first second ∨ right.Before first second ∨
        (first ∈ left.leaves ∧ second ∈ right.leaves)
  | .par left right, first, second =>
      left.Before first second ∨ right.Before first second

def Schedule.source : Schedule Occurrence → Source
  | .original occurrence => .send occurrence.message
  | .seq left right => .seq left.source right.source
  | .par left right => .par left.source right.source

def join {α : Type} (parallel : Bool) :
    Option (Schedule α) → Option (Schedule α) → Option (Schedule α)
  | none, right => right
  | left, none => left
  | some left, some right => some (if parallel then .par left right else .seq left right)

def render {α : Type} (blocks : List (Schedule α)) : Option (Schedule α) :=
  blocks.foldl (fun prior block => join false prior (some block)) none

def Schedule.erase {α : Type} (read : Nat → Option α) :
    Schedule Nat → Option (Schedule α)
  | .original slot => (read slot).map Schedule.original
  | .seq left right => join false (left.erase read) (right.erase read)
  | .par left right => join true (left.erase read) (right.erase read)

private theorem join_none_right {α : Type} (parallel : Bool)
    (left : Option (Schedule α)) : join parallel left none = left := by
  cases left <;> rfl

private theorem erase_append {α : Type} (read : Nat → Option α)
    (prior : Option (Schedule Nat)) (block : Schedule Nat) :
    (join false prior (some block)).bind (Schedule.erase read) =
      join false (prior.bind (Schedule.erase read)) (block.erase read) := by
  cases prior <;> rfl

private theorem erase_fold {α : Type} (read : Nat → Option α)
    (blocks : List (Schedule Nat)) (prior : Option (Schedule Nat)) :
    (blocks.foldl (fun before block => join false before (some block)) prior).bind
        (Schedule.erase read) =
      (blocks.filterMap (Schedule.erase read)).foldl
        (fun before block => join false before (some block)) (prior.bind (Schedule.erase read)) := by
  induction blocks generalizing prior with
  | nil => rfl
  | cons block rest ih =>
      rw [List.foldl_cons, ih, erase_append]
      cases erasedAt : block.erase read <;>
        simp only [List.filterMap_cons, erasedAt, List.foldl_cons, join_none_right]

theorem the_actual_sequence_fold_erases_by_the_original_selected_blocks
    {α : Type} (read : Nat → Option α) (blocks : List (Schedule Nat)) :
    (render blocks).bind (Schedule.erase read) =
      render (blocks.filterMap (Schedule.erase read)) :=
  erase_fold read blocks none

def lookup {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (slot, value) :: rest, wanted =>
      if slot = wanted then some value else lookup rest wanted

private theorem lookup_member {α : Type} (rows : List (Nat × α))
    (slot : Nat) (value : α) (found : lookup rows slot = some value) :
    (slot, value) ∈ rows := by
  induction rows with
  | nil => simp [lookup] at found
  | cons head rest ih =>
      obtain ⟨position, actual⟩ := head
      by_cases same : position = slot
      · have values : actual = value := by simpa [lookup, same] using found
        simp [same, values]
      · exact List.mem_cons_of_mem _ (ih (by simpa [lookup, same] using found))

private theorem lookup_none_excludes {α : Type} (rows : List (Nat × α))
    (slot : Nat) (missing : lookup rows slot = none) :
    ∀ value, (slot, value) ∉ rows := by
  induction rows with
  | nil => simp
  | cons head rest ih =>
      obtain ⟨position, actual⟩ := head
      by_cases same : position = slot
      · simp [lookup, same] at missing
      · have tail : lookup rest slot = none := by simpa [lookup, same] using missing
        intro value present
        rcases List.mem_cons.mp present with equal | after
        · exact same (congrArg Prod.fst equal).symm
        · exact ih tail value after

theorem an_absent_actual_binding_has_no_selected_occurrence
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (slot : Nat)
    (missing : lookup indexed.bindings slot = none) :
    lookup (selectedRows choices tree 0) slot = none := by
  cases found : lookup (selectedRows choices tree 0) slot with
  | none => rfl
  | some occurrence =>
      have present := lookup_member _ slot occurrence found
      obtain ⟨binding, bound, _⟩ := every_selected_row_has_its_exact_normalized_binding
        (checked_reindex_is_exact_alignment _ _ _ _ indexed.checked) slot occurrence present
      exact False.elim (lookup_none_excludes _ slot missing binding bound)

def inArm (first stop slot : Nat) : Bool := decide (first ≤ slot ∧ slot < stop)

def realCell : Option LayoutToken → Bool
  | some (.operation _) => true
  | _ => false

def armChecked {nullable : Address → Bool} {original : Source}
    {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop : Nat) : Bool :=
  decide (first < stop ∧ stop ≤ tree.layout.eventCount) &&
    (((List.range tree.layout.eventCount).filter (inArm first stop)).all fun slot =>
      (lookup indexed.bindings slot).isNone) &&
    ((List.range tree.layout.eventCount).filter (inArm first stop)).any fun slot =>
      realCell (lookup (layoutRows tree 0) slot)

private theorem arm_fields
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop slot : Nat)
    (checked : armChecked indexed first stop = true) (inside : inArm first stop slot = true) :
    lookup indexed.bindings slot = none := by
  have fields := (Bool.and_eq_true_iff.mp checked).1
  have initial := Bool.and_eq_true_iff.mp fields
  have bounds : first < stop ∧ stop ≤ tree.layout.eventCount := of_decide_eq_true initial.1
  have member : first ≤ slot ∧ slot < stop := of_decide_eq_true inside
  have missing := List.all_eq_true.mp initial.2 slot
    (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le member.2 bounds.2), inside⟩)
  cases found : lookup indexed.bindings slot with
  | none => rfl
  | some value => simp [found] at missing

theorem a_checked_arm_erases_through_the_original_selected_rows
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop slot : Nat)
    (checked : armChecked indexed first stop = true) (inside : inArm first stop slot = true) :
    lookup (selectedRows choices tree 0) slot = none :=
  an_absent_actual_binding_has_no_selected_occurrence indexed slot
    (arm_fields indexed first stop slot checked inside)

theorem a_checked_arm_contains_at_least_one_real_original_occurrence
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop : Nat)
    (checked : armChecked indexed first stop = true) :
    ∃ slot occurrence, inArm first stop slot = true ∧
      lookup (layoutRows tree 0) slot = some (.operation occurrence) := by
  obtain ⟨slot, member, real⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp checked).2
  have inside := (List.mem_filter.mp member).2
  cases found : lookup (layoutRows tree 0) slot with
  | none => simp [found, realCell] at real
  | some token =>
      cases token with
      | operation occurrence => exact ⟨slot, occurrence, inside, found⟩
      | dormant => simp [found, realCell] at real

theorem a_wholly_dormant_arm_refuses_the_candidate
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop : Nat)
    (dormant : ∀ slot, inArm first stop slot = true →
      ∃ scope origin body offset,
        lookup (layoutRows tree 0) slot = some (.dormant scope origin body offset)) :
    armChecked indexed first stop = false := by
  cases checked : armChecked indexed first stop with
  | false => rfl
  | true =>
      obtain ⟨slot, occurrence, inside, real⟩ :=
        a_checked_arm_contains_at_least_one_real_original_occurrence indexed first stop checked
      obtain ⟨scope, origin, body, offset, padding⟩ := dormant slot inside
      rw [real] at padding
      cases (Option.some.inj padding)

theorem a_selected_binding_refuses_the_arm_candidate
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop slot : Nat)
    (binding : Binding) (inside : inArm first stop slot = true)
    (selected : lookup indexed.bindings slot = some binding) :
    armChecked indexed first stop = false := by
  cases checked : armChecked indexed first stop with
  | false => rfl
  | true =>
      have missing := arm_fields indexed first stop slot checked inside
      rw [selected] at missing
      contradiction

def moved (first stop : Nat) : Schedule Nat → Bool
  | .original slot => inArm first stop slot
  | _ => false

/-- Only the suffix after the chosen whole-block boundary is partitioned.
The callback timestamp used to choose that boundary is a preference, not a
premise about source execution or readiness. -/
def relocate (first stop anchor : Nat) (blocks : List (Schedule Nat)) : List (Schedule Nat) :=
  blocks.take anchor ++
    ((blocks.drop anchor).filter (moved first stop) ++
      (blocks.drop anchor).filter (fun block => !moved first stop block))

def allSlots (blocks : List (Schedule Nat)) : List Nat := blocks.flatMap Schedule.leaves

def selectedBlocks (choices : Choices) (tree : Padded)
    (blocks : List (Schedule Nat)) : List (Schedule Occurrence) :=
  blocks.filterMap (Schedule.erase (lookup (selectedRows choices tree 0)))

def selectedSchedule (choices : Choices) (tree : Padded)
    (blocks : List (Schedule Nat)) : Option (Schedule Occurrence) :=
  render (selectedBlocks choices tree blocks)

def selectedSource (choices : Choices) (tree : Padded)
    (blocks : List (Schedule Nat)) : Option Source :=
  (selectedSchedule choices tree blocks).map Schedule.source

def selectedBefore (choices : Choices) (tree : Padded)
    (blocks : List (Schedule Nat)) (first second : Occurrence) : Prop :=
  match selectedSchedule choices tree blocks with
  | none => False
  | some schedule => schedule.Before first second

theorem relocation_is_a_permutation_of_the_exact_old_blocks
    (first stop anchor : Nat) (blocks : List (Schedule Nat)) :
    (relocate first stop anchor blocks).Perm blocks := by
  have partition := List.filter_append_perm (moved first stop) (blocks.drop anchor)
  simpa only [relocate, List.take_append_drop] using
    List.Perm.append_left (blocks.take anchor) partition

theorem relocation_keeps_every_original_slot
    (first stop anchor : Nat) (blocks : List (Schedule Nat)) :
    (allSlots (relocate first stop anchor blocks)).Perm (allSlots blocks) :=
  List.Perm.flatMap_right Schedule.leaves
    (relocation_is_a_permutation_of_the_exact_old_blocks first stop anchor blocks)

private theorem nodup_swapped {α : Type} (first second : α) (rest : List α)
    (distinct : (first :: second :: rest).Nodup) : (second :: first :: rest).Nodup := by
  have one := List.nodup_cons.mp distinct
  have two := List.nodup_cons.mp one.2
  apply List.nodup_cons.mpr
  constructor
  · intro present
    rcases List.mem_cons.mp present with same | tail
    · exact one.1 (List.mem_cons.mpr (Or.inl same.symm))
    · exact two.1 tail
  · exact List.nodup_cons.mpr
      ⟨fun present => one.1 (List.mem_cons.mpr (Or.inr present)), two.2⟩

private theorem permutation_keeps_nodup {α : Type} {first second : List α}
    (same : first.Perm second) : first.Nodup → second.Nodup := by
  induction same with
  | nil => exact id
  | @cons head before after same ih =>
      intro distinct
      have fields := List.nodup_cons.mp distinct
      exact List.nodup_cons.mpr
        ⟨fun present => fields.1 (same.mem_iff.mpr present), ih fields.2⟩
  | swap first second rest => exact nodup_swapped _ _ _
  | trans first second ihFirst ihSecond => exact fun distinct => ihSecond (ihFirst distinct)

private theorem range_nodup_constructive (count : Nat) : (List.range count).Nodup := by
  induction count with
  | zero => exact List.nodup_nil
  | succ count ih =>
      rw [List.range_succ]
      apply List.nodup_append.mpr
      refine ⟨ih, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
      · intro first present second singleton equal
        exact Nat.ne_of_lt (List.mem_range.mp present)
          (equal.trans (List.mem_singleton.mp singleton))

theorem relocation_cannot_drop_duplicate_or_add_an_original_slot
    (first stop anchor count : Nat) (blocks : List (Schedule Nat))
    (originalSlots : (allSlots blocks).Perm (List.range count)) :
    (allSlots (relocate first stop anchor blocks)).Perm (List.range count) ∧
      (allSlots (relocate first stop anchor blocks)).Nodup := by
  have exactSlots := (relocation_keeps_every_original_slot first stop anchor blocks).trans originalSlots
  exact ⟨exactSlots, permutation_keeps_nodup exactSlots.symm (range_nodup_constructive count)⟩

theorem relocation_preserves_all_full_layout_tokens_and_contexts
    (tree : Padded) (first stop anchor : Nat) (blocks : List (Schedule Nat)) :
    ((allSlots (relocate first stop anchor blocks)).map fun slot =>
      (slot, lookup (layoutRows tree 0) slot)).Perm
    ((allSlots blocks).map fun slot => (slot, lookup (layoutRows tree 0) slot)) :=
  (relocation_keeps_every_original_slot first stop anchor blocks).map _

theorem every_original_parallel_block_survives_unchanged
    (first stop anchor : Nat) (blocks : List (Schedule Nat))
    (left right : Schedule Nat) (present : Schedule.par left right ∈ blocks) :
    Schedule.par left right ∈ relocate first stop anchor blocks :=
  (relocation_is_a_permutation_of_the_exact_old_blocks first stop anchor blocks).mem_iff.mpr present

private theorem filter_erasure {α β : Type} (read : α → Option β) (pick : α → Bool)
    (items : List α) (inactive : ∀ item ∈ items, pick item = true → read item = none) :
    (items.filter pick).filterMap read = [] ∧
      (items.filter (fun item => !pick item)).filterMap read = items.filterMap read := by
  induction items with
  | nil => simp
  | cons head tail ih =>
      have rest := ih (fun item member picked => inactive item (List.mem_cons_of_mem _ member) picked)
      cases picked : pick head with
      | false => cases readAt : read head <;> simp [picked, readAt, rest.1, rest.2]
      | true =>
          have empty := inactive head List.mem_cons_self picked
          simp [picked, empty, rest.1, rest.2]

private theorem relocation_erasure {β : Type} (read : Schedule Nat → Option β)
    (first stop anchor : Nat) (blocks : List (Schedule Nat))
    (inactive : ∀ block, moved first stop block = true → read block = none) :
    (relocate first stop anchor blocks).filterMap read = blocks.filterMap read := by
  have filtered := filter_erasure read (moved first stop) (blocks.drop anchor)
    (fun block _ picked => inactive block picked)
  simp only [relocate, List.filterMap_append, filtered.1, filtered.2, List.nil_append]
  rw [← List.filterMap_append, List.take_append_drop]

private theorem moved_erases
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop : Nat)
    (checked : armChecked indexed first stop = true) (block : Schedule Nat)
    (picked : moved first stop block = true) :
    block.erase (lookup (selectedRows choices tree 0)) = none := by
  cases block with
  | original slot =>
      have missing := a_checked_arm_erases_through_the_original_selected_rows
        indexed first stop slot checked picked
      simp [Schedule.erase, missing]
  | seq => simp [moved] at picked
  | par => simp [moved] at picked

theorem relocation_preserves_the_exact_original_selected_block_list
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop anchor : Nat)
    (checked : armChecked indexed first stop = true) (blocks : List (Schedule Nat)) :
    selectedBlocks choices tree (relocate first stop anchor blocks) =
      selectedBlocks choices tree blocks :=
  relocation_erasure _ first stop anchor blocks (moved_erases indexed first stop checked)

theorem relocation_preserves_selected_erasure_with_every_parallel_block
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop anchor : Nat)
    (checked : armChecked indexed first stop = true) (blocks : List (Schedule Nat)) :
    selectedSchedule choices tree (relocate first stop anchor blocks) =
      selectedSchedule choices tree blocks :=
  congrArg render (relocation_preserves_the_exact_original_selected_block_list
    indexed first stop anchor checked blocks)

theorem every_current_selected_before_relation_is_identical
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop anchor : Nat)
    (checked : armChecked indexed first stop = true) (blocks : List (Schedule Nat))
    (one two : Occurrence) :
    selectedBefore choices tree (relocate first stop anchor blocks) one two ↔
      selectedBefore choices tree blocks one two := by
  unfold selectedBefore
  rw [relocation_preserves_selected_erasure_with_every_parallel_block
    indexed first stop anchor checked blocks]

theorem relocation_keeps_original_issuance_and_the_complete_ownership_normalization
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop anchor : Nat)
    (checked : armChecked indexed first stop = true) (blocks : List (Schedule Nat))
    (issuance : List Issuance) :
    normalizeSelected original issuance
        (selectedSource choices tree (relocate first stop anchor blocks)) =
      normalizeSelected original issuance (selectedSource choices tree blocks) := by
  unfold selectedSource
  rw [relocation_preserves_selected_erasure_with_every_parallel_block
    indexed first stop anchor checked blocks]

theorem relocation_keeps_an_arbitrary_stateful_fold_of_the_selected_occurrences
    {State : Type} {nullable : Address → Bool} {original : Source}
    {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (first stop anchor : Nat)
    (checked : armChecked indexed first stop = true) (blocks : List (Schedule Nat))
    (step : State → Occurrence → State) (initial : State) :
    ((selectedBlocks choices tree (relocate first stop anchor blocks)).flatMap Schedule.leaves).foldl
        step initial =
      ((selectedBlocks choices tree blocks).flatMap Schedule.leaves).foldl step initial := by
  rw [relocation_preserves_the_exact_original_selected_block_list
    indexed first stop anchor checked blocks]

theorem a_selected_erasure_row_is_still_the_actual_original_message
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (slot : Nat) (occurrence : Occurrence)
    (found : lookup (selectedRows choices tree 0) slot = some occurrence) :
    (occurrence.origin, occurrence.message) ∈ original.messageEntries 0 := by
  apply derived_selected_messages_have_exact_original_origins
    indexed.certificate.derivesOriginal choices occurrence
  rw [← selected_rows_are_exactly_semantic_erasure choices tree 0]
  exact List.mem_map.mpr ⟨(slot, occurrence), lookup_member _ slot occurrence found, rfl⟩

structure Move where
  first : Nat
  stop : Nat
  anchor : Nat
  deriving Repr, DecidableEq

def repeated : List Move → List (Schedule Nat) → List (Schedule Nat)
  | [], blocks => blocks
  | move :: rest, blocks => repeated rest (relocate move.first move.stop move.anchor blocks)

theorem repeated_relocations_keep_every_original_slot_once
    (moves : List Move) (blocks : List (Schedule Nat)) :
    (allSlots (repeated moves blocks)).Perm (allSlots blocks) := by
  induction moves generalizing blocks with
  | nil => exact List.Perm.refl _
  | cons move rest ih =>
      exact (ih (relocate move.first move.stop move.anchor blocks)).trans
        (relocation_keeps_every_original_slot move.first move.stop move.anchor blocks)

theorem repeated_relocations_use_the_same_original_selected_erasure
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (moves : List Move)
    (checked : ∀ move ∈ moves, armChecked indexed move.first move.stop = true)
    (blocks : List (Schedule Nat)) :
    selectedBlocks choices tree (repeated moves blocks) = selectedBlocks choices tree blocks := by
  induction moves generalizing blocks with
  | nil => rfl
  | cons move rest ih =>
      have tail := fun item member => checked item (List.mem_cons_of_mem _ member)
      rw [repeated, ih tail]
      exact relocation_preserves_the_exact_original_selected_block_list indexed
        move.first move.stop move.anchor (checked move List.mem_cons_self) blocks

theorem repeated_relocations_preserve_the_same_selected_before_and_ownership
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (moves : List Move)
    (checked : ∀ move ∈ moves, armChecked indexed move.first move.stop = true)
    (blocks : List (Schedule Nat)) (issuance : List Issuance) (one two : Occurrence) :
    (selectedBefore choices tree (repeated moves blocks) one two ↔
      selectedBefore choices tree blocks one two) ∧
    normalizeSelected original issuance (selectedSource choices tree (repeated moves blocks)) =
      normalizeSelected original issuance (selectedSource choices tree blocks) := by
  have same := repeated_relocations_use_the_same_original_selected_erasure indexed moves checked blocks
  constructor
  · unfold selectedBefore selectedSchedule
    rw [same]
  · unfold selectedSource selectedSchedule
    rw [same]

/-- The actual candidate validator remains an argument, unchanged. Its full
source/Binding/cut/execution result is required for either proposal. -/
def checkedChoice {Candidate : Type} (check : Candidate → Bool)
    (original proposal : Candidate) : Option Candidate :=
  if check proposal then some proposal else if check original then some original else none

theorem a_returned_candidate_passed_the_unchanged_complete_checker
    {Candidate : Type} (check : Candidate → Bool) (original proposal result : Candidate)
    (returned : checkedChoice check original proposal = some result) : check result = true := by
  unfold checkedChoice at returned
  split at returned
  next passed => cases returned; exact passed
  next refused =>
    split at returned
    next passed => cases returned; exact passed
    next refusedOld => contradiction

theorem the_original_checked_proposal_remains_available_as_fallback
    {Candidate : Type} (check : Candidate → Bool) (original proposal : Candidate)
    (passed : check original = true) :
    (checkedChoice check original proposal).isSome = true := by
  unfold checkedChoice
  cases choice : check proposal <;> simp [passed]

theorem two_refused_proposals_cannot_create_a_success
    {Candidate : Type} (check : Candidate → Bool) (original proposal : Candidate)
    (oldRefused : check original = false) (newRefused : check proposal = false) :
    checkedChoice check original proposal = none := by
  simp [checkedChoice, oldRefused, newRefused]

end Hibana.NullableInactiveArmProposal
