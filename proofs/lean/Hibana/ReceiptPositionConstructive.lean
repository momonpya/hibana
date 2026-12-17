import Hibana.NullableExpansionAdapter
import Hibana.SelectedIdentityUniqueness

set_option autoImplicit false

namespace Hibana.ReceiptPositionConstructive
open EndpointDelegation NullableExpansion NullableExpansionAdapter

/-- Finite search compares the complete occurrence, including its structural
    identity, original source position and complete message. The old default
    zero is retained when no occurrence is selected. -/
def position (choices : Choices) (tree : Padded) (event : Occurrence) : Nat :=
  (((selectedRows choices tree 0).find? (fun row => decide (row.2 = event))).map
    Prod.fst).getD 0

theorem finite_position_has_the_exact_selected_occurrence
    (choices : Choices) (tree : Padded) (event : Occurrence)
    (selected : event ∈ (tree.erase choices).occurrences) :
    (position choices tree event, event) ∈ selectedRows choices tree 0 := by
  rw [← selected_rows_are_exactly_semantic_erasure choices tree 0] at selected
  obtain ⟨row, member, same⟩ := List.mem_map.mp selected
  have found : ((selectedRows choices tree 0).find?
      (fun item => decide (item.2 = event))).isSome :=
    List.find?_isSome.mpr ⟨row, member, by simp only [same, decide_true]⟩
  cases result : (selectedRows choices tree 0).find?
      (fun item => decide (item.2 = event)) with
  | none => simp only [result, Option.isSome_none, Bool.false_eq_true] at found
  | some actual =>
      have actualMember := List.mem_of_find?_eq_some result
      have matched : decide (actual.2 = event) = true :=
        List.find?_some (p := fun item : Nat × Occurrence => decide (item.2 = event)) result
      have exactOccurrence : actual.2 = event := of_decide_eq_true matched
      rcases actual with ⟨slot, occurrence⟩
      change occurrence = event at exactOccurrence
      subst occurrence
      simpa only [position, result, Option.map_some, Option.getD_some] using actualMember

theorem an_absent_occurrence_keeps_the_zero_default
    (choices : Choices) (tree : Padded) (event : Occurrence)
    (absent : event ∉ (tree.erase choices).occurrences) :
    position choices tree event = 0 := by
  have missing : (selectedRows choices tree 0).find?
      (fun item => decide (item.2 = event)) = none := by
    apply List.find?_eq_none.mpr
    intro row member matched
    have same : row.2 = event := of_decide_eq_true matched
    apply absent
    rw [← selected_rows_are_exactly_semantic_erasure choices tree 0]
    exact List.mem_map.mpr ⟨row, member, same⟩
  simp only [position, missing, Option.map_none, Option.getD_none]

private theorem matching_key_in_nodup_map_is_the_same_row
    {α β : Type} (rows : List α) (key : α → β)
    (unique : (rows.map key).Nodup) (first second : α)
    (one : first ∈ rows) (two : second ∈ rows) (same : key first = key second) :
    first = second := by
  induction rows with
  | nil => simp only [List.not_mem_nil] at one
  | cons head tail ih =>
      have nodup := List.nodup_cons.mp unique
      rcases List.mem_cons.mp one with rfl | firstAt
      · rcases List.mem_cons.mp two with rfl | secondAt
        · rfl
        · exact False.elim (nodup.1 (List.mem_map.mpr ⟨second, secondAt, same.symm⟩))
      · rcases List.mem_cons.mp two with rfl | secondAt
        · exact False.elim (nodup.1 (List.mem_map.mpr ⟨first, firstAt, same⟩))
        · exact ih nodup.2 firstAt secondAt

/-- Full selected identity uniqueness determines the slot of any actual
    occurrence; it is not assumed to follow merely from numeric slot bounds. -/
theorem an_exact_original_locator_has_the_same_selected_slot
    (choices : Choices) (tree : Padded)
    (unique : (tree.erase choices).identities.Nodup)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences)
    (slot : Nat) (located : (slot, event) ∈ selectedRows choices tree 0) :
    position choices tree event = slot := by
  have mappedUnique : ((selectedRows choices tree 0).map (fun row => row.2.identity)).Nodup := by
    rw [Expansion.identities, ← selected_rows_are_exactly_semantic_erasure choices tree 0,
      List.map_map] at unique
    exact unique
  have same := matching_key_in_nodup_map_is_the_same_row
    (selectedRows choices tree 0) (fun row => row.2.identity) mappedUnique
    (position choices tree event, event) (slot, event)
    (finite_position_has_the_exact_selected_occurrence choices tree event selected)
    located rfl
  exact congrArg Prod.fst same

/-- This is quantified over every locator satisfying the complete previous
    interface, rather than postulating a Boolean equivalence. -/
theorem every_exact_original_locator_agrees_on_the_complete_unique_domain
    (choices : Choices) (tree : Padded)
    (unique : (tree.erase choices).identities.Nodup)
    (other : Occurrence → Nat)
    (present : ∀ event ∈ (tree.erase choices).occurrences,
      (other event, event) ∈ selectedRows choices tree 0)
    (absent : ∀ event, event ∉ (tree.erase choices).occurrences → other event = 0) :
    position choices tree = other := by
  funext event
  by_cases selected : event ∈ (tree.erase choices).occurrences
  · exact an_exact_original_locator_has_the_same_selected_slot choices tree unique
      event selected (other event) (present event selected)
  · exact (an_absent_occurrence_keeps_the_zero_default choices tree event selected).trans
      (absent event selected).symm

/-- The unique domain above is obtained from the original Source derivation,
    including routes and repeated visits. It is not an extra caller check. -/
theorem every_original_source_derivation_determines_the_same_total_locator
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (choices : Choices) (other : Occurrence → Nat)
    (present : ∀ event ∈ (tree.erase choices).occurrences,
      (other event, event) ∈ selectedRows choices tree 0)
    (absent : ∀ event, event ∉ (tree.erase choices).occurrences → other event = 0) :
    position choices tree = other :=
  every_exact_original_locator_agrees_on_the_complete_unique_domain choices tree
    (SelectedIdentityUniqueness.every_derivation_has_unique_selected_identities derived choices)
    other present absent

end Hibana.ReceiptPositionConstructive
