import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.NullableSelectionEvidence
open EndpointDelegation NullableExpansion NullableExpansionAdapter

/- Retain the already-modelled source-route catalogue separately from selected
   actor/message rows. A route above zero children still has its own selected
   source arm. A route INSIDE one Dormant source body has no selected catalogue
   entry. No catalogue entry is a wire record, acceptance or visit credit. -/

def Matches (restored : Choices) (catalogue : List (Instance × RouteArm)) : Prop :=
  ∀ pair ∈ catalogue, restored pair.1 = pair.2

def read : List (Instance × RouteArm) → Instance → Option RouteArm
  | [], _ => none
  | (key, arm) :: rest, wanted => if key = wanted then some arm else read rest wanted

def restore (catalogue : List (Instance × RouteArm)) (fallback : Choices) : Choices :=
  fun key => (read catalogue key).getD (fallback key)

theorem original_catalogue_records_the_actual_source_choice
    (choices : Choices) (tree : Padded) : Matches choices (tree.selections choices) := by
  induction tree with
  | dormant => intro pair present; simp [Padded.selections] at present
  | atom => intro pair present; simp [Padded.selections] at present
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      intro pair present
      exact (List.mem_append.mp present).elim (ihl pair) (ihr pair)
  | route key resolver left right ihl ihr =>
      intro pair present
      simp only [Padded.selections, List.mem_cons] at present
      rcases present with same | rest
      · cases same; rfl
      · cases chosen : choices key with
        | left => exact ihl pair (by simpa [chosen] using rest)
        | right => exact ihr pair (by simpa [chosen] using rest)
  | visit key ordinal body ih => exact ih

theorem lookup_preserves_the_retained_key_and_arm
    (choices : Choices) (catalogue : List (Instance × RouteArm))
    (consistent : Matches choices catalogue) (key : Instance) (arm : RouteArm)
    (present : (key, arm) ∈ catalogue) : read catalogue key = some arm := by
  induction catalogue with
  | nil => simp at present
  | cons head tail ih =>
      rcases head with ⟨other, selected⟩
      by_cases same : other = key
      · have left := consistent (other, selected) (by simp)
        have right := consistent (key, arm) present
        have leftAtKey : choices key = selected := by simpa [same] using left
        have equal : selected = arm := leftAtKey.symm.trans right
        simp [read, same, equal]
      · have inTail : (key, arm) ∈ tail := by
          rcases List.mem_cons.mp present with equal | inside
          · cases equal; exact False.elim (same rfl)
          · exact inside
        have tailConsistent : Matches choices tail := fun pair member =>
          consistent pair (List.mem_cons_of_mem _ member)
        simpa [read, same] using ih tailConsistent inTail

theorem restoring_a_complete_original_catalogue_keeps_each_selected_route
    (choices fallback : Choices) (tree : Padded) :
    Matches (restore (tree.selections choices) fallback) (tree.selections choices) := by
  intro pair present
  rw [restore, lookup_preserves_the_retained_key_and_arm choices (tree.selections choices)
    (original_catalogue_records_the_actual_source_choice choices tree) pair.1 pair.2 present]
  rfl

theorem retained_choices_preserve_semantics_rows_catalogue_and_visit_identity
    (original restored : Choices) (tree : Padded)
    (same : Matches restored (tree.selections original)) :
    tree.erase restored = tree.erase original ∧
      (∀ start, selectedRows restored tree start = selectedRows original tree start) ∧
      tree.selections restored = tree.selections original ∧
      selectedVisitKeys restored tree = selectedVisitKeys original tree := by
  induction tree with
  | dormant => exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
  | atom => exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      have first : Matches restored (left.selections original) := fun pair member =>
        same pair (List.mem_append_left _ member)
      have second : Matches restored (right.selections original) := fun pair member =>
        same pair (List.mem_append_right _ member)
      rcases ihl first with ⟨le, lr, lc, lv⟩
      rcases ihr second with ⟨re, rr, rc, rv⟩
      exact ⟨by simp [Padded.erase, le, re],
        fun start => by simp [selectedRows, lr, rr],
        by simp [Padded.selections, lc, rc],
        by simp [selectedVisitKeys, lv, rv]⟩
  | route key resolver left right ihl ihr =>
      have atKey : restored key = original key := same (key, original key) (by simp [Padded.selections])
      cases chosen : original key with
      | left =>
          have inside : Matches restored (left.selections original) := fun pair member =>
            same pair (by simp [Padded.selections, chosen, member])
          rcases ihl inside with ⟨le, lr, lc, lv⟩
          exact ⟨by simp [Padded.erase, atKey, chosen, le],
            fun start => by simp [selectedRows, atKey, chosen, lr],
            by simp [Padded.selections, atKey, chosen, lc],
            by simp [selectedVisitKeys, atKey, chosen, lv]⟩
      | right =>
          have inside : Matches restored (right.selections original) := fun pair member =>
            same pair (by simp [Padded.selections, chosen, member])
          rcases ihr inside with ⟨re, rr, rc, rv⟩
          exact ⟨by simp [Padded.erase, atKey, chosen, re],
            fun start => by simp [selectedRows, atKey, chosen, rr],
            by simp [Padded.selections, atKey, chosen, rc],
            by simp [selectedVisitKeys, atKey, chosen, rv]⟩
  | visit key ordinal body ih =>
      rcases ih same with ⟨body, rows, choices, visits⟩
      exact ⟨body, rows, choices, by simp [selectedVisitKeys, visits]⟩

theorem retained_choices_preserve_original_issuance_and_all_normalized_bindings
    (original : Source) (issuance : List Issuance) (choices fallback : Choices) (tree : Padded) :
    tree.normalize original issuance (restore (tree.selections choices) fallback) =
      tree.normalize original issuance choices := by
  have same := (retained_choices_preserve_semantics_rows_catalogue_and_visit_identity choices
    (restore (tree.selections choices) fallback) tree
    (restoring_a_complete_original_catalogue_keeps_each_selected_route choices fallback tree)).1
  have selected := congrArg Expansion.source? same
  rw [erasure_commutes_with_selected_source, erasure_commutes_with_selected_source] at selected
  simp only [Padded.normalize, selected]

theorem a_route_above_zero_keeps_its_choice_but_zero_inside_has_none
    (key dormant : Instance) (origin : Nat) (body : Source) (right : Padded)
    (choices : Choices) (left : choices key = .left) :
    (Padded.route key none (.dormant dormant origin body) right).selections choices = [(key, .left)] ∧
      selectedRows choices (.route key none (.dormant dormant origin body) right) 0 = [] ∧
      (Padded.dormant dormant origin body).selections choices = [] := by
  simp [Padded.selections, selectedRows, left]

theorem actor_rows_cannot_recover_the_two_distinct_empty_route_choices
    (key first second : Instance) (a b : Nat) (left right : Source) :
    let tree := Padded.route key none (.dormant first a left) (.dormant second b right)
    selectedRows (fun _ => RouteArm.left) tree 0 = selectedRows (fun _ => RouteArm.right) tree 0 ∧
      tree.selections (fun _ => RouteArm.left) ≠ tree.selections (fun _ => RouteArm.right) := by
  simp [Padded.selections, selectedRows]

theorem missing_an_empty_route_entry_does_not_restore_its_original_arm
    (key : Instance) : restore [] (fun _ => RouteArm.right) key ≠ RouteArm.left := by
  simp [restore, read]

#print axioms original_catalogue_records_the_actual_source_choice
#print axioms lookup_preserves_the_retained_key_and_arm
#print axioms restoring_a_complete_original_catalogue_keeps_each_selected_route
#print axioms retained_choices_preserve_semantics_rows_catalogue_and_visit_identity
#print axioms retained_choices_preserve_original_issuance_and_all_normalized_bindings
#print axioms a_route_above_zero_keeps_its_choice_but_zero_inside_has_none
#print axioms actor_rows_cannot_recover_the_two_distinct_empty_route_choices
#print axioms missing_an_empty_route_entry_does_not_restore_its_original_arm
end Hibana.NullableSelectionEvidence
