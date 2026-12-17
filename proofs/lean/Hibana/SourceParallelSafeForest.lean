import Hibana.SourceParallelForest

set_option autoImplicit false

/-!
Safe order-preserving subchains cover a unique global forest of
identity-or-constant actions, all evaluated from the same actual initial input.
The structural bridge uses the established exact four-part rebuild relation.
Native ID uniqueness, chain order, coverage, complete pair policy, checked
decoding, and full acceptance remain explicit obligations.
-/
namespace Hibana.SourceParallelSafeForest
open NullableInactiveArmProposal SourceParallelRestriction SourceParallelAncestorChain

def run {α β : Type} (action : α → Option β) (initial : β) : List α → β
  | [] => initial
  | head :: tail => run action ((action head).getD initial) tail

private theorem run_append {α β : Type} (action : α → Option β)
    (left right : List α) (initial : β) :
    run action initial (left ++ right) = run action (run action initial left) right := by
  induction left generalizing initial with
  | nil => rfl
  | cons head tail ih => exact ih ((action head).getD initial)

private theorem run_map {α β γ : Type} (action : β → Option γ)
    (map : α → β) (ids : List α) (initial : γ) :
    run action initial (ids.map map) = run (fun id => action (map id)) initial ids := by
  induction ids generalizing initial with
  | nil => rfl
  | cons head tail ih => exact ih ((action (map head)).getD initial)

private theorem identity_list_keeps_initial {α β : Type} (action : α → Option β)
    (ids : List α) (inert : ∀ id ∈ ids, action id = none) (initial : β) :
    run action initial ids = initial := by
  induction ids generalizing initial with
  | nil => rfl
  | cons head tail ih =>
      have one := inert head List.mem_cons_self
      have rest : ∀ id ∈ tail, action id = none := by
        intro id member
        exact inert id (List.mem_cons_of_mem head member)
      simpa only [run, one, Option.getD_none] using ih rest initial

private theorem identity_or_last_write {α β : Type} (action : α → Option β)
    (ids : List α) :
    (∀ id ∈ ids, action id = none) ∨
      ∃ prior chosen suffix value,
        ids = prior ++ chosen :: suffix ∧ action chosen = some value ∧
          ∀ id ∈ suffix, action id = none := by
  induction ids with
  | nil => exact Or.inl (by intro id member; cases member)
  | cons head tail ih =>
      rcases ih with inert | ⟨prior, chosen, suffix, value, same, write, inert⟩
      · cases one : action head with
        | none =>
            left
            intro id member
            rcases List.mem_cons.mp member with equal | later
            · simpa only [equal] using one
            · exact inert id later
        | some value => exact Or.inr ⟨[], head, tail, value, rfl, one, inert⟩
      · refine Or.inr ⟨head :: prior, chosen, suffix, value, ?_, write, inert⟩
        simp only [List.cons_append, same]

private theorem a_sublist_containing_the_last_writer_has_the_same_result
    {α β : Type} (action : α → Option β)
    (prior : List α) (chosen : α) (suffix chain : List α) (value initial : β)
    (distinct : (prior ++ chosen :: suffix).Nodup)
    (subchain : chain.Sublist (prior ++ chosen :: suffix))
    (member : chosen ∈ chain) (write : action chosen = some value)
    (inert : ∀ id ∈ suffix, action id = none) :
    run action initial chain = value := by
  have pieces := List.nodup_append.mp distinct
  have notPrefix : chosen ∉ prior := by
    intro present
    exact pieces.2.2 chosen present chosen List.mem_cons_self rfl
  have notSuffix : chosen ∉ suffix := (List.nodup_cons.mp pieces.2.1).1
  rcases List.sublist_append_iff.mp subchain with
    ⟨before, after, chainSplit, beforeSub, afterSub⟩
  have inAfter : chosen ∈ after := by
    have inSplit : chosen ∈ before ++ after := chainSplit ▸ member
    rcases List.mem_append.mp inSplit with earlier | later
    · exact False.elim (notPrefix (beforeSub.mem earlier))
    · exact later
  rcases List.sublist_cons_iff.mp afterSub with skipped | ⟨tail, afterSplit, tailSub⟩
  · exact False.elim (notSuffix (skipped.mem inAfter))
  · rw [chainSplit, afterSplit, run_append]
    change run action ((action chosen).getD (run action initial before)) tail = value
    rw [write]
    exact identity_list_keeps_initial action tail
      (fun id present => inert id (tailSub.mem present)) value

theorem a_unique_forest_inherits_the_common_invariant_of_its_covering_subchains
    {α β : Type} (action : α → Option β) (initial : β) (safe : β → Prop)
    (forest : List α) (chains : List (List α))
    (distinct : forest.Nodup)
    (subchains : ∀ chain ∈ chains, chain.Sublist forest)
    (covered : ∀ id ∈ forest, ∃ chain ∈ chains, id ∈ chain)
    (initialSafe : safe initial)
    (chainSafe : ∀ chain ∈ chains, safe (run action initial chain)) :
    safe (run action initial forest) := by
  rcases identity_or_last_write action forest with inert |
    ⟨prior, chosen, suffix, value, same, write, inert⟩
  · rw [identity_list_keeps_initial action forest inert initial]
    exact initialSafe
  · have chosenMember : chosen ∈ forest := by
      rw [same]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    rcases covered chosen chosenMember with ⟨chain, included, member⟩
    have result := a_sublist_containing_the_last_writer_has_the_same_result
      action prior chosen suffix chain value initial
      (same ▸ distinct) (same ▸ subchains chain included) member write inert
    have safeValue : safe value := result ▸ chainSafe chain included
    rw [same, run_append]
    change safe (run action ((action chosen).getD (run action initial prior)) suffix)
    rw [write, Option.getD_some, identity_list_keeps_initial action suffix inert value]
    exact safeValue

def forced : Part → Part → Bool
  | .pre, .left | .pre, .right | .pre, .post | .left, .post | .right, .post => true
  | _, _ => false

def pairAction (boundary : Boundary) (first second : Nat) : Option Bool :=
  if boundary.classify first = boundary.classify second then none
  else some (forced (boundary.classify first) (boundary.classify second))

private theorem pair_action_has_the_exact_step_relation
    (boundary : Boundary) (first second : Nat) (old : Prop) (initial : Bool)
    (agrees : old ↔ initial = true) :
    ((old ∧ boundary.classify first = boundary.classify second) ∨
      Part.Before (boundary.classify first) (boundary.classify second)) ↔
      (pairAction boundary first second).getD initial = true := by
  cases one : boundary.classify first <;> cases two : boundary.classify second <;>
    simp [pairAction, one, two, Part.Before, forced, agrees]

theorem a_successful_rebuild_list_has_exactly_its_pair_action_fold
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) (distinct : input.leaves.Nodup)
    (first second : Nat) (one : first ∈ input.leaves) (two : second ∈ input.leaves)
    (initial : Bool) (agrees : input.Before first second ↔ initial = true) :
    output.Before first second ↔
      run (fun boundary => pairAction boundary first second) initial boundaries = true := by
  revert distinct one two initial agrees
  induction chain with
  | done tree =>
      intro _ _ _ initial agrees
      exact agrees
  | @step input middle output boundary rest rebuilt tail ih =>
      intro distinct one two initial agrees
      have slots := reconstruction_keeps_every_original_slot_without_duplication
        boundary.classify input distinct
      have kept : middle.leaves.Perm input.leaves ∧ middle.leaves.Nodup := by
        simpa only [rebuilt, optionalLeaves] using slots
      have relation := reconstruction_has_exactly_the_stated_relation
        boundary.classify input first second
      have stepRelation : middle.Before first second ↔
          (input.Before first second ∧ boundary.classify first = boundary.classify second) ∨
            Part.Before (boundary.classify first) (boundary.classify second) := by
        simpa only [rebuilt, optionalBefore, one, two, true_and] using relation
      have next := stepRelation.trans
        (pair_action_has_the_exact_step_relation boundary first second
          (input.Before first second) initial agrees)
      exact ih kept.2 (kept.1.mem_iff.mpr one) (kept.1.mem_iff.mpr two)
        ((pairAction boundary first second).getD initial) next

theorem covering_safe_subchains_add_no_forbidden_pair_to_the_successful_forest
    {α : Type} (boundary : α → Boundary) (forest : List α) (chains : List (List α))
    (unique : forest.Nodup)
    (subchains : ∀ chain ∈ chains, chain.Sublist forest)
    (covered : ∀ id ∈ forest, ∃ chain ∈ chains, id ∈ chain)
    (input output : Schedule Nat)
    (rebuilt : SuccessfulChain input (forest.map boundary) output)
    (distinct : input.leaves.Nodup) (protectedPair : Nat → Nat → Prop)
    (safe : ∀ chain ∈ chains, ∀ first ∈ input.leaves, ∀ second ∈ input.leaves,
      protectedPair first second → ¬ input.Before first second →
      run (fun id => pairAction (boundary id) first second) false chain = false) :
    ∀ first ∈ input.leaves, ∀ second ∈ input.leaves,
      protectedPair first second → ¬ input.Before first second →
      ¬ output.Before first second := by
  intro first one second two policy absent
  have folded := a_unique_forest_inherits_the_common_invariant_of_its_covering_subchains
    (fun id => pairAction (boundary id) first second) false (fun value => value = false)
    forest chains unique subchains covered rfl
    (fun chain member => safe chain member first one second two policy absent)
  have initial : input.Before first second ↔ false = true := by
    simp only [Bool.false_eq_true, iff_false]
    exact absent
  have relation := a_successful_rebuild_list_has_exactly_its_pair_action_fold
    input output (forest.map boundary) rebuilt distinct first second one two false initial
  rw [run_map, folded] at relation
  intro edge
  exact Bool.false_ne_true (relation.mp edge)

def incoming : Schedule Nat → Nat → List Nat
  | .original _, _ => []
  | .seq left right, target =>
      if target ∈ left.leaves then incoming left target
      else left.leaves ++ incoming right target
  | .par left right, target =>
      if target ∈ left.leaves then incoming left target else incoming right target

private theorem a_before_edge_has_its_target_in_the_tree
    (tree : Schedule Nat) (first target : Nat) (edge : tree.Before first target) :
    target ∈ tree.leaves := by
  induction tree with
  | original value => cases edge
  | seq left right ihl ihr =>
      rcases edge with beforeLeft | beforeRight | across
      · exact List.mem_append.mpr (Or.inl (ihl beforeLeft))
      · exact List.mem_append.mpr (Or.inr (ihr beforeRight))
      · exact List.mem_append.mpr (Or.inr across.2)
  | par left right ihl ihr =>
      rcases edge with beforeLeft | beforeRight
      · exact List.mem_append.mpr (Or.inl (ihl beforeLeft))
      · exact List.mem_append.mpr (Or.inr (ihr beforeRight))

theorem target_descent_marks_exactly_all_incoming_literal_edges
    (tree : Schedule Nat) (distinct : tree.leaves.Nodup) (first target : Nat)
    (present : target ∈ tree.leaves) :
    first ∈ incoming tree target ↔ tree.Before first target := by
  revert distinct present
  induction tree with
  | original value =>
      intro _ _
      simp [incoming, Schedule.Before]
  | seq left right ihl ihr =>
      intro distinct present
      have parts := List.nodup_append.mp distinct
      have either := List.mem_append.mp present
      by_cases inLeft : target ∈ left.leaves
      · have notRight : target ∉ right.leaves := by
          intro inRight
          exact parts.2.2 target inLeft target inRight rfl
        have noRight : ¬ right.Before first target := by
          intro edge
          exact notRight (a_before_edge_has_its_target_in_the_tree right first target edge)
        simp [incoming, inLeft, Schedule.Before, noRight, notRight, ihl parts.1 inLeft]
      · have inRight : target ∈ right.leaves := either.resolve_left inLeft
        have noLeft : ¬ left.Before first target := by
          intro edge
          exact inLeft (a_before_edge_has_its_target_in_the_tree left first target edge)
        simp [incoming, inLeft, Schedule.Before, noLeft, inRight,
          List.mem_append, ihr parts.2.1 inRight, or_comm]
  | par left right ihl ihr =>
      intro distinct present
      have parts := List.nodup_append.mp distinct
      have either := List.mem_append.mp present
      by_cases inLeft : target ∈ left.leaves
      · have notRight : target ∉ right.leaves := by
          intro inRight
          exact parts.2.2 target inLeft target inRight rfl
        have noRight : ¬ right.Before first target := by
          intro edge
          exact notRight (a_before_edge_has_its_target_in_the_tree right first target edge)
        simp [incoming, inLeft, Schedule.Before, noRight, ihl parts.1 inLeft]
      · have inRight : target ∈ right.leaves := either.resolve_left inLeft
        have noLeft : ¬ left.Before first target := by
          intro edge
          exact inLeft (a_before_edge_has_its_target_in_the_tree left first target edge)
        simp [incoming, inLeft, Schedule.Before, noLeft, ihr parts.2.1 inRight]

end Hibana.SourceParallelSafeForest
