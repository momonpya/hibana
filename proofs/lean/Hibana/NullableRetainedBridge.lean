import Hibana.NullableRetainedContext

set_option autoImplicit false

/-!
The context query used for a retained child is independent of where the
checked positive resumption puts that child. Recover an outer visit only
from an actual selected original anchor and its complete enclosing stamps.
Do not turn the new child into that old child's visit.

The Rust adapter still uses the existing checked SourcePath resumption
anchor and position transformations. These theorems do not grant a source
edge discharge or a terminal operation by themselves. Original Binding,
all-slot permutation, retained entry-owner, and actual capture checks remain.
-/
namespace Hibana.NullableRetainedBridge
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionDomain NullableExpansionGraft
open NullableRetainedContext

/-- Strict original-source ancestry and the exact stored suffix are both
    required. Numeric scope intervals or an origin ordinal are insufficient. -/
def recoverEnclosing (site : Address) (child : Instance) : Option VisitKey :=
  if (2 :: site).IsSuffix child.site then
    match contextAt site child.enclosing with
    | some (ordinal, context) => some ⟨⟨site, context⟩, ordinal⟩
    | none => none
  else none

theorem recovered_parent_is_the_exact_original_enclosing_context
    (site : Address) (child : Instance) (outer : VisitKey)
    (found : recoverEnclosing site child = some outer) :
    outer.scope.site = site ∧ Enclosing outer child := by
  unfold recoverEnclosing at found
  split at found
  next source =>
    cases atContext : contextAt site child.enclosing with
    | none => simp [atContext] at found
    | some value =>
      obtain ⟨ordinal, context⟩ := value
      simp only [atContext, Option.some.injEq] at found
      subst outer
      exact ⟨rfl, source, atContext⟩
  next missing => simp at found

theorem a_known_outer_visit_is_recovered_without_changing_its_stamps
    (outer : VisitKey) (child : Instance) (inside : Enclosing outer child) :
    recoverEnclosing outer.scope.site child = some outer := by
  rcases outer with ⟨⟨site, context⟩, ordinal⟩
  simp [recoverEnclosing, inside.source, inside.context]

theorem missing_outer_context_is_not_invented
    (site : Address) (child : Instance)
    (missing : contextAt site child.enclosing = none) :
    recoverEnclosing site child = none := by
  simp [recoverEnclosing, missing]

/-- Rust chooses a selected anchor through the checked SourcePath Binding
    rows, not the first structural slot used by its separate entry-owner
    check. A dormant or unselected slot has no such binding. -/
theorem a_selected_binding_anchor_has_an_actual_source_occurrence
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree)
    (event : Nat) (binding : Binding)
    (selected : (event, binding) ∈ indexed.bindings) :
    ∃ occurrence,
      (event, occurrence) ∈ selectedRows choices tree 0 ∧
      occurrence ∈ (tree.erase choices).occurrences ∧
      binding.message = occurrence.message := by
  obtain ⟨occurrence, present, same⟩ :=
    every_emitted_binding_has_its_exact_selected_occurrence
      (checked_reindex_is_exact_alignment _ _ _ _ indexed.checked)
      event binding selected
  refine ⟨occurrence, present, ?_, same⟩
  rw [← selected_rows_are_exactly_semantic_erasure choices tree 0]
  exact List.mem_map.mpr ⟨(event, occurrence), present, rfl⟩

/-- The genuine selected anchor supplies the body, original source position,
    and full child context. No choice of a later placement changes those facts. -/
theorem a_recovered_parent_is_supported_by_the_original_selected_anchor
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (anchor : SelectedAnchor nullable original choices tree)
    (site : Address) (outer : VisitKey)
    (found : recoverEnclosing site anchor.visit.key.scope = some outer) :
    ∃ body origin,
      ⟨anchor.visit.key.scope.site, body, origin⟩ ∈ sourceRolls original [] 0 ∧
      Derives nullable body (2 :: anchor.visit.key.scope.site)
        (⟨anchor.visit.key.scope.site, anchor.visit.key.ordinal⟩ ::
          anchor.visit.key.scope.enclosing) origin anchor.visit.body ∧
      (anchor.visit.body.erase choices).occurrences ≠ [] ∧
      outer.contains anchor.occurrence = true := by
  obtain ⟨body, origin, atSource, bodyDerived, nonempty⟩ :=
    a_selected_anchor_has_an_original_body_not_a_padding_placeholder anchor
  have enclosing :=
    (recovered_parent_is_the_exact_original_enclosing_context
      site anchor.visit.key.scope outer found).2
  exact ⟨body, origin, atSource, bodyDerived, nonempty,
    a_resumed_body_preserves_each_checked_enclosing_visit
      bodyDerived choices outer enclosing anchor.occurrence anchor.inVisit⟩

theorem every_new_child_occurrence_keeps_that_recovered_parent
    {nullable : Address → Bool} {body : Source} {child : Instance}
    {ordinal origin : Nat} {freshBody : Padded}
    (derived : Derives nullable body (2 :: child.site)
      (⟨child.site, ordinal⟩ :: child.enclosing) origin freshBody)
    (choices : Choices) (site : Address) (outer : VisitKey)
    (found : recoverEnclosing site child = some outer)
    (occurrence : Occurrence)
    (selected : occurrence ∈ (freshBody.erase choices).occurrences) :
    outer.contains occurrence = true :=
  a_resumed_body_preserves_each_checked_enclosing_visit derived choices outer
    (recovered_parent_is_the_exact_original_enclosing_context site child outer found).2
    occurrence selected

/-- The positive retained syntax has two proof-leaf orders. After keeps the
    earlier child first; Before/Alongside/Between keep the resumed child first.
    This is precisely context_child's immutable base offset, not event order. -/
inductive Placement where
  | after | before | alongside | between
  deriving Repr, DecidableEq

inductive Child where
  | earlier | resumed
  deriving Repr, DecidableEq

def leafOffset (placement : Placement) (oldSlots newSlots : Nat) : Child → Nat :=
  match placement with
  | .after => fun child => match child with | .earlier => 0 | .resumed => oldSlots
  | .before | .alongside | .between =>
      fun child => match child with | .earlier => newSlots | .resumed => 0

def leafPosition (placement : Placement) (oldSlots newSlots base : Nat)
    (child : Child) (slot : Nat) : Nat :=
  base + leafOffset placement oldSlots newSlots child + slot

theorem retained_children_have_disjoint_proof_leaf_coordinates
    (placement : Placement) (oldSlots newSlots base oldLocal newLocal : Nat)
    (oldBound : oldLocal < oldSlots) (newBound : newLocal < newSlots) :
    leafPosition placement oldSlots newSlots base .earlier oldLocal ≠
      leafPosition placement oldSlots newSlots base .resumed newLocal := by
  cases placement <;> simp only [leafPosition, leafOffset] <;> omega

theorem a_reused_dag_step_keeps_its_exact_child_occurrence
    (placement : Placement) (oldSlots newSlots base first second : Nat)
    (child : Child)
    (same : leafPosition placement oldSlots newSlots base child first =
      leafPosition placement oldSlots newSlots base child second) : first = second := by
  unfold leafPosition at same
  omega

/-- Each redirect selects a child index already checked by the postorder
    unfolding validator. The base may change, but the proof index decreases. -/
inductive Redirects : Nat → List Nat → Prop where
  | nil (current : Nat) : Redirects current []
  | cons {current next : Nat} {rest : List Nat} (earlier : next < current)
      (tail : Redirects next rest) : Redirects current (next :: rest)

theorem the_original_proof_size_bounds_every_anchor_redirect_chain
    {root : Nat} {chain : List Nat} (checked : Redirects root chain) :
    chain.length ≤ root := by
  induction checked with
  | nil => simp
  | cons earlier tail ih => simp only [List.length_cons]; omega

theorem an_anchor_redirect_cannot_return_to_its_old_proof_node
    {root : Nat} {chain : List Nat} (checked : Redirects root chain)
    (node : Nat) (present : node ∈ chain) : node < root := by
  induction checked with
  | nil => simp at present
  | cons earlier tail ih =>
      rcases List.mem_cons.mp present with head | later
      · subst node; exact earlier
      · exact Nat.lt_trans (ih later) earlier

/-- Context recovery neither rewrites a selected message nor normalizes it
    under a different physical actor. The unchanged alignment checker is kept. -/
theorem ancestry_recovery_keeps_every_original_binding
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)}
    {compact : Nat} (checked : reindex rows bindings compact = some output) :
    output.map Prod.snd = bindings.map Prod.snd ∧
      output.map Prod.fst = rows.map Prod.fst ∧ output.length = rows.length := by
  have aligned := checked_reindex_is_exact_alignment _ _ _ _ checked
  have unchanged := alignment_preserves_all_original_binding_fields_and_exact_slots aligned
  exact ⟨unchanged.2.1, unchanged.1, unchanged.2.2.1⟩

namespace Example
open NullableRetainedContext.Example

theorem before_and_between_do_not_reuse_the_old_child_leaf :
    leafPosition .before 20 2 0 .resumed 0 = 0 ∧
      leafPosition .before 20 2 0 .earlier 5 = 7 ∧
      leafPosition .between 20 2 0 .resumed 0 = 0 ∧
      leafPosition .between 20 2 0 .earlier 5 = 7 := by decide

theorem actual_outer_context_is_recovered_and_a_foreign_parent_is_absent :
    recoverEnclosing [] child = some outer ∧
      recoverEnclosing [1] child = none := by decide

theorem a_matching_original_span_does_not_supply_an_outer_context :
    recoverEnclosing [] { child with enclosing := [] } = none := by decide
end Example

#print axioms recovered_parent_is_the_exact_original_enclosing_context
#print axioms a_selected_binding_anchor_has_an_actual_source_occurrence
#print axioms a_recovered_parent_is_supported_by_the_original_selected_anchor
#print axioms every_new_child_occurrence_keeps_that_recovered_parent
#print axioms retained_children_have_disjoint_proof_leaf_coordinates
#print axioms the_original_proof_size_bounds_every_anchor_redirect_chain
#print axioms ancestry_recovery_keeps_every_original_binding

end Hibana.NullableRetainedBridge
