import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.NullablePredecessors
open EndpointDelegation NullableExpansion NullableExpansionAdapter

/- The original positive skeleton remains the input for static image/source
   agreement. This explicitly classifies the edges whose minimum-zero prefix
   can be discharged by a separate checked kernel cut. It does not assert
   that dropping these edges alone authorizes an operation or a transfer. -/

def originalEdge (source : Source) (before after : Nat) : Bool :=
  decide (before < source.eventCount ∧ after < source.eventCount) &&
    source.before before after

def contains (roll : StaticRoll) (event : Nat) : Bool :=
  decide (roll.origin ≤ event ∧ event < roll.origin + roll.body.eventCount)

/-- The complete original body must precede the target; membership in a
    numeric span alone cannot turn a parallel sibling into a predecessor. -/
def prefixBefore (source : Source) (roll : StaticRoll) (after : Nat) : Bool :=
  decide (roll.origin + roll.body.eventCount ≤ source.eventCount ∧
    roll.origin + roll.body.eventCount ≤ after ∧ after < source.eventCount) &&
  (List.range roll.body.eventCount).all fun offset =>
    source.before (roll.origin + offset) after

def covers (source : Source) (nullable : Address → Bool)
    (before after : Nat) (roll : StaticRoll) : Bool :=
  nullable roll.site && contains roll before && prefixBefore source roll after

def covering (source : Source) (nullable : Address → Bool)
    (before after : Nat) : List StaticRoll :=
  (sourceRolls source [] 0).filter (covers source nullable before after)

def nullableEdge (source : Source) (nullable : Address → Bool)
    (before after : Nat) : Bool :=
  originalEdge source before after && !(covering source nullable before after).isEmpty

def hardEdge (source : Source) (nullable : Address → Bool)
    (before after : Nat) : Bool :=
  originalEdge source before after && (covering source nullable before after).isEmpty

theorem classification_keeps_every_original_edge (source : Source)
    (nullable : Address → Bool) (before after : Nat) :
    (hardEdge source nullable before after || nullableEdge source nullable before after) =
      originalEdge source before after := by
  unfold hardEdge nullableEdge
  cases originalEdge source before after <;>
    cases (covering source nullable before after).isEmpty <;> rfl

theorem classifications_are_disjoint (source : Source)
    (nullable : Address → Bool) (before after : Nat) :
    (hardEdge source nullable before after && nullableEdge source nullable before after) = false := by
  unfold hardEdge nullableEdge
  cases originalEdge source before after <;>
    cases (covering source nullable before after).isEmpty <;> rfl

theorem hard_edges_are_original {source : Source} {nullable : Address → Bool}
    {before after : Nat} (hard : hardEdge source nullable before after = true) :
    originalEdge source before after = true :=
  (Bool.and_eq_true_iff.mp hard).1

theorem nullable_edges_are_original {source : Source} {nullable : Address → Bool}
    {before after : Nat} (soft : nullableEdge source nullable before after = true) :
    originalEdge source before after = true :=
  (Bool.and_eq_true_iff.mp soft).1

theorem each_discharge_names_an_actual_source_roll {source : Source}
    {nullable : Address → Bool} {before after : Nat} {roll : StaticRoll}
    (member : roll ∈ covering source nullable before after) :
    roll ∈ sourceRolls source [] 0 ∧ nullable roll.site = true ∧
      contains roll before = true ∧ prefixBefore source roll after = true := by
  have fields := List.mem_filter.mp member
  have checked := Bool.and_eq_true_iff.mp fields.2
  have initial := Bool.and_eq_true_iff.mp checked.1
  exact ⟨fields.1, initial.1, initial.2, checked.2⟩

theorem a_scope_never_discharges_its_own_internal_edge {source : Source}
    {nullable : Address → Bool} {before after : Nat} {roll : StaticRoll}
    (inside : contains roll after = true) :
    roll ∉ covering source nullable before after := by
  intro member
  have bounded := (each_discharge_names_an_actual_source_roll member).2.2.2
  have target := of_decide_eq_true (Bool.and_eq_true_iff.mp bounded).1
  have body := of_decide_eq_true inside
  omega

theorem a_scope_never_discharges_an_external_predecessor {source : Source}
    {nullable : Address → Bool} {before after : Nat} {roll : StaticRoll}
    (outside : contains roll before = false) :
    roll ∉ covering source nullable before after := by
  intro member
  have present := (each_discharge_names_an_actual_source_roll member).2.2.1
  simp [outside] at present

theorem every_discharge_keeps_the_whole_source_prefix_check {source : Source}
    {nullable : Address → Bool} {before after : Nat} {roll : StaticRoll}
    (member : roll ∈ covering source nullable before after)
    {offset : Nat} (inside : offset < roll.body.eventCount) :
    source.before (roll.origin + offset) after = true := by
  have prefixChecked := (each_discharge_names_an_actual_source_roll member).2.2.2
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp prefixChecked).2 offset
    (List.mem_range.mpr inside)

theorem no_nullable_scopes_keeps_positive_source_edges (source : Source)
    (before after : Nat) :
    hardEdge source (fun _ => false) before after = originalEdge source before after ∧
      nullableEdge source (fun _ => false) before after = false := by
  have nothing : ∀ rows : List StaticRoll,
      rows.filter (covers source (fun _ => false) before after) = [] := by
    intro rows
    induction rows with
    | nil => rfl
    | cons row rows ih =>
        change rows.filter (covers source (fun _ => false) before after) = []
        exact ih
  have empty : covering source (fun _ => false) before after = [] :=
    nothing (sourceRolls source [] 0)
  unfold hardEdge nullableEdge
  rw [empty]
  cases originalEdge source before after <;> exact ⟨rfl, rfl⟩

/-- Admission is the conjunction, never the cursor's structural query alone.
    The cut proposition must be supplied by the separately checked source,
    selected invocation, accepted-I/O, ownership and live-value certificate. -/
def candidateAdmission (structural cut : Bool) : Bool := structural && cut

theorem every_new_candidate_still_requires_its_cut (structural cut : Bool)
    (admitted : candidateAdmission structural cut = true) : cut = true :=
  (Bool.and_eq_true_iff.mp admitted).2

theorem rejected_cut_cannot_be_overridden_by_candidate_discovery (structural : Bool) :
    candidateAdmission structural false = false := by
  cases structural <;> rfl

/-- Candidate discovery is a read-only query. Its result cannot set a row,
    choose an arm, increment an epoch, or create a completed-visit bit. -/
def query {α : Type} (progress : α) (candidates : List Nat) : α × List Nat :=
  (progress, candidates)

theorem candidate_query_preserves_exact_progress {α : Type} (progress : α)
    (candidates : List Nat) : (query progress candidates).1 = progress := rfl

private def wire (sender receiver label : Nat) : Message :=
  ⟨⟨0, sender⟩, ⟨0, receiver⟩, label, .wire 0⟩

def exampleBody : Source :=
  .seq (.send (wire 0 1 1)) (.send (wire 1 0 2))
def exampleSource : Source :=
  .seq (.send (wire 2 0 0))
    (.seq (.par (.roll exampleBody) (.send (wire 3 4 3)))
      (.seq (.send (wire 0 5 4)) (.send (wire 5 0 5))))
def exampleNullable (address : Address) : Bool := address == [0, 0, 1]

theorem exact_prefix_internal_sibling_and_continuation_classification :
    nullableEdge exampleSource exampleNullable 1 4 = true ∧
    hardEdge exampleSource exampleNullable 1 2 = true ∧
    hardEdge exampleSource exampleNullable 0 4 = true ∧
    hardEdge exampleSource exampleNullable 3 4 = true ∧
    originalEdge exampleSource 1 3 = false ∧
    nullableEdge exampleSource exampleNullable 1 3 = false ∧
    hardEdge exampleSource exampleNullable 4 5 = true := by
  decide

end Hibana.NullablePredecessors
