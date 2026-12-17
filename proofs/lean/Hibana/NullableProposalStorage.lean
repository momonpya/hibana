import Hibana.NullableExpansionWeaveMany

set_option autoImplicit false

/-!
Representation correspondence for the finite observed-order PROPOSAL. The
proposal is not an execution certificate. Its immutable edge relation is the
original selected source order minus an exact, source-bound nullable cut.

The Rust change justified here replaces a materialized square edge cache by
re-evaluation of that same relation. Selection, original issuance, owner and
transfer-conflict tests, stable observation/slot tie order, all-slot geometry,
capture replay and the independent complete checker remain unchanged.

A separate slot capacity is a storage boundary, not a semantic horizon.
An undersized checked expansion reports its actual required slot count. It
does not yield a successful audit or a claim that the source is invalid.
-/
namespace Hibana.NullableProposalStorage
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionWeave NullableExpansionWeaveMany

def lookupOccurrence : List (Nat × Occurrence) → Nat → Option Occurrence
  | [], _ => none
  | (position, occurrence) :: rest, wanted =>
      if position = wanted then some occurrence else lookupOccurrence rest wanted

theorem a_lookup_is_an_actual_selected_row
    (rows : List (Nat × Occurrence)) (slot : Nat) (occurrence : Occurrence)
    (found : lookupOccurrence rows slot = some occurrence) :
    (slot, occurrence) ∈ rows := by
  induction rows with
  | nil => simp [lookupOccurrence] at found
  | cons head tail ih =>
      rcases head with ⟨position, value⟩
      by_cases same : position = slot
      · have equal : value = occurrence := by simpa [lookupOccurrence, same] using found
        simp [same, equal]
      · exact List.mem_cons_of_mem _ (ih (by simpa [lookupOccurrence, same] using found))

abbrev Edge := Nat → Nat → Bool

def sourceEdge {nullable : Address → Bool} {original : Source}
    {choices : Choices} {tree : Padded}
    (cuts : List (CutSite nullable original choices tree)) : Edge :=
  fun before after =>
    match lookupOccurrence (selectedRows choices tree 0) before,
        lookupOccurrence (selectedRows choices tree 0) after with
    | some first, some second =>
        tree.layout.before before after && !discharged cuts first second
    | _, _ => false

theorem padding_or_unselected_slots_contribute_no_proposal_edge
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {tree : Padded} (cuts : List (CutSite nullable original choices tree))
    (before after : Nat)
    (absent : lookupOccurrence (selectedRows choices tree 0) before = none ∨
      lookupOccurrence (selectedRows choices tree 0) after = none) :
    sourceEdge cuts before after = false := by
  rcases absent with first | second
  · simp [sourceEdge, first]
  · cases lookupOccurrence (selectedRows choices tree 0) before <;>
      simp [sourceEdge, second]

theorem a_retained_edge_keeps_the_exact_original_selected_occurrences
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {tree : Padded} (cuts : List (CutSite nullable original choices tree))
    (before after : Nat) (kept : sourceEdge cuts before after = true) :
    ∃ first second,
      (before, first) ∈ selectedRows choices tree 0 ∧
      (after, second) ∈ selectedRows choices tree 0 ∧
      tree.layout.before before after = true ∧ discharged cuts first second = false := by
  cases one : lookupOccurrence (selectedRows choices tree 0) before with
  | none => simp [sourceEdge, one] at kept
  | some first =>
      cases two : lookupOccurrence (selectedRows choices tree 0) after with
      | none => simp [sourceEdge, one, two] at kept
      | some second =>
          have both : tree.layout.before before after = true ∧
              discharged cuts first second = false := by
            simpa [sourceEdge, one, two] using kept
          exact ⟨first, second,
            a_lookup_is_an_actual_selected_row _ _ _ one,
            a_lookup_is_an_actual_selected_row _ _ _ two, both⟩

theorem dropping_an_original_edge_requires_an_actual_source_cut
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {tree : Padded} (cuts : List (CutSite nullable original choices tree))
    (before after : Nat) (first second : Occurrence)
    (one : lookupOccurrence (selectedRows choices tree 0) before = some first)
    (two : lookupOccurrence (selectedRows choices tree 0) after = some second)
    (oldEdge : tree.layout.before before after = true)
    (removed : sourceEdge cuts before after = false) :
    ∃ cut ∈ cuts,
      cut.roll ∈ sourceRolls original [] 0 ∧ nullable cut.roll.site = true ∧
      cut.key ∈ selectedVisitKeys choices tree ∧ cut.discharges first second = true := by
  have omitted : discharged cuts first second = true := by
    simpa [sourceEdge, one, two, oldEdge] using removed
  obtain ⟨cut, present, checked⟩ := List.any_eq_true.mp omitted
  exact ⟨cut, present, cut.originalRoll, cut.allowsEmpty, cut.actualInvocation, checked⟩

def CachedExactly (cache recomputed : Edge) : Prop :=
  ∀ before after, cache before after = recomputed before after

/-- A finite dense cache stores exactly one immutable Boolean per bounded
    pair. The Rust bit packing is the old representation of these cells. -/
abbrev DenseCache (slots : Nat) := Fin slots → Fin slots → Bool

def materialize (slots : Nat) (edge : Edge) : DenseCache slots :=
  fun before after => edge before.val after.val

def cachedRead (slots : Nat) (cache : DenseCache slots) : Edge :=
  fun before after =>
    if first : before < slots then
      if second : after < slots then cache ⟨before, first⟩ ⟨after, second⟩ else false
    else false

def boundedRead (slots : Nat) (edge : Edge) : Edge :=
  fun before after => if before < slots ∧ after < slots then edge before after else false

theorem materializing_then_reading_preserves_each_exact_source_edge
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {tree : Padded} (cuts : List (CutSite nullable original choices tree))
    (slots : Nat) :
    CachedExactly (cachedRead slots (materialize slots (sourceEdge cuts)))
      (boundedRead slots (sourceEdge cuts)) := by
  intro before after
  by_cases first : before < slots <;> by_cases second : after < slots <;>
    simp [cachedRead, materialize, boundedRead, first, second]

theorem recomputation_uses_the_identical_predicate_at_every_enumerated_pair
    (slots : Nat) (edge : Edge) (before after : Nat)
    (first : before < slots) (second : after < slots) :
    boundedRead slots edge before after = edge before after := by
  simp [boundedRead, first, second]

theorem an_exact_immutable_cache_is_the_same_edge_function
    (cache recomputed : Edge) (sameEdges : CachedExactly cache recomputed) :
    cache = recomputed := by
  funext before after
  exact sameEdges before after

/-- Rust initializes one checked indegree for each selected slot. The same
    source-edge predicate already excludes unselected and dormant slots. -/
def indegree (slots : Nat) (edge : Edge) (after : Nat) : Nat :=
  ((List.range slots).filter fun before => edge before after).length

/-- Rust uses checked subtraction. A cache replacement must preserve failure
    as well as the successful updated degree; saturation is not allowed. -/
def decrement (edge : Edge) (before after degree : Nat) : Option Nat :=
  if edge before after then
    if degree = 0 then none else some (degree - 1)
  else some degree

def removeBatch (edge : Edge) : List Nat → Nat → Nat → Option Nat
  | [], _, degree => some degree
  | before :: rest, after, degree =>
      (decrement edge before after degree).bind fun updated =>
        removeBatch edge rest after updated

theorem degree_initialization_and_every_checked_update_are_unchanged
    (cache recomputed : Edge) (sameEdges : CachedExactly cache recomputed)
    (slots before after degree : Nat) (batch : List Nat) :
    indegree slots cache after = indegree slots recomputed after ∧
      decrement cache before after degree = decrement recomputed before after degree ∧
      removeBatch cache batch after degree = removeBatch recomputed batch after degree := by
  rw [an_exact_immutable_cache_is_the_same_edge_function cache recomputed sameEdges]
  exact ⟨rfl, rfl, rfl⟩

/-- The original deterministic minimum uses observation time, then original
    slot index. Binding readiness and pending state are supplied unchanged. -/
def better (priority : Nat → Nat) (first second : Nat) : Bool :=
  decide (priority first < priority second ∨
    (priority first = priority second ∧ first < second))

def leader (slots : Nat) (priority : Nat → Nat) (pending ready : Nat → Bool)
    (degrees : Nat → Nat) : Option Nat :=
  (List.range slots).foldl (fun selected event =>
    if pending event && ready event && decide (degrees event = 0) then
      match selected with
      | none => some event
      | some old => if better priority event old then some event else some old
    else selected) none

theorem replacing_the_cache_keeps_the_stable_leader_and_tie_order
    (cache recomputed : Edge) (sameEdges : CachedExactly cache recomputed)
    (slots : Nat) (priority : Nat → Nat) (pending ready : Nat → Bool) :
    leader slots priority pending ready (indegree slots cache) =
      leader slots priority pending ready (indegree slots recomputed) := by
  rw [an_exact_immutable_cache_is_the_same_edge_function cache recomputed sameEdges]

/-- The unchanged remainder may include original issuance updates, real
    normalized Binding checks, overlap batching, transfer/use exclusions and
    all-slot output. This is representation congruence, not a new algorithm or
    an assertion that a proposal is valid without the execution checker. -/
def runFinite {State : Type} (step : Edge → State → Option State)
    (edge : Edge) : Nat → State → Option State
  | 0, state => some state
  | fuel + 1, state => (step edge state).bind (runFinite step edge fuel)

theorem any_finite_unchanged_continuation_and_full_checker_have_the_same_result
    {State Verdict : Type} (step : Edge → State → Option State)
    (checker : Option State → Verdict) (cache recomputed : Edge)
    (sameEdges : CachedExactly cache recomputed) (fuel : Nat) (state : State) :
    checker (runFinite step cache fuel state) =
      checker (runFinite step recomputed fuel state) := by
  rw [an_exact_immutable_cache_is_the_same_edge_function cache recomputed sameEdges]

/-- Four event-sized arrays replace the square matrix: first/last observation,
    state, and indegree. Remaining arrays are source/issuance/capture-sized. -/
def proposalWords (slots sources initials calls : Nat) : Nat :=
  4 * slots + sources + initials + calls

theorem increasing_actual_slots_has_linear_proposal_storage
    (slots extra sources initials calls : Nat) :
    proposalWords (slots + extra) sources initials calls =
      proposalWords slots sources initials calls + 4 * extra := by
  simp [proposalWords, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

inductive CapacityResult where
  | needSlots (required : Nat)
  | checked (verdict : Bool)
  deriving Repr, DecidableEq

def capacityCheck {Candidate : Type} (capacity : Nat) (size : Candidate → Nat)
    (fullChecker : Candidate → Bool) (candidate : Candidate) : CapacityResult :=
  if size candidate ≤ capacity then .checked (fullChecker candidate)
  else .needSlots (size candidate)

theorem an_undersized_candidate_reports_its_actual_expansion_and_cannot_succeed
    {Candidate : Type} (capacity : Nat) (size : Candidate → Nat)
    (fullChecker : Candidate → Bool) (candidate : Candidate)
    (small : ¬size candidate ≤ capacity) :
    capacityCheck capacity size fullChecker candidate = .needSlots (size candidate) ∧
      capacityCheck capacity size fullChecker candidate ≠ .checked true := by
  simp [capacityCheck, small]

theorem a_successful_capacity_check_still_requires_the_full_independent_checker
    {Candidate : Type} (capacity : Nat) (size : Candidate → Nat)
    (fullChecker : Candidate → Bool) (candidate : Candidate)
    (passed : capacityCheck capacity size fullChecker candidate = .checked true) :
    size candidate ≤ capacity ∧ fullChecker candidate = true := by
  by_cases fits : size candidate ≤ capacity
  · exact ⟨fits, by simpa [capacityCheck, fits] using passed⟩
  · simp [capacityCheck, fits] at passed

theorem retrying_at_the_exact_reported_size_keeps_the_same_checker_verdict
    {Candidate : Type} (size : Candidate → Nat)
    (fullChecker : Candidate → Bool) (candidate : Candidate) :
    capacityCheck (size candidate) size fullChecker candidate =
      .checked (fullChecker candidate) := by
  simp [capacityCheck]

/- A source-derived control: the first actual nullable cut may discharge
   0→1, but it may not erase the outside order 1→2. A higher-priority slot 2
   is consequently not a zero-indegree leader ahead of slot 1. This is a
   structural regression, not an invented runtime capture. -/
namespace Example
open NullableExpansionWeaveMany.Example
def exactEdges : Edge := sourceEdge [firstCut, secondCut]
def wrongEdges : Edge := fun before after =>
  if before = 1 ∧ after = 2 then false else exactEdges before after
def pending : Nat → Bool := fun event => event == 1 || event == 2
def ready : Nat → Bool := fun _ => true
def priority : Nat → Nat := fun event => if event = 2 then 0 else 1

theorem the_exact_original_cut_keeps_the_external_edge :
    exactEdges 0 1 = false ∧ exactEdges 1 2 = true := by decide

theorem omitting_that_hard_edge_changes_the_first_stable_choice :
    leader 4 priority pending ready (indegree 4 exactEdges) = some 1 ∧
      leader 4 priority pending ready (indegree 4 wrongEdges) = some 2 := by decide

theorem exact_recomputation_preserves_checked_underflow :
    decrement exactEdges 1 2 0 = none ∧
      decrement exactEdges 1 2 1 = some 0 := by decide
end Example

#print axioms a_lookup_is_an_actual_selected_row
#print axioms padding_or_unselected_slots_contribute_no_proposal_edge
#print axioms a_retained_edge_keeps_the_exact_original_selected_occurrences
#print axioms dropping_an_original_edge_requires_an_actual_source_cut
#print axioms materializing_then_reading_preserves_each_exact_source_edge
#print axioms recomputation_uses_the_identical_predicate_at_every_enumerated_pair
#print axioms an_exact_immutable_cache_is_the_same_edge_function
#print axioms degree_initialization_and_every_checked_update_are_unchanged
#print axioms replacing_the_cache_keeps_the_stable_leader_and_tie_order
#print axioms any_finite_unchanged_continuation_and_full_checker_have_the_same_result
#print axioms increasing_actual_slots_has_linear_proposal_storage
#print axioms an_undersized_candidate_reports_its_actual_expansion_and_cannot_succeed
#print axioms a_successful_capacity_check_still_requires_the_full_independent_checker
#print axioms retrying_at_the_exact_reported_size_keeps_the_same_checker_verdict
#print axioms Example.the_exact_original_cut_keeps_the_external_edge
#print axioms Example.omitting_that_hard_edge_changes_the_first_stable_choice
#print axioms Example.exact_recomputation_preserves_checked_underflow
end Hibana.NullableProposalStorage
