import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.NullableExpansionGraft
open EndpointDelegation NullableExpansion NullableExpansionAdapter

/-- The same monotone index relocation used by a fresh insertion. The gap
    contains only the new layout; no old dormant slot becomes an occurrence. -/
structure Insertion where
  boundary : Nat
  width : Nat
  deriving Repr, DecidableEq

def Insertion.relocate (insertion : Insertion) (event : Nat) : Nat :=
  if event < insertion.boundary then event else event + insertion.width

def Insertion.original (insertion : Insertion) (event : Nat) : Option Nat :=
  if event < insertion.boundary then some event
  else if insertion.boundary + insertion.width ≤ event then some (event - insertion.width)
  else none

theorem insertion_has_an_exact_left_inverse (insertion : Insertion) (event : Nat) :
    insertion.original (insertion.relocate event) = some event := by
  by_cases before : event < insertion.boundary
  · simp [Insertion.relocate, Insertion.original, before]
  · have after : insertion.boundary ≤ event := by omega
    have shifted : ¬ event + insertion.width < insertion.boundary := by omega
    have endAt : insertion.boundary + insertion.width ≤ event + insertion.width := by omega
    simp [Insertion.relocate, Insertion.original, before, shifted, endAt]

theorem insertion_never_aliases_old_occurrence_positions
    (insertion : Insertion) (first second : Nat)
    (same : insertion.relocate first = insertion.relocate second) : first = second := by
  have equal := congrArg insertion.original same
  rw [insertion_has_an_exact_left_inverse, insertion_has_an_exact_left_inverse] at equal
  exact Option.some.inj equal

theorem fresh_gap_has_no_previous_occurrence (insertion : Insertion) (event : Nat)
    (inside : insertion.boundary ≤ event ∧ event < insertion.boundary + insertion.width) :
    insertion.original event = none := by
  have notBefore : ¬ event < insertion.boundary := by omega
  have notAfter : ¬ insertion.boundary + insertion.width ≤ event := by omega
  simp [Insertion.original, notBefore, notAfter]

abbrev Rows := List (Nat × Occurrence)

def atRow (rows : Rows) (event : Nat) : Option Occurrence :=
  (rows.find? fun row => row.1 == event).map Prod.snd

/-- A source checker derives both row lists independently. This guard checks
    preservation of every old selected row, not only rows already observed.
    The exact source message, origin and structural instance must all match. -/
def preservesRows (insertion : Insertion) (oldRows newRows : Rows) : Bool :=
  oldRows.all fun row => decide (atRow newRows (insertion.relocate row.1) = some row.2)

theorem checked_graft_preserves_every_previous_selected_row
    (insertion : Insertion) (oldRows newRows : Rows)
    (checked : preservesRows insertion oldRows newRows = true)
    (event : Nat) (occurrence : Occurrence) (present : (event, occurrence) ∈ oldRows) :
    atRow newRows (insertion.relocate event) = some occurrence :=
  of_decide_eq_true (List.all_eq_true.mp checked (event, occurrence) present)

structure CapturePoint where
  producer : Nat
  ordinal : Nat
  event : Nat
  occurrence : Occurrence
  phase : Phase
  deriving Repr, DecidableEq

def CapturePoint.supported (rows : Rows) (point : CapturePoint) : Prop :=
  (point.event, point.occurrence) ∈ rows

def CapturePoint.relocate (insertion : Insertion) (point : CapturePoint) : CapturePoint :=
  { point with event := insertion.relocate point.event }

theorem accepted_or_committed_capture_keeps_exact_identity_and_payload
    (insertion : Insertion) (oldRows newRows : Rows)
    (checked : preservesRows insertion oldRows newRows = true) (point : CapturePoint)
    (old : point.supported oldRows) :
    atRow newRows (point.relocate insertion).event = some point.occurrence ∧
    (point.relocate insertion).producer = point.producer ∧
    (point.relocate insertion).ordinal = point.ordinal ∧
    (point.relocate insertion).occurrence = point.occurrence ∧
    (point.relocate insertion).phase = point.phase := by
  exact ⟨checked_graft_preserves_every_previous_selected_row
    insertion oldRows newRows checked point.event point.occurrence old, rfl, rfl, rfl, rfl⟩

/-- No prior actor completion can be inferred from the dormant layout's
    nonzero slot count. This reuses the actual normalized-action credit rule. -/
theorem dormant_padding_never_supplies_a_completion_anchor
    (scope : Instance) (origin : Nat) (body : Source) (choices : Choices)
    (actor : Nat) (committed : ActionId → Bool) :
    selectedRows choices (.dormant scope origin body) 0 = [] ∧
      ¬ visitCredit [] actor committed := by
  exact ⟨rfl, zero_never_supplies_completed_visit_credit actor committed⟩

/-- The new visit is derived from the exact original body and invocation.
    This certificate does not itself authorize the insertion cut: the actual
    entry-owner/transfer-cut certificate and the ordinary source-word checks
    remain additional required premises. -/
structure FreshVisit (nullable : Address → Bool) (original : Source)
    (choices : Choices) (oldTree : Padded) where
  bound : DormantBinding nullable original choices oldTree
  freshBody : Padded
  bodyDerived : Derives nullable bound.dormant.body
    (2 :: bound.dormant.scope.site)
    (⟨bound.dormant.scope.site, 0⟩ :: bound.dormant.scope.enclosing)
    bound.dormant.origin freshBody
  freshCanonical : freshBody.Canonical choices
  realOccurrence : (freshBody.erase choices).occurrences ≠ []
  noOldIdentity : ∀ identity ∈ (freshBody.erase choices).identities,
    identity ∉ (oldTree.erase choices).identities

theorem fresh_first_visit_preserves_exact_original_message_origins
    {nullable : Address → Bool} {original : Source} {choices : Choices} {oldTree : Padded}
    (fresh : FreshVisit nullable original choices oldTree)
    (occurrence : Occurrence) (present : occurrence ∈ (fresh.freshBody.erase choices).occurrences) :
    (occurrence.origin, occurrence.message) ∈
      fresh.bound.dormant.body.messageEntries fresh.bound.dormant.origin :=
  derived_selected_messages_have_exact_original_origins fresh.bodyDerived choices occurrence present

theorem fresh_first_visit_cannot_reactivate_an_old_selected_identity
    {nullable : Address → Bool} {original : Source} {choices : Choices} {oldTree : Padded}
    (fresh : FreshVisit nullable original choices oldTree)
    (occurrence : Occurrence) (present : occurrence ∈ (fresh.freshBody.erase choices).occurrences) :
    occurrence.identity ∉ (oldTree.erase choices).identities :=
  fresh.noOldIdentity occurrence.identity (List.mem_map.mpr ⟨occurrence, present, rfl⟩)

/-- Caller storage is derived from the existing finite proof, one fresh
    original-body derivation, and the rebuilt path. It does not assume a
    completed visit, synthesize a frame, or impose a maximum visit count. -/
def candidateStepBudget (oldSteps sourceNodes bodySteps : Nat) : Nat :=
  2 * oldSteps + sourceNodes + bodySteps + 1

theorem finite_fresh_graft_builder_fits_its_structural_budget
    {Step : Type} (old body rebuilt : List Step) (sourceNodes bodyLimit : Nat)
    (bodyBound : body.length ≤ bodyLimit)
    (spineBound : rebuilt.length ≤ old.length + sourceNodes + 1) :
    (old ++ body ++ rebuilt).length ≤ candidateStepBudget old.length sourceNodes bodyLimit := by
  simp only [List.length_append, candidateStepBudget]
  omega

inductive Placement where
  | after | before | alongside
  deriving Repr, DecidableEq

def placements : List Placement := [.after, .before, .alongside]

/-- The scanner tries every positive-layout focus pair for every checked
    dormant context. Ordinary structural/source-entry checks reject invalid
    candidates. This is a finite superset, not a solver-pruning rule. -/
def candidateCursors (contexts layoutSlots : Nat) : List (Nat × Placement × Nat × Nat) :=
  (List.range contexts).flatMap fun invocation =>
    placements.flatMap fun placement =>
      (List.range (layoutSlots + 1)).flatMap fun first =>
        (List.range (layoutSlots + 1)).map fun last => (invocation, placement, first, last)

theorem every_bounded_first_entry_cursor_is_enumerated
    (contexts layoutSlots invocation first last : Nat) (placement : Placement)
    (contextAt : invocation < contexts) (firstAt : first ≤ layoutSlots) (lastAt : last ≤ layoutSlots) :
    (invocation, placement, first, last) ∈ candidateCursors contexts layoutSlots := by
  apply List.mem_flatMap.mpr
  refine ⟨invocation, List.mem_range.mpr contextAt, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨placement, ?_, ?_⟩
  · cases placement <;> simp [placements]
  · apply List.mem_flatMap.mpr
    refine ⟨first, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨last, List.mem_range.mpr (by omega), rfl⟩

private theorem flat_map_has_constant_finite_width
    {α β : Type} (items : List α) (expand : α → List β) (width : Nat)
    (fixed : ∀ item ∈ items, (expand item).length = width) :
    (items.flatMap expand).length = items.length * width := by
  induction items with
  | nil => simp
  | cons item rest ih =>
      have head := fixed item List.mem_cons_self
      have tail : ∀ value ∈ rest, (expand value).length = width :=
        fun value present => fixed value (List.mem_cons_of_mem _ present)
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        head, ih tail, Nat.succ_mul]
      exact Nat.add_comm _ _

theorem first_entry_cursor_search_is_finite_with_explicit_bound
    (contexts layoutSlots : Nat) :
    (candidateCursors contexts layoutSlots).length =
      contexts * (3 * ((layoutSlots + 1) * (layoutSlots + 1))) := by
  have focusWidth (invocation : Nat) (placement : Placement) :
      ((List.range (layoutSlots + 1)).flatMap fun first =>
        (List.range (layoutSlots + 1)).map fun last =>
          (invocation, placement, first, last)).length =
        (layoutSlots + 1) * (layoutSlots + 1) := by
    have width := flat_map_has_constant_finite_width
      (List.range (layoutSlots + 1))
      (fun first => (List.range (layoutSlots + 1)).map fun last =>
        (invocation, placement, first, last)) (layoutSlots + 1)
      (by intro first present; simp)
    simpa using width
  have placementWidth (invocation : Nat) :
      (placements.flatMap fun placement =>
        (List.range (layoutSlots + 1)).flatMap fun first =>
          (List.range (layoutSlots + 1)).map fun last =>
            (invocation, placement, first, last)).length =
        3 * ((layoutSlots + 1) * (layoutSlots + 1)) := by
    have width := flat_map_has_constant_finite_width placements _
      ((layoutSlots + 1) * (layoutSlots + 1)) (fun placement _ => focusWidth invocation placement)
    simpa only [placements, List.length_cons, List.length_nil] using width
  have total := flat_map_has_constant_finite_width (List.range contexts) _
    (3 * ((layoutSlots + 1) * (layoutSlots + 1))) (fun invocation _ => placementWidth invocation)
  simpa only [candidateCursors, List.length_range] using total

#print axioms insertion_has_an_exact_left_inverse
#print axioms insertion_never_aliases_old_occurrence_positions
#print axioms fresh_gap_has_no_previous_occurrence
#print axioms checked_graft_preserves_every_previous_selected_row
#print axioms accepted_or_committed_capture_keeps_exact_identity_and_payload
#print axioms dormant_padding_never_supplies_a_completion_anchor
#print axioms fresh_first_visit_preserves_exact_original_message_origins
#print axioms fresh_first_visit_cannot_reactivate_an_old_selected_identity
#print axioms finite_fresh_graft_builder_fits_its_structural_budget
#print axioms every_bounded_first_entry_cursor_is_enumerated
#print axioms first_entry_cursor_search_is_finite_with_explicit_bound

end Hibana.NullableExpansionGraft
