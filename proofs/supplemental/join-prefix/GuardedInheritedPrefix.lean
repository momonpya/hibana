import Std

set_option autoImplicit false

namespace GuardedInheritedPrefix

/- The additional compiler case is deliberately separate from the previously
   proved identical-guard and two-unconditional-guard cases. The inherited
   range is unconditional; the joined range is guarded by an existing route
   arm. We preserve that arm and prove equivalence only in its selected
   context. We do not claim unconditional-prefix coverage when it is false. -/
inductive Guard where
  | unconditional
  | sharedRoute
  | routeArm (scope : Nat) (arm : Bool)
  deriving DecidableEq, Repr

structure Candidate where
  marker : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Within (candidate : Candidate) (row : Nat) : Prop :=
  candidate.first ≤ row ∧ row < candidate.last

def Enabled (selected : Nat → Option Bool) : Guard → Prop
  | .unconditional => True
  | .sharedRoute => False
  | .routeArm scope arm => selected scope = some arm

def IsRouteArm : Guard → Bool
  | .routeArm _ _ => true
  | _ => false

def Mergeable (guards : Nat → Guard) (input body : Candidate) : Prop :=
  input.last = body.first ∧ guards input.marker = .unconditional ∧
    IsRouteArm (guards body.marker) = true

instance (guards : Nat → Guard) (input body : Candidate) :
    Decidable (Mergeable guards input body) :=
  inferInstanceAs (Decidable (input.last = body.first ∧
    guards input.marker = .unconditional ∧ IsRouteArm (guards body.marker) = true))

def repair (guards : Nat → Guard) (input body : Candidate) : Candidate :=
  if Mergeable guards input body then { body with first := input.first } else body

def Satisfied (guards : Nat → Guard) (selected : Nat → Option Bool)
    (active done : Nat → Prop) (candidate : Candidate) : Prop :=
  Enabled selected (guards candidate.marker) →
    ∀ row, Within candidate row → active row → done row

theorem keeps_marker (guards : Nat → Guard) (input body : Candidate) :
    (repair guards input body).marker = body.marker := by
  unfold repair
  split <;> rfl

theorem keeps_end (guards : Nat → Guard) (input body : Candidate) :
    (repair guards input body).last = body.last := by
  unfold repair
  split <;> rfl

theorem keeps_the_exact_existing_route_guard
    (guards : Nat → Guard) (input body : Candidate) :
    guards (repair guards input body).marker = guards body.marker := by
  rw [keeps_marker]

theorem rows_are_exactly_the_two_original_ranges
    (guards : Nat → Guard) (input body : Candidate)
    (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last) (row : Nat) :
    Within (repair guards input body) row ↔ Within input row ∨ Within body row := by
  have adjacent := allowed.1
  simp only [repair, if_pos allowed, Within]
  omega

theorem selected_arm_requires_exactly_input_and_body
    (guards : Nat → Guard) (input body : Candidate)
    (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Option Bool) (active done : Nat → Prop)
    (selectedBody : Enabled selected (guards body.marker)) :
    Satisfied guards selected active done (repair guards input body) ↔
      Satisfied guards selected active done input ∧
      Satisfied guards selected active done body := by
  constructor
  · intro admitted
    constructor
    · intro _ row inInput activeRow
      apply admitted (by simpa [keeps_marker] using selectedBody) row
      · exact (rows_are_exactly_the_two_original_ranges guards input body allowed
          inputNonempty bodyNonempty row).mpr (Or.inl inInput)
      · exact activeRow
    · intro enabled row inBody activeRow
      apply admitted (by simpa [keeps_marker] using enabled) row
      · exact (rows_are_exactly_the_two_original_ranges guards input body allowed
          inputNonempty bodyNonempty row).mpr (Or.inr inBody)
      · exact activeRow
  · rintro ⟨prefixDone, bodyDone⟩ enabled row inMerged activeRow
    rcases (rows_are_exactly_the_two_original_ranges guards input body allowed
      inputNonempty bodyNonempty row).mp inMerged with inInput | inBody
    · exact prefixDone (by rw [allowed.2.1]; trivial) row inInput activeRow
    · exact bodyDone (by simpa [keeps_marker] using enabled) row inBody activeRow

theorem an_unselected_join_adds_no_obligation
    (guards : Nat → Guard) (input body : Candidate)
    (selected : Nat → Option Bool) (active done : Nat → Prop)
    (notSelected : ¬ Enabled selected (guards body.marker)) :
    Satisfied guards selected active done (repair guards input body) := by
  intro enabled
  exact False.elim (notSelected (by simpa [keeps_marker] using enabled))

theorem no_previous_join_obligation_is_removed
    (guards : Nat → Guard) (input body : Candidate)
    (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Option Bool) (active done : Nat → Prop)
    (admitted : Satisfied guards selected active done (repair guards input body)) :
    Satisfied guards selected active done body := by
  intro enabled row inBody activeRow
  apply admitted (by simpa [keeps_marker] using enabled) row
  · exact (rows_are_exactly_the_two_original_ranges guards input body allowed
      inputNonempty bodyNonempty row).mpr (Or.inr inBody)
  · exact activeRow

/- An exterior join/sibling keeps its separately saved input. This statement
   holds for arm=true, arm=false, and an unresolved route alike. -/
theorem retaining_the_saved_input_is_exact_in_every_context
    (guards : Nat → Guard) (input body : Candidate)
    (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Option Bool) (active done : Nat → Prop) :
    (Satisfied guards selected active done input ∧
      Satisfied guards selected active done (repair guards input body)) ↔
    (Satisfied guards selected active done input ∧
      Satisfied guards selected active done body) := by
  constructor
  · rintro ⟨saved, joined⟩
    exact ⟨saved, no_previous_join_obligation_is_removed guards input body allowed
      inputNonempty bodyNonempty selected active done joined⟩
  · rintro ⟨saved, joined⟩
    refine ⟨saved, ?_⟩
    intro enabled row inMerged activeRow
    rcases (rows_are_exactly_the_two_original_ranges guards input body allowed
      inputNonempty bodyNonempty row).mp inMerged with inInput | inBody
    · exact saved (by rw [allowed.2.1]; trivial) row inInput activeRow
    · exact joined (by simpa [keeps_marker] using enabled) row inBody activeRow

theorem an_independent_sibling_outside_both_ranges_is_not_added
    (guards : Nat → Guard) (input body : Candidate)
    (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last) (sibling : Nat)
    (outsideInput : ¬ Within input sibling) (outsideBody : ¬ Within body sibling) :
    ¬ Within (repair guards input body) sibling := by
  intro included
  rcases (rows_are_exactly_the_two_original_ranges guards input body allowed
    inputNonempty bodyNonempty sibling).mp included with inInput | inBody
  · exact outsideInput inInput
  · exact outsideBody inBody

theorem a_gap_is_not_bridged (guards : Nat → Guard) (input body : Candidate)
    (gap : input.last ≠ body.first) : repair guards input body = body := by
  have rejected : ¬ Mergeable guards input body := fun allowed => gap allowed.1
  simp only [repair, if_neg rejected]

theorem a_conditional_input_is_not_widened_by_this_rule
    (guards : Nat → Guard) (input body : Candidate)
    (conditional : guards input.marker ≠ .unconditional) :
    repair guards input body = body := by
  have rejected : ¬ Mergeable guards input body := fun allowed => conditional allowed.2.1
  simp only [repair, if_neg rejected]

theorem shared_route_is_not_widened_by_this_rule
    (guards : Nat → Guard) (input body : Candidate)
    (shared : guards body.marker = .sharedRoute) :
    repair guards input body = body := by
  have rejected : ¬ Mergeable guards input body := by
    intro allowed
    have arm := allowed.2.2
    simp [shared, IsRouteArm] at arm
  simp only [repair, if_neg rejected]

/- CandidateKey::later compares only end and marker. Widening first cannot
   displace a sibling/exterior winner or change any route identity. -/
def Wins (current candidate : Candidate) : Prop :=
  current.last < candidate.last ∨
    (current.last = candidate.last ∧ candidate.marker < current.marker)

theorem the_widened_candidate_has_identical_priority
    (guards : Nat → Guard) (input body other : Candidate) :
    (Wins other (repair guards input body) ↔ Wins other body) ∧
    (Wins (repair guards input body) other ↔ Wins body other) := by
  simp only [Wins, keeps_end, keeps_marker, and_self]

structure SavedComposition where
  input : Candidate
  current : Candidate
  outerFloor : Nat
  context : Nat
  deriving DecidableEq, Repr

def joined (guards : Nat → Guard) (state : SavedComposition) : SavedComposition :=
  { state with current := repair guards state.input state.current }

theorem sibling_restore_keeps_the_original_input
    (guards : Nat → Guard) (state : SavedComposition) :
    (joined guards state).input = state.input ∧
    (joined guards state).outerFloor = state.outerFloor ∧
    (joined guards state).context = state.context := by
  exact ⟨rfl, rfl, rfl⟩

def witnessInput : Candidate := ⟨0, 0, 3⟩
def witnessBody : Candidate := ⟨48, 3, 31⟩
def witnessGuards (marker : Nat) : Guard :=
  if marker = 0 then .unconditional else .routeArm 16 false
def witnessSelected (_ : Nat) : Option Bool := some false
def witnessUnselected (_ : Nat) : Option Bool := some true
def witnessActive (row : Nat) : Prop := row = 2

theorem old_selected_body_loses_the_mandatory_bootstrap :
    Satisfied witnessGuards witnessSelected witnessActive (fun _ => False)
      witnessBody := by
  intro _ row inside active
  simp only [Within, witnessBody, witnessActive] at inside active
  omega

theorem new_selected_body_requires_the_mandatory_bootstrap :
    ¬ Satisfied witnessGuards witnessSelected witnessActive (fun _ => False)
      (repair witnessGuards witnessInput witnessBody) := by
  intro admitted
  have inside : Within (repair witnessGuards witnessInput witnessBody) 2 := by
    change 0 ≤ 2 ∧ 2 < 31
    omega
  have enabled : Enabled witnessSelected
      (witnessGuards (repair witnessGuards witnessInput witnessBody).marker) := by
    change some false = some false
    rfl
  exact admitted enabled 2 inside rfl

theorem unselected_body_does_not_falsely_claim_unconditional_prefix_coverage :
    Satisfied witnessGuards witnessUnselected witnessActive (fun _ => False)
      (repair witnessGuards witnessInput witnessBody) ∧
    ¬ Satisfied witnessGuards witnessUnselected witnessActive (fun _ => False)
      witnessInput := by
  constructor
  · apply an_unselected_join_adds_no_obligation
    change ¬ (some true = some false)
    decide
  · intro admitted
    exact admitted trivial 2 (by change 0 ≤ 2 ∧ 2 < 3; omega) rfl

#print axioms selected_arm_requires_exactly_input_and_body
#print axioms an_unselected_join_adds_no_obligation
#print axioms no_previous_join_obligation_is_removed
#print axioms retaining_the_saved_input_is_exact_in_every_context
#print axioms an_independent_sibling_outside_both_ranges_is_not_added
#print axioms a_gap_is_not_bridged
#print axioms a_conditional_input_is_not_widened_by_this_rule
#print axioms shared_route_is_not_widened_by_this_rule
#print axioms the_widened_candidate_has_identical_priority
#print axioms sibling_restore_keeps_the_original_input
#print axioms new_selected_body_requires_the_mandatory_bootstrap
#print axioms unselected_body_does_not_falsely_claim_unconditional_prefix_coverage

end GuardedInheritedPrefix
