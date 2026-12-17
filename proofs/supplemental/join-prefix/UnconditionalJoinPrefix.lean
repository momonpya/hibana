import Std

set_option autoImplicit false

namespace UnconditionalJoinPrefix

/- Existing dependency guards. The source scope's identity is retained as
   metadata; admission evaluates its compiled conflict and its local row set.
   No row activity, ownership decision, or repetition state is changed. -/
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

def Mergeable (guards : Nat → Guard) (input body : Candidate) : Prop :=
  input.last = body.first ∧
    (input.marker = body.marker ∨
      (guards input.marker = .unconditional ∧ guards body.marker = .unconditional))

instance (guards : Nat → Guard) (input body : Candidate) :
    Decidable (Mergeable guards input body) :=
  inferInstanceAs (Decidable (input.last = body.first ∧
    (input.marker = body.marker ∨
      (guards input.marker = .unconditional ∧ guards body.marker = .unconditional))))

def repair (guards : Nat → Guard) (input body : Candidate) : Candidate :=
  if Mergeable guards input body then { body with first := input.first } else body

def Satisfied (guards : Nat → Guard) (selected : Nat → Option Bool)
    (active done : Nat → Prop) (candidate : Candidate) : Prop :=
  Enabled selected (guards candidate.marker) →
    ∀ row, Within candidate row → active row → done row

theorem repair_keeps_the_join_marker (guards : Nat → Guard) (input body : Candidate) :
    (repair guards input body).marker = body.marker := by
  unfold repair
  split <;> rfl

theorem repair_keeps_the_join_end (guards : Nat → Guard) (input body : Candidate) :
    (repair guards input body).last = body.last := by
  unfold repair
  split <;> rfl

theorem admitted_merge_has_identical_conflicts (guards : Nat → Guard)
    (input body : Candidate) (allowed : Mergeable guards input body) :
    guards input.marker = guards body.marker := by
  rcases allowed.2 with sameMarker | bothUnconditional
  · exact congrArg guards sameMarker
  · exact bothUnconditional.1.trans bothUnconditional.2.symm

theorem merged_rows_are_exactly_the_two_original_ranges (guards : Nat → Guard)
    (input body : Candidate) (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last) (row : Nat) :
    Within (repair guards input body) row ↔ Within input row ∨ Within body row := by
  have adjacent := allowed.1
  simp only [repair, if_pos allowed, Within]
  omega

theorem merged_admission_is_exactly_both_original_obligations (guards : Nat → Guard)
    (input body : Candidate) (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Option Bool) (active done : Nat → Prop) :
    Satisfied guards selected active done (repair guards input body) ↔
      Satisfied guards selected active done input ∧ Satisfied guards selected active done body := by
  have sameGuard := admitted_merge_has_identical_conflicts guards input body allowed
  have sameMarker := repair_keeps_the_join_marker guards input body
  constructor
  · intro admitted
    constructor
    · intro enabledInput row inInput activeRow
      apply admitted (by simpa [sameMarker, sameGuard] using enabledInput) row
      · exact (merged_rows_are_exactly_the_two_original_ranges guards input body allowed
          inputNonempty bodyNonempty row).mpr (Or.inl inInput)
      · exact activeRow
    · intro enabledBody row inBody activeRow
      apply admitted (by simpa [sameMarker] using enabledBody) row
      · exact (merged_rows_are_exactly_the_two_original_ranges guards input body allowed
          inputNonempty bodyNonempty row).mpr (Or.inr inBody)
      · exact activeRow
  · rintro ⟨prefixDone, bodyDone⟩ enabled row inMerged activeRow
    rcases (merged_rows_are_exactly_the_two_original_ranges guards input body allowed
      inputNonempty bodyNonempty row).mp inMerged with inInput | inBody
    · exact prefixDone (by simpa [sameMarker, sameGuard] using enabled) row inInput activeRow
    · exact bodyDone (by simpa [sameMarker] using enabled) row inBody activeRow

/- Repetition/ownership activity is left arbitrary at every invocation. The
   transformation changes no per-row selected/live/completed fact. -/
theorem equivalence_holds_for_every_visit_state (guards : Nat → Guard)
    (input body : Candidate) (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Nat → Option Bool) (active done : Nat → Nat → Prop) :
    ∀ visit, Satisfied guards (selected visit) (active visit) (done visit)
        (repair guards input body) ↔
      Satisfied guards (selected visit) (active visit) (done visit) input ∧
      Satisfied guards (selected visit) (active visit) (done visit) body := by
  intro visit
  exact merged_admission_is_exactly_both_original_obligations guards input body allowed
    inputNonempty bodyNonempty (selected visit) (active visit) (done visit)

theorem an_independent_sibling_outside_both_ranges_is_never_added
    (guards : Nat → Guard) (input body : Candidate) (allowed : Mergeable guards input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last) (sibling : Nat)
    (outsideInput : ¬ Within input sibling) (outsideBody : ¬ Within body sibling) :
    ¬ Within (repair guards input body) sibling := by
  intro included
  rcases (merged_rows_are_exactly_the_two_original_ranges guards input body allowed
    inputNonempty bodyNonempty sibling).mp included with inInput | joined
  · exact outsideInput inInput
  · exact outsideBody joined

theorem a_gap_keeps_the_original_join (guards : Nat → Guard) (input body : Candidate)
    (gap : input.last ≠ body.first) : repair guards input body = body := by
  have rejected : ¬ Mergeable guards input body := fun h => gap h.1
  simp only [repair, if_neg rejected]

theorem different_markers_without_two_unconditional_guards_are_unchanged
    (guards : Nat → Guard) (input body : Candidate)
    (different : input.marker ≠ body.marker)
    (notBothUnconditional : ¬ (guards input.marker = .unconditional ∧
      guards body.marker = .unconditional)) : repair guards input body = body := by
  have rejected : ¬ Mergeable guards input body := by
    rintro ⟨adjacent, same | both⟩
    · exact different same
    · exact notBothUnconditional both
  simp only [repair, if_neg rejected]

theorem even_equal_conditional_guards_do_not_enable_the_new_rule
    (guards : Nat → Guard) (input body : Candidate)
    (different : input.marker ≠ body.marker)
    (conditional : guards input.marker ≠ .unconditional) :
    repair guards input body = body := by
  apply different_markers_without_two_unconditional_guards_are_unchanged guards input body different
  intro both
  exact conditional both.1

theorem the_original_same_marker_rule_is_retained (guards : Nat → Guard)
    (input body : Candidate) (same : input.marker = body.marker)
    (adjacent : input.last = body.first) :
    repair guards input body = { body with first := input.first } := by
  have allowed : Mergeable guards input body := ⟨adjacent, Or.inl same⟩
  simp only [repair, if_pos allowed]

theorem an_unconditional_join_retains_the_saved_prefix
    (guards : Nat → Guard) (input body : Candidate)
    (adjacent : input.last = body.first)
    (inputGuard : guards input.marker = .unconditional)
    (bodyGuard : guards body.marker = .unconditional)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Option Bool) (active done : Nat → Prop)
    (admitted : Satisfied guards selected active done (repair guards input body)) :
    Satisfied guards selected active done input := by
  have allowed : Mergeable guards input body := ⟨adjacent, Or.inr ⟨inputGuard, bodyGuard⟩⟩
  exact ((merged_admission_is_exactly_both_original_obligations guards input body allowed
    inputNonempty bodyNonempty selected active done).mp admitted).1

/- Exact generic shape of the second witness: a different marker, adjacent
   prefix[0,3), nullable body[3,31), and mandatory incomplete prefix row2. -/
def witnessInput : Candidate := ⟨0, 0, 3⟩
def witnessBody : Candidate := ⟨27, 3, 31⟩
def witnessGuards (_ : Nat) : Guard := .unconditional
def witnessActive (row : Nat) : Prop := row = 2

theorem the_original_body_only_join_loses_the_bootstrap :
    Satisfied witnessGuards (fun _ => none) witnessActive (fun _ => False) witnessBody := by
  intro enabled row inside active
  simp only [Within, witnessBody, witnessActive] at inside active
  omega

theorem the_repaired_join_requires_the_missing_bootstrap :
    ¬ Satisfied witnessGuards (fun _ => none) witnessActive (fun _ => False)
      (repair witnessGuards witnessInput witnessBody) := by
  intro admitted
  have inside : Within (repair witnessGuards witnessInput witnessBody) 2 := by
    change 0 ≤ 2 ∧ 2 < 31
    omega
  exact admitted trivial 2 inside rfl

#print axioms repair_keeps_the_join_marker
#print axioms admitted_merge_has_identical_conflicts
#print axioms merged_admission_is_exactly_both_original_obligations
#print axioms equivalence_holds_for_every_visit_state
#print axioms an_independent_sibling_outside_both_ranges_is_never_added
#print axioms a_gap_keeps_the_original_join
#print axioms different_markers_without_two_unconditional_guards_are_unchanged
#print axioms even_equal_conditional_guards_do_not_enable_the_new_rule
#print axioms the_repaired_join_requires_the_missing_bootstrap

end UnconditionalJoinPrefix
