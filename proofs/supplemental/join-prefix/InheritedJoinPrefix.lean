import Std

set_option autoImplicit false

namespace InheritedJoinPrefix

/- Compiler-only candidates. Marker identity determines the exact existing
   source scope and its existing conflict guard; no runtime state is added. -/
structure Candidate where
  marker : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Within (candidate : Candidate) (row : Nat) : Prop :=
  candidate.first ≤ row ∧ row < candidate.last

def AdjacentSameScope (input body : Candidate) : Prop :=
  input.marker = body.marker ∧ input.last = body.first

instance (input body : Candidate) : Decidable (AdjacentSameScope input body) :=
  inferInstanceAs (Decidable (input.marker = body.marker ∧ input.last = body.first))

def repair (input body : Candidate) : Candidate :=
  if AdjacentSameScope input body then
    { body with first := input.first }
  else body

def Satisfied (selected : Nat → Prop) (active done : Nat → Prop)
    (candidate : Candidate) : Prop :=
  selected candidate.marker →
    ∀ row, Within candidate row → active row → done row

theorem repair_preserves_the_original_guard (input body : Candidate) :
    (repair input body).marker = body.marker := by
  unfold repair
  split <;> rfl

theorem repair_preserves_the_original_end (input body : Candidate) :
    (repair input body).last = body.last := by
  unfold repair
  split <;> rfl

theorem merged_rows_are_exactly_prefix_or_body (input body : Candidate)
    (adjacent : AdjacentSameScope input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last) (row : Nat) :
    Within (repair input body) row ↔ Within input row ∨ Within body row := by
  have boundary := adjacent.2
  simp only [repair, if_pos adjacent, Within]
  omega

theorem merged_guard_is_exact_conjunction (input body : Candidate)
    (adjacent : AdjacentSameScope input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Prop) (active done : Nat → Prop) :
    Satisfied selected active done (repair input body) ↔
      Satisfied selected active done input ∧ Satisfied selected active done body := by
  have sameMarker := adjacent.1
  have repairedMarker := repair_preserves_the_original_guard input body
  constructor
  · intro admitted
    constructor
    · intro selectedInput row inInput activeRow
      apply admitted (by simpa [repairedMarker, sameMarker] using selectedInput) row
      · exact (merged_rows_are_exactly_prefix_or_body input body adjacent
          inputNonempty bodyNonempty row).mpr (Or.inl inInput)
      · exact activeRow
    · intro selectedBody row inBody activeRow
      apply admitted (by simpa [repairedMarker] using selectedBody) row
      · exact (merged_rows_are_exactly_prefix_or_body input body adjacent
          inputNonempty bodyNonempty row).mpr (Or.inr inBody)
      · exact activeRow
  · rintro ⟨prefixDone, bodyDone⟩ selectedRepaired row inMerged activeRow
    rcases (merged_rows_are_exactly_prefix_or_body input body adjacent
      inputNonempty bodyNonempty row).mp inMerged with inInput | inBody
    · exact prefixDone (by simpa [repairedMarker, sameMarker] using selectedRepaired)
        row inInput activeRow
    · exact bodyDone (by simpa [repairedMarker] using selectedRepaired)
        row inBody activeRow

theorem no_parallel_sibling_row_is_added (input body : Candidate)
    (adjacent : AdjacentSameScope input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last) (sibling : Nat)
    (outsideInput : ¬ Within input sibling) (outsideBody : ¬ Within body sibling) :
    ¬ Within (repair input body) sibling := by
  intro included
  rcases (merged_rows_are_exactly_prefix_or_body input body adjacent
    inputNonempty bodyNonempty sibling).mp included with old | joined
  · exact outsideInput old
  · exact outsideBody joined

theorem a_gap_is_never_bridged (input body : Candidate)
    (gap : input.last ≠ body.first) : repair input body = body := by
  have noJoin : ¬ AdjacentSameScope input body := fun h => gap h.2
  simp only [repair, if_neg noJoin]

theorem an_outer_sibling_marker_is_never_rebound (input body : Candidate)
    (different : input.marker ≠ body.marker) : repair input body = body := by
  have noJoin : ¬ AdjacentSameScope input body := fun h => different h.1
  simp only [repair, if_neg noJoin]

theorem saved_prefix_survives_a_locally_empty_join (input body : Candidate)
    (adjacent : AdjacentSameScope input body)
    (inputNonempty : input.first < input.last)
    (bodyNonempty : body.first < body.last)
    (selected : Nat → Prop) (active done : Nat → Prop)
    (admitted : Satisfied selected active done (repair input body)) :
    Satisfied selected active done input := by
  exact ((merged_guard_is_exact_conjunction input body adjacent inputNonempty
    bodyNonempty selected active done).mp admitted).1

/- The original bug is a concrete counterexample, not a premise of the proof.
   Row0 is mandatory; row1 is the optional local body and is absent. -/
def oldInput : Candidate := ⟨7, 0, 1⟩
def oldBody : Candidate := ⟨7, 1, 2⟩
def activeRow (row : Nat) : Prop := row = 0

theorem old_body_only_guard_admits_without_bootstrap :
    Satisfied (fun _ => True) activeRow (fun _ => False) oldBody := by
  intro selected row inside active
  simp only [Within, oldBody, activeRow] at inside active
  omega

theorem repaired_guard_rejects_the_missing_bootstrap :
    ¬ Satisfied (fun _ => True) activeRow (fun _ => False) (repair oldInput oldBody) := by
  intro admitted
  have inside : Within (repair oldInput oldBody) 0 := by
    simp [Within, repair, AdjacentSameScope, oldInput, oldBody]
  exact admitted trivial 0 inside rfl

#print axioms merged_rows_are_exactly_prefix_or_body
#print axioms merged_guard_is_exact_conjunction
#print axioms no_parallel_sibling_row_is_added
#print axioms a_gap_is_never_bridged
#print axioms an_outer_sibling_marker_is_never_rebound
#print axioms saved_prefix_survives_a_locally_empty_join
#print axioms old_body_only_guard_admits_without_bootstrap
#print axioms repaired_guard_rejects_the_missing_bootstrap

end InheritedJoinPrefix
