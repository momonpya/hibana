import Hibana.CoownedControllerHeads

namespace Hibana.CoownedController
open EndpointDelegation

/-- The source grammar's minimal occurrences, retaining nested parallel and
alternative heads. This does not include a sequential suffix. -/
def headIndex : Source → Nat → Bool
  | .send _, event => event == 0
  | .seq left _, event => event < left.eventCount && headIndex left event
  | .par left right, event | .route _ left right, event =>
      if event < left.eventCount then headIndex left event
      else headIndex right (event - left.eventCount)
  | .roll body, event => headIndex body event

private theorem head_index_inside (source : Source) (event : Nat)
    (head : headIndex source event = true) : event < source.eventCount := by
  induction source generalizing event with
  | send _ => simpa [headIndex, Source.eventCount] using head
  | seq left right _ _ =>
      have lower : event < left.eventCount := (Bool.and_eq_true_iff.mp head).1 |> of_decide_eq_true
      simp only [Source.eventCount]
      omega
  | par left right ihLeft ihRight | route _ left right ihLeft ihRight =>
      simp only [headIndex] at head
      split at head
      next leftSide => simp only [Source.eventCount]; omega
      next rightSide =>
        have inside := ihRight _ head
        simp only [Source.eventCount]
        omega
  | roll body ih => exact ih _ head

private theorem no_head_outside (source : Source) (start target : Nat)
    (outside : target < start ∨ start + source.eventCount ≤ target) :
    ((firstHeads source start).any fun head => head.event == target) = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨head, member, same⟩ := List.any_eq_true.mp found
  have interval := derived_head_is_inside_its_source_interval member
  have equal : head.event = target := beq_iff_eq.mp same
  rcases outside with before | after
  · exact (Nat.not_lt_of_ge (equal ▸ interval.1)) before
  · exact (Nat.not_lt_of_ge after) (equal ▸ interval.2)

private theorem source_same_start_zero (start event : Nat) :
    start = start + event ↔ event = 0 := by
  constructor
  · intro same
    have added : start + 0 = start + event := (Nat.add_zero start).trans same
    exact (Nat.add_left_cancel added).symm
  · intro zero
    rw [zero, Nat.add_zero]

private theorem source_shift_before {start event first : Nat}
    (before : event < first) : start + event < start + first := by omega

private theorem source_shift_after {start event first : Nat}
    (after : ¬ event < first) : start + first ≤ start + event := by omega

private theorem source_shift_tail {start event first : Nat}
    (after : ¬ event < first) :
    start + event = start + first + (event - first) := by omega

theorem indexed_heads_are_the_structural_heads (source : Source) (start event : Nat) :
    ((firstHeads source start).any fun head => head.event == start + event) =
      headIndex source event := by
  induction source generalizing start event with
  | send _ =>
      apply Bool.eq_iff_iff.mpr
      simpa only [firstHeads, List.any_cons, List.any_nil, Bool.or_false, headIndex,
        beq_iff_eq] using source_same_start_zero start event
  | seq left right ihLeft _ =>
      simp only [firstHeads, headIndex]
      rw [ihLeft]
      by_cases inside : event < left.eventCount
      · simp [inside]
      · have noHead : headIndex left event = false := by
          apply Bool.eq_false_iff.mpr
          exact fun found => inside (head_index_inside left event found)
        simp [inside, noHead]
  | par left right ihLeft ihRight | route _ left right ihLeft ihRight =>
      simp only [firstHeads, List.any_append, headIndex]
      by_cases inside : event < left.eventCount
      · have outside := no_head_outside right (start + left.eventCount)
          (start + event) (Or.inl (source_shift_before inside))
        simp [inside, outside, ihLeft]
      · have outside := no_head_outside left start (start + event) (Or.inr (source_shift_after inside))
        have shifted := source_shift_tail (start := start) inside
        simp only [outside, Bool.false_or, inside, ↓reduceIte]
        rw [shifted, ihRight]
  | roll body ih => exact ih start event

private theorem source_tail_bound {event initial tail : Nat}
    (lower : initial ≤ event) (upper : event < initial + tail) :
    event - initial < tail := by omega

private theorem source_tail_earlier {previous event initial : Nat}
    (lower : initial ≤ previous) (before : previous < event) :
    previous - initial < event - initial := by omega

private theorem source_shifted_earlier {previous event initial : Nat}
    (lower : initial ≤ event) (before : previous < event - initial) :
    initial + previous < event := by omega

/-- This is the specification tested by the immutable source-order query.
The predecessor relation is the existing ownership-source relation. -/
theorem a_head_is_exactly_an_event_without_a_source_predecessor
    (source : Source) (event : Nat) (inside : event < source.eventCount) :
    headIndex source event = true ↔
      ∀ previous, previous < event → source.before previous event = false := by
  induction source generalizing event with
  | send _ =>
      have zero : event = 0 := by simpa [Source.eventCount] using inside
      subst event
      constructor
      · intro _ previous before
        exact False.elim (Nat.not_lt_zero _ before)
      · intro _
        rfl
  | seq left right ihLeft ihRight =>
      by_cases inLeft : event < left.eventCount
      · simp only [headIndex, inLeft, decide_true, Bool.true_and]
        rw [ihLeft event inLeft]
        constructor <;> intro known previous before
        · have prevLeft : previous < left.eventCount := Nat.lt_trans before inLeft
          simpa [Source.before, prevLeft, inLeft] using known previous before
        · have prevLeft : previous < left.eventCount := Nat.lt_trans before inLeft
          simpa [Source.before, prevLeft, inLeft] using known previous before
      · have positive := every_source_has_a_positive_event_count left
        have earlier : 0 < event := Nat.lt_of_lt_of_le positive (Nat.le_of_not_gt inLeft)
        have edge : (Source.seq left right).before 0 event = true := by
          simp [Source.before, positive, inLeft, Nat.le_of_not_gt inLeft,
            Nat.ne_of_gt positive]
        constructor
        · intro impossible
          simp [headIndex, inLeft] at impossible
        · intro absent
          have denied := absent 0 earlier
          exact False.elim (Bool.noConfusion (edge.symm.trans denied))
  | par left right ihLeft ihRight | route _ left right ihLeft ihRight =>
      by_cases inLeft : event < left.eventCount
      · simp only [headIndex, inLeft, ↓reduceIte]
        rw [ihLeft event inLeft]
        constructor <;> intro known previous before
        · have prevLeft : previous < left.eventCount := Nat.lt_trans before inLeft
          simpa [Source.before, prevLeft, inLeft] using known previous before
        · have prevLeft : previous < left.eventCount := Nat.lt_trans before inLeft
          simpa [Source.before, prevLeft, inLeft] using known previous before
      · have rightInside : event - left.eventCount < right.eventCount := by
          exact source_tail_bound (Nat.le_of_not_gt inLeft) inside
        simp only [headIndex, inLeft, ↓reduceIte]
        rw [ihRight _ rightInside]
        constructor
        · intro known previous before
          by_cases prevLeft : previous < left.eventCount
          · simp [Source.before, prevLeft, inLeft, Nat.not_le.mpr prevLeft]
          · have next := known (previous - left.eventCount)
              (source_tail_earlier (Nat.le_of_not_gt prevLeft) before)
            simpa [Source.before, prevLeft, inLeft, Nat.le_of_not_gt prevLeft,
              Nat.le_of_not_gt inLeft] using next
        · intro known previous before
          have next := known (left.eventCount + previous)
            (source_shifted_earlier (Nat.le_of_not_gt inLeft) before)
          have prevRight : ¬left.eventCount + previous < left.eventCount :=
            Nat.not_lt.mpr (Nat.le_add_right _ _)
          simpa [Source.before, prevRight, inLeft, Nat.le_of_not_gt inLeft] using next
  | roll body ih => exact ih event inside

/-- Every returned skip is required to exclude its entire skipped interval.
With that existing source-order contract, a bounded backwards traversal is
equivalent to checking every earlier occurrence. -/
def noPredecessor (cut : Nat → Option Nat) (lower : Nat) : Nat → Bool
  | 0 => true
  | remaining + 1 =>
      if remaining < lower then true else
      match cut remaining with
      | none => false
      | some next => if next ≤ remaining then noPredecessor cut lower next else false

theorem predecessor_skip_search_exact (cut : Nat → Option Nat) (precedes : Nat → Bool)
    (lower bound : Nat)
    (exactCut : ∀ previous, previous < bound →
      (cut previous = none ↔ precedes previous = true))
    (skip : ∀ previous next, previous < bound → cut previous = some next →
      next ≤ previous ∧ ∀ candidate, next ≤ candidate → candidate ≤ previous →
        precedes candidate = false) :
    noPredecessor cut lower bound = true ↔
      ∀ previous, lower ≤ previous → previous < bound → precedes previous = false := by
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      cases bound with
      | zero => simp [noPredecessor]
      | succ prior =>
          by_cases below : prior < lower
          · simp only [noPredecessor, below, ↓reduceIte, true_iff]
            intro candidate after before
            omega
          · simp only [noPredecessor, below, ↓reduceIte]
            cases cutAt : cut prior with
            | none =>
                have yes := (exactCut prior (by omega)).mp cutAt
                simp only [Bool.false_eq_true, false_iff]
                intro absent
                have no := absent prior (by omega) (by omega)
                simp [yes] at no
            | some next =>
                have skipped := skip prior next (by omega) cutAt
                simp only [skipped.1, ↓reduceIte]
                rw [ih next (by omega)
                  (fun p hp => exactCut p (by omega))
                  (fun p n hp found => skip p n (by omega) found)]
                constructor
                · intro earlier candidate after before
                  by_cases small : candidate < next
                  · exact earlier candidate after small
                  · exact skipped.2 candidate (by omega) (by omega)
                · intro all candidate after before
                  exact all candidate after (by omega)

#print axioms indexed_heads_are_the_structural_heads
#print axioms a_head_is_exactly_an_event_without_a_source_predecessor
#print axioms predecessor_skip_search_exact
end Hibana.CoownedController
