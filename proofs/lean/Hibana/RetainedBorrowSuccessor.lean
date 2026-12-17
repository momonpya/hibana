import Hibana.ActorCandidateAdmission

/-!
A parallel borrow performs no source operation. Its frontier may exclude a
sequential successor of a retained, completed enclosing roll, irrespective of
the successor's direction. The operation itself still uses the unchanged
candidate-readiness relation: old completion never pays an outgoing operation's
current prerequisites.

This proves the source-order distinction using the existing Source.before,
including arbitrary nesting in seq/par/route/roll contexts. The Rust binding of
retained bits and bounds needs cursor and real Endpoint regressions. This is
not a claim of whole-Rust refinement and adds no runtime progress state.
-/
namespace Hibana.RetainedBorrowSuccessor
open EndpointDelegation

theorem source_order_is_strict (source : Source) (before after : Nat)
    (ordered : source.before before after = true) : before < after := by
  induction source generalizing before after with
  | send message => simp [Source.before] at ordered
  | roll body ih => exact ih before after ordered
  | seq left right leftIH rightIH =>
      by_cases b : before < left.eventCount
      · by_cases a : after < left.eventCount
        · exact leftIH before after (by simpa [Source.before, b, a] using ordered)
        · omega
      · by_cases a : after < left.eventCount
        · simp [Source.before, b, a, Nat.not_le_of_lt a] at ordered
        · have less := rightIH (before - left.eventCount) (after - left.eventCount)
            (by simpa [Source.before, b, a, Nat.le_of_not_gt b, Nat.le_of_not_gt a] using ordered)
          omega
  | par left right leftIH rightIH | route resolver left right leftIH rightIH =>
      by_cases b : before < left.eventCount
      · by_cases a : after < left.eventCount
        · exact leftIH before after (by simpa [Source.before, b, a] using ordered)
        · simp [Source.before, b, a, Nat.not_le_of_lt b] at ordered
      · by_cases a : after < left.eventCount
        · simp [Source.before, b, a, Nat.not_le_of_lt a] at ordered
        · have less := rightIH (before - left.eventCount) (after - left.eventCount)
            (by simpa [Source.before, b, a, Nat.le_of_not_gt b, Nat.le_of_not_gt a] using ordered)
          omega

inductive Context where
  | hole
  | seqLeft (outer : Context) (right : Source)
  | seqRight (left : Source) (outer : Context)
  | parLeft (outer : Context) (right : Source)
  | parRight (left : Source) (outer : Context)
  | routeLeft (resolver : Option Nat) (outer : Context) (right : Source)
  | routeRight (resolver : Option Nat) (left : Source) (outer : Context)
  | roll (outer : Context)

def Context.plug : Context → Source → Source
  | .hole, body => body
  | .seqLeft outer right, body => .seq (outer.plug body) right
  | .seqRight left outer, body => .seq left (outer.plug body)
  | .parLeft outer right, body => .par (outer.plug body) right
  | .parRight left outer, body => .par left (outer.plug body)
  | .routeLeft resolver outer right, body => .route resolver (outer.plug body) right
  | .routeRight resolver left outer, body => .route resolver left (outer.plug body)
  | .roll outer, body => .roll (outer.plug body)

def Context.offset : Context → Nat
  | .hole => 0
  | .seqLeft outer _ | .parLeft outer _ | .routeLeft _ outer _ | .roll outer => outer.offset
  | .seqRight left outer | .parRight left outer | .routeRight _ left outer =>
      left.eventCount + outer.offset

theorem context_contains_body (outer : Context) (body : Source) :
    outer.offset + body.eventCount ≤ (outer.plug body).eventCount := by
  induction outer with
  | hole => simp [Context.offset, Context.plug]
  | seqLeft outer right ih | parLeft outer right ih | routeLeft resolver outer right ih =>
      simp only [Context.offset, Context.plug, Source.eventCount]
      omega
  | seqRight left outer ih | parRight left outer ih | routeRight resolver left outer ih =>
      simp only [Context.offset, Context.plug, Source.eventCount]
      omega
  | roll outer ih => exact ih

theorem context_preserves_internal_source_order
    (outer : Context) (body : Source) (before after : Nat)
    (beforeInside : before < body.eventCount) (afterInside : after < body.eventCount) :
    (outer.plug body).before (outer.offset + before) (outer.offset + after) =
      body.before before after := by
  induction outer with
  | hole => simp [Context.plug, Context.offset]
  | seqLeft outer right ih | parLeft outer right ih | routeLeft resolver outer right ih =>
      have bound := context_contains_body outer body
      have b : outer.offset + before < (outer.plug body).eventCount := by omega
      have a : outer.offset + after < (outer.plug body).eventCount := by omega
      simpa [Context.plug, Context.offset, Source.before, b, a] using ih
  | seqRight left outer ih | parRight left outer ih | routeRight resolver left outer ih =>
      have b : ¬left.eventCount + (outer.offset + before) < left.eventCount := by omega
      have a : ¬left.eventCount + (outer.offset + after) < left.eventCount := by omega
      have b' : left.eventCount + (outer.offset + before) ≥ left.eventCount := by omega
      have a' : left.eventCount + (outer.offset + after) ≥ left.eventCount := by omega
      simpa [Context.plug, Context.offset, Source.before, b, a, b', a',
        Nat.add_assoc] using ih
  | roll outer ih => exact ih

theorem independent_parallel_arms_have_no_source_order
    (outer : Context) (left right : Source) (before after : Nat)
    (beforeInside : before < left.eventCount) (afterInside : after < right.eventCount) :
    (outer.plug (.par left right)).before
      (outer.offset + before) (outer.offset + (left.eventCount + after)) = false := by
  rw [context_preserves_internal_source_order outer (.par left right)
    before (left.eventCount + after) (by simp [Source.eventCount]; omega)
    (by simp [Source.eventCount]; omega)]
  have b : ¬before ≥ left.eventCount := by omega
  have a : ¬left.eventCount + after < left.eventCount := by omega
  simp [Source.before, beforeInside, a, b]

structure Region where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

/-- The Boolean reads the existing retained completion bit. -/
def isSuccessor (source : Source) (retained : Bool) (roll group : Region)
    (candidate : ActionId) : Bool :=
  retained && decide (group.start < group.stop) &&
    decide (roll.start ≤ group.start) && decide (group.stop ≤ roll.stop) &&
    source.before (roll.stop - 1) candidate.event

theorem direction_does_not_change_the_source_successor
    (source : Source) (retained : Bool) (roll group : Region)
    (event : Nat) (left right : Side) :
    isSuccessor source retained roll group ⟨event, left⟩ =
      isSuccessor source retained roll group ⟨event, right⟩ := rfl

theorem a_successor_retains_the_complete_enclosing_roll
    (source : Source) (retained : Bool) (roll group : Region) (candidate : ActionId)
    (accepted : isSuccessor source retained roll group candidate = true) :
    retained = true ∧ group.start < group.stop ∧ roll.start ≤ group.start ∧
      group.stop ≤ roll.stop ∧ source.before (roll.stop - 1) candidate.event = true := by
  simpa only [isSuccessor, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using accepted

theorem a_successor_cannot_be_inside_the_borrow
    (source : Source) (retained : Bool) (roll group : Region) (candidate : ActionId)
    (accepted : isSuccessor source retained roll group candidate = true) :
    group.stop ≤ candidate.event := by
  obtain ⟨_, nonempty, _, contained, ordered⟩ :=
    a_successor_retains_the_complete_enclosing_roll source retained roll group candidate accepted
  have later := source_order_is_strict source (roll.stop - 1) candidate.event ordered
  omega

theorem an_unretained_roll_cannot_exclude_an_outside_operation
    (source : Source) (roll group : Region) (candidate : ActionId) :
    isSuccessor source false roll group candidate = false := by simp [isSuccessor]

theorem an_independent_sibling_is_never_a_retained_successor
    (outer : Context) (left right : Source) (retained : Bool)
    (roll group : Region) (candidate : ActionId) (before after : Nat)
    (rollEnd : roll.stop - 1 = outer.offset + before)
    (candidateEvent : candidate.event = outer.offset + (left.eventCount + after))
    (beforeInside : before < left.eventCount) (afterInside : after < right.eventCount) :
    isSuccessor (outer.plug (.par left right)) retained roll group candidate = false := by
  simp only [isSuccessor, rollEnd, candidateEvent,
    independent_parallel_arms_have_no_source_order outer left right before after
      beforeInside afterInside, Bool.and_false]

/-- A borrow frontier does not replace the outgoing admission relation. This
is the unchanged library theorem, instantiated independently of direction-free
structural classification above. -/
theorem outgoing_admission_still_requires_the_current_visit
    (image : RustDescriptorImage) (choreo : Choreo) (retained : List Nat)
    (data : DecodedActorOrder) (path : NormalizedPath)
    (before : ActorProgressObservation) (row : DecodedActorRow)
    (notReceive : row.actionId.side ≠ .receive) :
    sourceCandidateRowReady image choreo retained data path before row =
      sourceRowReady data path before row :=
  a_non_receive_candidate_never_uses_retained_completion
    image choreo retained data path before row notReceive

#print axioms source_order_is_strict
#print axioms context_contains_body
#print axioms context_preserves_internal_source_order
#print axioms independent_parallel_arms_have_no_source_order
#print axioms direction_does_not_change_the_source_successor
#print axioms a_successor_retains_the_complete_enclosing_roll
#print axioms a_successor_cannot_be_inside_the_borrow
#print axioms an_unretained_roll_cannot_exclude_an_outside_operation
#print axioms an_independent_sibling_is_never_a_retained_successor
#print axioms outgoing_admission_still_requires_the_current_visit

end Hibana.RetainedBorrowSuccessor
