import Hibana.NullableExpansion
import Hibana.ActorSourceProgress

set_option autoImplicit false

namespace Hibana.ReceiptSourceBoundary
open EndpointDelegation NullableExpansion

/-- The constructors retain the actual Source node and route resolver.
    Their common order equation is used only for the context induction. -/
inductive Binary where
  | seq
  | par
  | route (resolver : Option Nat)

def Binary.join : Binary → Source → Source → Source
  | .seq, left, right => .seq left right
  | .par, left, right => .par left right
  | .route resolver, left, right => .route resolver left right

def Binary.serial : Binary → Bool
  | .seq => true
  | .par | .route _ => false

theorem binary_event_count (kind : Binary) (left right : Source) :
    (kind.join left right).eventCount = left.eventCount + right.eventCount := by
  cases kind <;> rfl

theorem binary_source_order (kind : Binary) (left right : Source) (first last : Nat) :
    (kind.join left right).before first last =
      if first < left.eventCount && last < left.eventCount then left.before first last
      else if first ≥ left.eventCount && last ≥ left.eventCount then
        right.before (first - left.eventCount) (last - left.eventCount)
      else kind.serial && first < left.eventCount && last ≥ left.eventCount := by
  cases kind <;> rfl

inductive Context where
  | hole
  | left (kind : Binary) (inner : Context) (right : Source)
  | right (kind : Binary) (left : Source) (inner : Context)
  | roll (inner : Context)

def Context.plug : Context → Source → Source
  | .hole, body => body
  | .left kind inner other, body => kind.join (inner.plug body) other
  | .right kind other inner, body => kind.join other (inner.plug body)
  | .roll inner, body => .roll (inner.plug body)

def Context.offset : Context → Nat
  | .hole => 0
  | .left _ inner _ | .roll inner => inner.offset
  | .right _ other inner => other.eventCount + inner.offset

theorem a_real_source_subtree_keeps_its_complete_interval (context : Context) (body : Source) :
    context.offset + body.eventCount ≤ (context.plug body).eventCount := by
  induction context with
  | hole => simp [Context.offset, Context.plug]
  | left kind inner right ih =>
      simp only [Context.offset, Context.plug, binary_event_count]
      exact Nat.le_trans ih (Nat.le_add_right (inner.plug body).eventCount right.eventCount)
  | right kind left inner ih =>
      simp only [Context.offset, Context.plug, binary_event_count]
      simpa only [Nat.add_assoc] using Nat.add_le_add_left ih left.eventCount
  | roll inner ih => exact ih

/-- The target is in the actual complete source. That bound is essential:
    Source.before alone is not a range-validation predicate. -/
theorem every_real_subtree_row_precedes_a_target_after_its_last_row
    (context : Context) (body : Source) (event target : Nat)
    (inside : context.offset ≤ event ∧ event < context.offset + body.eventCount)
    (targetBound : target < (context.plug body).eventCount)
    (lastBefore : (context.plug body).before
      (context.offset + body.eventCount - 1) target = true) :
    (context.plug body).before event target = true := by
  induction context generalizing event target with
  | hole =>
      have ordered := source_order_strictly_increases_event lastBefore
      simp only [Context.offset, Context.plug, Nat.zero_add] at targetBound ordered
      exact False.elim (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt targetBound) ordered)
  | left kind inner right ih =>
      have subtreeBound := a_real_source_subtree_keeps_its_complete_interval inner body
      have positive := original_source_is_positive body
      simp only [Context.offset] at inside lastBefore
      simp only [Context.plug, binary_event_count] at targetBound
      change (kind.join (inner.plug body) right).before
        (inner.offset + body.eventCount - 1) target = true at lastBefore
      change (kind.join (inner.plug body) right).before event target = true
      have lastLow : inner.offset + body.eventCount - 1 < (inner.plug body).eventCount :=
        Nat.sub_one_lt_of_le
          (Nat.lt_of_lt_of_le positive (Nat.le_add_left body.eventCount inner.offset)) subtreeBound
      have eventLow : event < (inner.plug body).eventCount := Nat.lt_of_lt_of_le inside.2 subtreeBound
      by_cases targetLow : target < (inner.plug body).eventCount
      · have localBefore : (inner.plug body).before
            (inner.offset + body.eventCount - 1) target = true := by
          simpa [binary_source_order, lastLow, targetLow] using lastBefore
        have result := ih event target inside targetLow localBefore
        simpa [binary_source_order, eventLow, targetLow] using result
      · have targetHigh : (inner.plug body).eventCount ≤ target := Nat.le_of_not_gt targetLow
        have lastNotHigh : ¬ (inner.plug body).eventCount ≤ inner.offset + body.eventCount - 1 :=
          Nat.not_le_of_gt lastLow
        have eventNotHigh : ¬ (inner.plug body).eventCount ≤ event := Nat.not_le_of_gt eventLow
        have serial : kind.serial = true := by
          simpa [binary_source_order, lastLow, targetLow, targetHigh, lastNotHigh] using lastBefore
        simp [binary_source_order, eventLow, targetLow, targetHigh, eventNotHigh, serial]
  | right kind left inner ih =>
      have positive := original_source_is_positive body
      simp only [Context.offset] at inside lastBefore
      simp only [Context.plug, binary_event_count] at targetBound
      change (kind.join left (inner.plug body)).before
        (left.eventCount + inner.offset + body.eventCount - 1) target = true at lastBefore
      change (kind.join left (inner.plug body)).before event target = true
      have ascending := source_order_strictly_increases_event lastBefore
      have lastHigh : left.eventCount ≤ left.eventCount + inner.offset + body.eventCount - 1 :=
        Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt
          (Nat.le_add_right left.eventCount inner.offset) (Nat.lt_add_of_pos_right positive))
      have lastNotLow : ¬ left.eventCount + inner.offset + body.eventCount - 1 < left.eventCount :=
        Nat.not_lt_of_ge lastHigh
      have targetHigh : left.eventCount ≤ target := Nat.le_trans lastHigh (Nat.le_of_lt ascending)
      have targetNotLow : ¬ target < left.eventCount := Nat.not_lt_of_ge targetHigh
      have eventHigh : left.eventCount ≤ event :=
        Nat.le_trans (Nat.le_add_right left.eventCount inner.offset) inside.1
      have eventNotLow : ¬ event < left.eventCount := Nat.not_lt_of_ge eventHigh
      have lastSubtract : (left.eventCount + inner.offset + body.eventCount - 1) - left.eventCount =
          inner.offset + body.eventCount - 1 := by
        calc
          (left.eventCount + inner.offset + body.eventCount - 1) - left.eventCount =
              (left.eventCount + inner.offset + body.eventCount - left.eventCount) - 1 :=
            Nat.sub_right_comm _ _ _
          _ = inner.offset + body.eventCount - 1 := by
            rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      have localBefore : (inner.plug body).before
          (inner.offset + body.eventCount - 1) (target - left.eventCount) = true := by
        simpa [binary_source_order, lastHigh, lastNotLow, targetHigh, targetNotLow, lastSubtract] using lastBefore
      have eventInside : inner.offset ≤ event - left.eventCount ∧
          event - left.eventCount < inner.offset + body.eventCount := by
        refine ⟨Nat.le_sub_of_add_le' inside.1, Nat.sub_lt_left_of_lt_add eventHigh ?_⟩
        simpa only [Nat.add_assoc] using inside.2
      have targetInside : target - left.eventCount < (inner.plug body).eventCount :=
        Nat.sub_lt_left_of_lt_add targetHigh targetBound
      have result := ih (event - left.eventCount) (target - left.eventCount) eventInside targetInside localBefore
      simpa [binary_source_order, eventHigh, eventNotLow, targetHigh, targetNotLow] using result
  | roll inner ih =>
      exact ih event target inside targetBound lastBefore

/-- The production query may retain both boundary checks. For a genuinely
    located Route subtree, the last check already supplies this implication. -/
theorem both_real_query_boundaries_cover_every_old_arm_row
    (context : Context) (resolver : Option Nat) (left right : Source)
    (event target : Nat)
    (inside : context.offset ≤ event ∧
      event < context.offset + (Source.route resolver left right).eventCount)
    (targetBound : target < (context.plug (Source.route resolver left right)).eventCount)
    (_firstBefore : (context.plug (Source.route resolver left right)).before context.offset target = true)
    (lastBefore : (context.plug (Source.route resolver left right)).before
      (context.offset + (Source.route resolver left right).eventCount - 1) target = true) :
    (context.plug (Source.route resolver left right)).before event target = true :=
  every_real_subtree_row_precedes_a_target_after_its_last_row
    context (Source.route resolver left right) event target inside targetBound lastBefore

#print axioms a_real_source_subtree_keeps_its_complete_interval
#print axioms every_real_subtree_row_precedes_a_target_after_its_last_row
#print axioms both_real_query_boundaries_cover_every_old_arm_row
end Hibana.ReceiptSourceBoundary
