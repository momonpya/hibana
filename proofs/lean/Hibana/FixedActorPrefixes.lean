import Std

/-
A fixed physical actor image admits a batch computation of every local-action
pointPrefix. The reference query recursively starts at the requested source arm and
prunes a route/parallel node only when its target lies in a child. The batch
scan traverses both children with the same input facts and stores each event's
input facts. Sequence composes outputs, alternatives intersect and parallel
joins union. The statement is pointwise equality, not merely sound pruning.

The model assumes the ordinary checked finite source structure. Rust scope
index decoding, source-capacity arrays, and the implication from the checked
actor image to valid references are adapter boundaries. No source depth,
query length, event count, or actor equality class is restricted here. The
physical role domain is the actual 256-role wire domain. Conditional images
retain the original query, including its NeedChoice result and visit identity.
-/
namespace Hibana.FixedActorPrefixes

abbrev Role := Fin 256
abbrev Facts := Role → Bool

def empty : Facts := fun _ => false

def union (a b : Facts) : Facts := fun role => a role || b role

def intersection (a b : Facts) : Facts := fun role => a role && b role

structure Event where
  sender : Role
  receiver : Role

def participants (event : Event) : Facts :=
  fun role => decide (role = event.sender) || decide (role = event.receiver)

inductive Flow where
  | empty
  | event (value : Event)
  | seq (left right : Flow)
  | route (left right : Flow)
  | parallel (left right : Flow)
  | roll (body : Flow)

def size : Flow → Nat
  | .empty => 0
  | .event _ => 1
  | .seq left right | .route left right | .parallel left right => size left + size right
  | .roll body => size body

/-- Complete point query when its target follows the entire subtree. -/
def occurred : Flow → Facts
  | .empty => empty
  | .event value => participants value
  | .seq left right | .parallel left right => union (occurred left) (occurred right)
  | .route left right => intersection (occurred left) (occurred right)
  | .roll body => occurred body

/-- Independent, target-specific query. A target inside a route or parallel
arm ignores the other arm; a preceding complete subtree uses its must fact. -/
def pointPrefix : Flow → Nat → Facts
  | .empty, _ => empty
  | .event value, target => if target = 0 then empty else participants value
  | .seq left right, target =>
      if target < size left then pointPrefix left target
      else union (occurred left) (pointPrefix right (target - size left))
  | .route left right, target =>
      if target < size left then pointPrefix left target
      else if target < size left + size right then pointPrefix right (target - size left)
      else intersection (occurred left) (occurred right)
  | .parallel left right, target =>
      if target < size left then pointPrefix left target
      else if target < size left + size right then pointPrefix right (target - size left)
      else union (occurred left) (occurred right)
  | .roll body, target => pointPrefix body target

/-- The table is indexed by source event position. Only indices below `size`
are observed, corresponding to the bounded Rust slice written by the scan. -/
structure Scan where
  after : Facts
  before : Nat → Facts

def scan : Flow → Facts → Scan
  | .empty, input => ⟨input, fun _ => input⟩
  | .event value, input => ⟨union input (participants value), fun _ => input⟩
  | .seq left right, input =>
      let a := scan left input
      let b := scan right a.after
      ⟨b.after, fun index => if index < size left then a.before index
        else b.before (index - size left)⟩
  | .route left right, input =>
      let a := scan left input
      let b := scan right input
      ⟨intersection a.after b.after,
        fun index => if index < size left then a.before index
        else b.before (index - size left)⟩
  | .parallel left right, input =>
      let a := scan left input
      let b := scan right input
      ⟨union a.after b.after,
        fun index => if index < size left then a.before index
        else b.before (index - size left)⟩
  | .roll body, input => scan body input

theorem scan_after_equals_input_or_occurrence (flow : Flow) (input : Facts) (role : Role) :
    (scan flow input).after role = (input role || occurred flow role) := by
  induction flow generalizing input with
  | empty => simp [scan, occurred, empty]
  | event value => rfl
  | seq left right leftIH rightIH =>
      simp only [scan, occurred, rightIH, leftIH, union]
      exact Bool.or_assoc _ _ _
  | route left right leftIH rightIH =>
      simp only [scan, occurred, intersection, leftIH, rightIH]
      cases input role <;> simp
  | parallel left right leftIH rightIH =>
      simp only [scan, occurred, union, leftIH, rightIH]
      cases input role <;> simp
  | roll body ih => exact ih input

/-- The batch computation preserves every target query, not only candidates
that ultimately participate in a rejected receive pair. -/
theorem every_prefix_is_exact (flow : Flow) (input : Facts) (index : Nat)
    (inside : index < size flow) (role : Role) :
    (scan flow input).before index role = (input role || pointPrefix flow index role) := by
  induction flow generalizing input index with
  | empty => simp [size] at inside
  | event value =>
      have zero : index = 0 := by simpa [size] using inside
      simp [scan, pointPrefix, zero, empty]
  | seq left right leftIH rightIH =>
      by_cases first : index < size left
      · simpa only [scan, pointPrefix, if_pos first] using leftIH input index first
      · have second : index - size left < size right := by simp only [size] at inside; omega
        simp only [scan, pointPrefix, if_neg first, union]
        rw [rightIH (scan left input).after (index - size left) second,
          scan_after_equals_input_or_occurrence]
        exact Bool.or_assoc _ _ _
  | route left right leftIH rightIH =>
      by_cases first : index < size left
      · simpa only [scan, pointPrefix, if_pos first] using leftIH input index first
      · have second : index - size left < size right := by simp only [size] at inside; omega
        have total : index < size left + size right := inside
        simpa only [scan, pointPrefix, if_neg first, if_pos total] using
          rightIH input (index - size left) second
  | parallel left right leftIH rightIH =>
      by_cases first : index < size left
      · simpa only [scan, pointPrefix, if_pos first] using leftIH input index first
      · have second : index - size left < size right := by simp only [size] at inside; omega
        have total : index < size left + size right := inside
        simpa only [scan, pointPrefix, if_neg first, if_pos total] using
          rightIH input (index - size left) second
  | roll body ih => exact ih input index inside

theorem empty_arm_input_preserves_point_query (flow : Flow) (index : Nat)
    (inside : index < size flow) (role : Role) :
    (scan flow empty).before index role = pointPrefix flow index role := by
  simpa [empty] using every_prefix_is_exact flow empty index inside role

theorem scan_preserves_incoming_facts (flow : Flow) (input : Facts) (role : Role)
    (known : input role = true) : (scan flow input).after role = true := by
  simp [scan_after_equals_input_or_occurrence, known]

theorem prefix_preserves_incoming_facts (flow : Flow) (input : Facts) (index : Nat)
    (inside : index < size flow) (role : Role) (known : input role = true) :
    (scan flow input).before index role = true := by
  simp [every_prefix_is_exact flow input index inside, known]

theorem first_event_has_no_prior_actor (event : Event) (role : Role) :
    (scan (.event event) empty).before 0 role = false := rfl

theorem an_event_adds_exactly_its_two_physical_actors (event : Event) (role : Role) :
    (scan (.event event) empty).after role =
      (decide (role = event.sender) || decide (role = event.receiver)) := rfl

theorem parallel_right_has_common_input_not_left_output (left right : Flow)
    (input : Facts) (index : Nat) :
    (scan (.parallel left right) input).before (size left + index) =
      (scan right input).before index := by
  have outside : ¬ size left + index < size left := by omega
  simp [scan, outside]

theorem route_right_has_common_input_not_left_output (left right : Flow)
    (input : Facts) (index : Nat) :
    (scan (.route left right) input).before (size left + index) =
      (scan right input).before index := by
  have outside : ¬ size left + index < size left := by omega
  simp [scan, outside]

theorem sequence_right_uses_left_output (left right : Flow)
    (input : Facts) (index : Nat) :
    (scan (.seq left right) input).before (size left + index) =
      (scan right (scan left input).after).before index := by
  have outside : ¬ size left + index < size left := by omega
  simp [scan, outside]

theorem route_output_requires_both_arms (left right : Flow) (input : Facts) (role : Role) :
    (scan (.route left right) input).after role =
      ((scan left input).after role && (scan right input).after role) := rfl

theorem parallel_output_joins_both_arms (left right : Flow) (input : Facts) (role : Role) :
    (scan (.parallel left right) input).after role =
      ((scan left input).after role || (scan right input).after role) := rfl

theorem roll_checks_one_body_visit (body : Flow) (input : Facts) :
    scan (.roll body) input = scan body input := rfl

def passive (prior : Bool) (event : Event) : Bool :=
  !(prior || decide (event.sender = event.receiver))

theorem every_passive_flag_is_preserved (flow : Flow) (index : Nat)
    (inside : index < size flow) (event : Event) :
    passive ((scan flow empty).before index event.receiver) event =
      passive (pointPrefix flow index event.receiver) event := by
  rw [empty_arm_input_preserves_point_query flow index inside]

theorem same_physical_sender_is_active (prior : Bool) (event : Event)
    (same : event.sender = event.receiver) : passive prior event = false := by
  simp [passive, same]

theorem earlier_physical_action_is_active (event : Event) : passive true event = false := by
  simp [passive]

theorem no_earlier_action_and_distinct_sender_is_passive (event : Event)
    (distinct : event.sender ≠ event.receiver) : passive false event = true := by
  simp [passive, distinct]

inductive Reference where
  | actor (role : Role)
  | decision (index : Nat)

def validReference (decisions : Nat) : Reference → Prop
  | .actor _ => True
  | .decision index => index < decisions

theorem checked_zero_decision_references_are_fixed (reference : Reference)
    (valid : validReference 0 reference) : ∃ role, reference = .actor role := by
  cases reference with
  | actor role => exact ⟨role, rfl⟩
  | decision index => simp [validReference] at valid

/-- Arbitrary conditional result type preserves NeedChoice metadata as well
as Boolean results; no successful-result abstraction is used for fallback. -/
def dispatch {α : Type} (fixed : Bool) (batch original : α) : α :=
  if fixed then batch else original

theorem conditional_images_retain_exact_original {α : Type} (batch original : α) :
    dispatch false batch original = original := rfl

theorem equal_fixed_results_preserve_dispatch {α : Type} (fixed : Bool)
    (batch original : α) (equal : batch = original) :
    dispatch fixed batch original = original := by
  simp [dispatch, equal]

/-- Candidate pairs retain their existing source order. Equality of every
prefilter Boolean leaves the first rejected exact-path obligation unchanged. -/
def firstConflict {α : Type} (pairs : List α) (eligible rejects : α → Bool) : Option α :=
  pairs.find? (fun pair => eligible pair && rejects pair)

theorem every_first_conflict_is_preserved {α : Type} (pairs : List α)
    (batch original rejects : α → Bool) (equal : ∀ pair, batch pair = original pair) :
    firstConflict pairs batch rejects = firstConflict pairs original rejects := by
  have same : batch = original := funext equal
  rw [same]

theorem candidate_pair_order_is_unchanged {α : Type} (pairs : List α)
    (batch original : α → Bool) (equal : ∀ pair, batch pair = original pair) :
    pairs.filter batch = pairs.filter original := by
  have same : batch = original := funext equal
  rw [same]

/-- Count one visit per stored event; scopes do not copy their child events. -/
def scannedEvents : Flow → Nat
  | .empty => 0
  | .event _ => 1
  | .seq left right | .route left right | .parallel left right =>
      scannedEvents left + scannedEvents right
  | .roll body => scannedEvents body

theorem scan_visits_every_event_once (flow : Flow) : scannedEvents flow = size flow := by
  induction flow <;> simp_all [scannedEvents, size]

end Hibana.FixedActorPrefixes
