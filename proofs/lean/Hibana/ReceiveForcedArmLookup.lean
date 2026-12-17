import Std

/-
  The existing forced-arm selectors in fifo_fence and actor_precedes.
  Move a pure lookup only into the fallback that consumes its result.
  Query is the SAME total immutable query on both sides; no query-equality
  or checker-equality premise is assumed. ActorMap dispatch/getter changes
  are a separate proof and are not implemented here.

  Bounds are arbitrary Nat values, without a well-formedness assumption.
  The branch model records exact leaf visitation and first NeedChoice.
  This is not a proof of parsing, integer decoding, arbitrary Rust memory,
  the whole checker loop, or CausalFlow::advance_as. Concrete Type only.
-/
namespace Hibana.ReceiveForcedArmLookup

structure Scope where
  start : Nat
  split : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | route | parallel | roll
  deriving DecidableEq, Repr

inductive Arm where
  | left | right
  deriving DecidableEq, Repr

inductive Visit where
  | shared | current | next
  deriving DecidableEq, Repr

structure NeedChoice where
  scope : Scope
  visit : Visit
  deriving DecidableEq, Repr

abbrev Query := Scope → Nat → Option Arm

def isRoute : Kind → Bool
  | .route => true
  | .parallel | .roll => false

def isRoll : Kind → Bool
  | .roll => true
  | .route | .parallel => false

def inLeft (scope : Scope) (point : Nat) : Bool :=
  decide (scope.start ≤ point) && decide (point < scope.split)

def inRight (scope : Scope) (point : Nat) : Bool :=
  decide (scope.split ≤ point) && decide (point < scope.stop)

def fifoForcedLeft (kind : Kind) (scope : Scope) (earlier : Nat) : Bool :=
  isRoll kind || isRoute kind && inLeft scope earlier

def fifoForcedRight (kind : Kind) (scope : Scope) (earlier : Nat) : Bool :=
  isRoute kind && inRight scope earlier

def actorForcedLeft (kind : Kind) (scope : Scope) (target : Nat) : Bool :=
  isRoll kind || inLeft scope target

def actorForcedRight (scope : Scope) (target : Nat) : Bool := inRight scope target

def fifoEager (query : Query) (kind : Kind) (scope : Scope)
    (earlier : Nat) : Option Arm :=
  let known := if isRoute kind then query scope 0 else none
  if fifoForcedLeft kind scope earlier then some .left
  else if fifoForcedRight kind scope earlier then some .right
  else known

def fifoLazy (query : Query) (kind : Kind) (scope : Scope)
    (earlier : Nat) : Option Arm :=
  if fifoForcedLeft kind scope earlier then some .left
  else if fifoForcedRight kind scope earlier then some .right
  else if isRoute kind then query scope 0 else none

def actorEager (query : Query) (kind : Kind) (scope : Scope)
    (target iteration : Nat) : Option Arm :=
  let known := if isRoute kind then query scope iteration else none
  if actorForcedLeft kind scope target then some .left
  else if actorForcedRight scope target then some .right
  else known

def actorLazy (query : Query) (kind : Kind) (scope : Scope)
    (target iteration : Nat) : Option Arm :=
  if actorForcedLeft kind scope target then some .left
  else if actorForcedRight scope target then some .right
  else if isRoute kind then query scope iteration else none

theorem fifo_selection_equal (query : Query) (kind : Kind) (scope : Scope)
    (earlier : Nat) : fifoEager query kind scope earlier = fifoLazy query kind scope earlier := by
  rfl

theorem actor_selection_equal (query : Query) (kind : Kind) (scope : Scope)
    (target iteration : Nat) :
    actorEager query kind scope target iteration = actorLazy query kind scope target iteration := by
  rfl

structure Range where
  start : Nat
  stop : Nat
  markerFloor : Nat
  deriving DecidableEq, Repr

def armRange (scope : Scope) (markerFloor : Nat) : Arm → Range
  | .left => ⟨scope.start, scope.split, markerFloor⟩
  | .right => ⟨scope.split, scope.stop, markerFloor⟩

theorem fifo_range_equal (query : Query) (kind : Kind) (scope : Scope)
    (earlier markerFloor : Nat) :
    (fifoEager query kind scope earlier).map (armRange scope markerFloor) =
      (fifoLazy query kind scope earlier).map (armRange scope markerFloor) := by
  rfl

theorem actor_range_equal (query : Query) (kind : Kind) (scope : Scope)
    (target iteration markerFloor : Nat) :
    (actorEager query kind scope target iteration).map (armRange scope markerFloor) =
      (actorLazy query kind scope target iteration).map (armRange scope markerFloor) := by
  rfl

theorem fifo_roll_wins (query : Query) (scope : Scope) (earlier : Nat) :
    fifoLazy query .roll scope earlier = some .left := by
  simp [fifoLazy, fifoForcedLeft, isRoll]

theorem actor_roll_wins (query : Query) (scope : Scope) (target iteration : Nat) :
    actorLazy query .roll scope target iteration = some .left := by
  simp [actorLazy, actorForcedLeft, isRoll]

theorem actor_parallel_left_is_forced (query : Query) (scope : Scope)
    (target iteration : Nat) (inside : inLeft scope target = true) :
    actorLazy query .parallel scope target iteration = some .left := by
  simp [actorLazy, actorForcedLeft, isRoll, inside]

theorem fifo_parallel_is_unselected (query : Query) (scope : Scope) (earlier : Nat) :
    fifoLazy query .parallel scope earlier = none := by
  simp [fifoLazy, fifoForcedLeft, fifoForcedRight, isRoll, isRoute]

/- These are lookup-site call counts, not a claim about total CTFE cost. -/
def eagerLookupCalls (kind : Kind) : Nat := if isRoute kind then 1 else 0

def fifoLazyLookupCalls (kind : Kind) (scope : Scope) (earlier : Nat) : Nat :=
  if fifoForcedLeft kind scope earlier then 0
  else if fifoForcedRight kind scope earlier then 0
  else eagerLookupCalls kind

def actorLazyLookupCalls (kind : Kind) (scope : Scope) (target : Nat) : Nat :=
  if actorForcedLeft kind scope target then 0
  else if actorForcedRight scope target then 0
  else eagerLookupCalls kind

theorem fifo_lookup_calls_do_not_increase (kind : Kind) (scope : Scope) (earlier : Nat) :
    fifoLazyLookupCalls kind scope earlier ≤ eagerLookupCalls kind := by
  unfold fifoLazyLookupCalls
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem actor_lookup_calls_do_not_increase (kind : Kind) (scope : Scope) (target : Nat) :
    actorLazyLookupCalls kind scope target ≤ eagerLookupCalls kind := by
  unfold actorLazyLookupCalls
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem fifo_forced_route_omits_one_lookup (scope : Scope) (earlier : Nat)
    (forced : fifoForcedLeft .route scope earlier = true ∨
      fifoForcedRight .route scope earlier = true) :
    eagerLookupCalls .route = 1 ∧ fifoLazyLookupCalls .route scope earlier = 0 := by
  constructor
  · rfl
  · rcases forced with left | right
    · simp [fifoLazyLookupCalls, left]
    · simp [fifoLazyLookupCalls, right]

theorem actor_forced_route_omits_one_lookup (scope : Scope) (target : Nat)
    (forced : actorForcedLeft .route scope target = true ∨
      actorForcedRight scope target = true) :
    eagerLookupCalls .route = 1 ∧ actorLazyLookupCalls .route scope target = 0 := by
  constructor
  · rfl
  · rcases forced with left | right
    · simp [actorLazyLookupCalls, left]
    · simp [actorLazyLookupCalls, right]

structure Observation (α : Type) where
  trace : List Nat
  result : Except NeedChoice α
  deriving Repr

/- Keep the original order: after a successful left result the right branch
   is demanded even if the subsequent Boolean join could short-circuit. -/
def runBranches {α : Type} (join : α → α → α) (selected : Option Arm)
    (left right : Unit → Observation α) : Observation α :=
  match selected with
  | some .left => left ()
  | some .right => right ()
  | none =>
      let a := left ()
      match a.result with
      | .error choice => ⟨a.trace, .error choice⟩
      | .ok av =>
          let b := right ()
          ⟨a.trace ++ b.trace, match b.result with
            | .error choice => .error choice
            | .ok bv => .ok (join av bv)⟩

def fifoJoin (kind : Kind) (a b : Bool × Bool) : Bool × Bool :=
  if isRoute kind then (a.1 && b.1, a.2 && b.2)
  else (a.1 || b.1, a.2 || b.2)

def actorJoin (kind : Kind) (a b : Bool) : Bool :=
  if isRoute kind then a && b else a || b

theorem fifo_dispatch_equal (query : Query) (kind : Kind) (scope : Scope)
    (earlier : Nat) (left right : Unit → Observation (Bool × Bool)) :
    runBranches (fifoJoin kind) (fifoEager query kind scope earlier) left right =
      runBranches (fifoJoin kind) (fifoLazy query kind scope earlier) left right := by
  rfl

theorem actor_dispatch_equal (query : Query) (kind : Kind) (scope : Scope)
    (target iteration : Nat) (left right : Unit → Observation Bool) :
    runBranches (actorJoin kind) (actorEager query kind scope target iteration) left right =
      runBranches (actorJoin kind) (actorLazy query kind scope target iteration) left right := by
  rfl

theorem unresolved_left_error_is_first {α : Type} (join : α → α → α)
    (left right : Unit → Observation α) (choice : NeedChoice)
    (failed : (left ()).result = .error choice) :
    (runBranches join none left right).result = .error choice ∧
      (runBranches join none left right).trace = (left ()).trace := by
  simp [runBranches, failed]

theorem unresolved_right_error_is_preserved {α : Type} (join : α → α → α)
    (left right : Unit → Observation α) (av : α) (choice : NeedChoice)
    (succeeded : (left ()).result = .ok av)
    (failed : (right ()).result = .error choice) :
    (runBranches join none left right).result = .error choice ∧
      (runBranches join none left right).trace = (left ()).trace ++ (right ()).trace := by
  simp [runBranches, succeeded, failed]

theorem actor_false_left_still_checks_right (choice : NeedChoice) :
    runBranches (actorJoin .route) none
      (fun _ => ⟨[0], .ok false⟩) (fun _ => ⟨[1], .error choice⟩) =
      ⟨[0, 1], .error choice⟩ := by
  rfl

theorem fifo_fenced_left_still_checks_right (choice : NeedChoice) :
    runBranches (fifoJoin .route) none
      (fun _ => ⟨[0], .ok (true, true)⟩) (fun _ => ⟨[1], .error choice⟩) =
      ⟨[0, 1], .error choice⟩ := by
  rfl

inductive Mode where
  | fifo | actor
  deriving DecidableEq, Repr

def selectEager (mode : Mode) (query : Query) (kind : Kind) (scope : Scope)
    (point iteration : Nat) : Option Arm :=
  match mode with
  | .fifo => fifoEager query kind scope point
  | .actor => actorEager query kind scope point iteration

def selectLazy (mode : Mode) (query : Query) (kind : Kind) (scope : Scope)
    (point iteration : Nat) : Option Arm :=
  match mode with
  | .fifo => fifoLazy query kind scope point
  | .actor => actorLazy query kind scope point iteration

theorem selection_modes_equal (mode : Mode) (query : Query) (kind : Kind) (scope : Scope)
    (point iteration : Nat) :
    selectEager mode query kind scope point iteration =
      selectLazy mode query kind scope point iteration := by
  cases mode <;> rfl

inductive BranchTree (α : Type) where
  | leaf (token : Nat) (result : Except NeedChoice α)
  | branch (kind : Kind) (scope : Scope) (left right : BranchTree α)

def walkEager {α : Type} (mode : Mode) (query : Query) (point iteration : Nat)
    (join : Kind → α → α → α) : BranchTree α → Observation α
  | .leaf token result => ⟨[token], result⟩
  | .branch kind scope left right =>
      runBranches (join kind) (selectEager mode query kind scope point iteration)
        (fun _ => walkEager mode query point iteration join left)
        (fun _ => walkEager mode query point iteration join right)

def walkLazy {α : Type} (mode : Mode) (query : Query) (point iteration : Nat)
    (join : Kind → α → α → α) : BranchTree α → Observation α
  | .leaf token result => ⟨[token], result⟩
  | .branch kind scope left right =>
      runBranches (join kind) (selectLazy mode query kind scope point iteration)
        (fun _ => walkLazy mode query point iteration join left)
        (fun _ => walkLazy mode query point iteration join right)

theorem finite_branch_traversal_equal {α : Type} (mode : Mode) (query : Query)
    (point iteration : Nat) (join : Kind → α → α → α) (tree : BranchTree α) :
    walkEager mode query point iteration join tree =
      walkLazy mode query point iteration join tree := by
  induction tree with
  | leaf token result => rfl
  | branch kind scope left right leftIH rightIH =>
      simp only [walkEager, walkLazy, selection_modes_equal, leftIH, rightIH]

theorem finite_branch_trace_equal {α : Type} (mode : Mode) (query : Query)
    (point iteration : Nat) (join : Kind → α → α → α) (tree : BranchTree α) :
    (walkEager mode query point iteration join tree).trace =
      (walkLazy mode query point iteration join tree).trace := by
  rw [finite_branch_traversal_equal]

theorem finite_branch_need_choice_iff {α : Type} (mode : Mode) (query : Query)
    (point iteration : Nat) (join : Kind → α → α → α) (tree : BranchTree α)
    (choice : NeedChoice) :
    (walkEager mode query point iteration join tree).result = .error choice ↔
      (walkLazy mode query point iteration join tree).result = .error choice := by
  rw [finite_branch_traversal_equal]

end Hibana.ReceiveForcedArmLookup
