import Std

/-
  Exact pure selection-dispatch equivalence. All contexts are concrete and
  arbitrary: no empty-path assumption, no unique-key assumption, and no
  restriction of a nonzero iteration to 1 is made.

  Scope fields model decoded unsigned values. Rust casts, borrowed storage,
  indexing machinery, and const-evaluation cost are implementation boundaries.
  The unused ActorMap image/events fields are erased in this selection-only
  model. The common Context.get operation is preserved on both sides.
-/
namespace Hibana.ReceiveActorSelectionDispatch

structure Scope where
  start : Nat
  split : Nat
  stop : Nat

inductive Arm where
  | left | right
  deriving DecidableEq

structure Selection where
  scope : Scope
  arm : Arm

def sameScope (one two : Scope) : Bool :=
  (one.start == two.start) && (one.split == two.split) && (one.stop == two.stop)

def linearGet : List Selection → Scope → Option Arm
  | [], _ => none
  | selection :: rest, scope =>
      if sameScope selection.scope scope then some selection.arm else linearGet rest scope

inductive Context where
  | linear (base : List Selection)
  | indexed (slots : List (Option Selection))
  | sourceSlots (slots : List (Option Arm))
  | choice (selection : Selection) (parent : Context)

def Context.get : Context → Scope → Option Arm
  | .linear base, scope => linearGet base scope
  | .indexed slots, scope =>
      match slots[scope.split]? with
      | some (some selection) =>
          if sameScope selection.scope scope then some selection.arm else none
      | _ => none
  | .sourceSlots slots, scope =>
      match slots[scope.split]? with
      | some arm => arm
      | none => none
  | .choice selection parent, scope =>
      if sameScope selection.scope scope then some selection.arm else parent.get scope

structure Paths where
  shared : Context
  current : Context
  next : Context

inductive Visit where
  | shared | current | next

def Paths.get (paths : Paths) : Visit → Context
  | .shared => paths.shared
  | .current => paths.current
  | .next => paths.next

structure Body where
  start : Nat
  stop : Nat

def Contained (scope : Scope) (body : Body) : Prop :=
  body.start ≤ scope.start ∧ scope.stop ≤ body.stop

instance (scope : Scope) (body : Body) : Decidable (Contained scope body) :=
  inferInstanceAs (Decidable (body.start ≤ scope.start ∧ scope.stop ≤ body.stop))

inductive ActorMap where
  | logical
  | owned (paths : Paths) (repeated : Option Body)

def visit (actors : ActorMap) (scope : Scope) (iteration : Nat) : Visit :=
  match actors with
  | .owned _ (some body) =>
      if Contained scope body then
        if iteration = 0 then .current else .next
      else .shared
  | _ => .shared

def nestedSelection (actors : ActorMap) (scope : Scope) (iteration : Nat) : Option Arm :=
  match actors with
  | .logical => none
  | .owned paths _ => (paths.get (visit actors scope iteration)).get scope

def directSelection (actors : ActorMap) (scope : Scope) (iteration : Nat) : Option Arm :=
  match actors with
  | .logical => none
  | .owned paths repeated =>
      match repeated with
      | some body =>
          if Contained scope body then
            if iteration = 0 then paths.current.get scope else paths.next.get scope
          else paths.shared.get scope
      | none => paths.shared.get scope

theorem scope_match_uses_all_three_fields (one two : Scope) :
    sameScope one two = true ↔
      one.start = two.start ∧ one.split = two.split ∧ one.stop = two.stop := by
  simp [sameScope, and_assoc]

theorem matching_choice_shadows_parent (scope : Scope) (arm : Arm) (parent : Context) :
    (Context.choice ⟨scope, arm⟩ parent).get scope = some arm := by
  have keyTrue : sameScope scope scope = true :=
    (scope_match_uses_all_three_fields scope scope).mpr ⟨rfl, rfl, rfl⟩
  simp only [Context.get, keyTrue]
  exact if_pos True.intro

theorem unmatched_choice_falls_through (selection : Selection) (parent : Context)
    (scope : Scope) (unmatched : sameScope selection.scope scope = false) :
    (Context.choice selection parent).get scope = parent.get scope := by
  simp [Context.get, unmatched]

theorem linear_first_match_wins (scope : Scope) (arm : Arm) (rest : List Selection) :
    (Context.linear (⟨scope, arm⟩ :: rest)).get scope = some arm := by
  have keyTrue : sameScope scope scope = true :=
    (scope_match_uses_all_three_fields scope scope).mpr ⟨rfl, rfl, rfl⟩
  simp only [Context.get, linearGet, keyTrue]
  exact if_pos True.intro

theorem indexed_slot_rechecks_complete_scope (slots : List (Option Selection))
    (scope : Scope) (selection : Selection)
    (atSlot : slots[scope.split]? = some (some selection))
    (unmatched : sameScope selection.scope scope = false) :
    (Context.indexed slots).get scope = none := by
  simp [Context.get, atSlot, unmatched]

theorem source_slots_use_only_split (slots : List (Option Arm)) (one two : Scope)
    (sameSplit : one.split = two.split) :
    (Context.sourceSlots slots).get one = (Context.sourceSlots slots).get two := by
  simp only [Context.get, sameSplit]

/-- No assumptions on paths, context variants, scope bounds, body validity,
    or iteration are needed for the exact Option Arm equality. -/
theorem nested_dispatch_equals_direct_dispatch (actors : ActorMap)
    (scope : Scope) (iteration : Nat) :
    nestedSelection actors scope iteration = directSelection actors scope iteration := by
  cases actors with
  | logical => rfl
  | owned paths repeated =>
      cases repeated with
      | none => rfl
      | some body =>
          by_cases contained : Contained scope body <;>
            by_cases zero : iteration = 0 <;>
            simp_all [nestedSelection, directSelection, visit, Paths.get]

theorem logical_selection_is_none (scope : Scope) (iteration : Nat) :
    directSelection .logical scope iteration = none := rfl

theorem absent_repeated_body_uses_shared (paths : Paths) (scope : Scope) (iteration : Nat) :
    directSelection (.owned paths none) scope iteration = paths.shared.get scope := rfl

theorem contained_zero_uses_current (paths : Paths) (body : Body) (scope : Scope)
    (contained : Contained scope body) :
    directSelection (.owned paths (some body)) scope 0 = paths.current.get scope := by
  simp [directSelection, contained]

theorem every_nonzero_iteration_uses_next (paths : Paths) (body : Body) (scope : Scope)
    (iteration : Nat) (nonzero : iteration ≠ 0) (contained : Contained scope body) :
    directSelection (.owned paths (some body)) scope iteration = paths.next.get scope := by
  simp [directSelection, contained, nonzero]

theorem not_contained_uses_shared (paths : Paths) (body : Body) (scope : Scope)
    (iteration : Nat) (outside : ¬ Contained scope body) :
    directSelection (.owned paths (some body)) scope iteration = paths.shared.get scope := by
  simp [directSelection, outside]

theorem both_containment_boundaries_are_inclusive (body : Body) (split : Nat) :
    Contained ⟨body.start, split, body.stop⟩ body :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

end Hibana.ReceiveActorSelectionDispatch
