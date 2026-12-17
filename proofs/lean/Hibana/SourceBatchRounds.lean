import Hibana.SourceBatchRefinement

set_option autoImplicit false

/-!
Measured repetition of successful full-root refinements. The recursive pair
count is exact only when original literal IDs are globally distinct. A round
is any independently established Refines step over one fixed required
relation. The executable model repeats only after an actual count decrease,
stops on equality, and fails on an increased count or failed round. It does
not assume a native step counter is strict, an AST fixed point, complete
search, query readiness, ownership preservation or capture acceptance.
-/
namespace Hibana.SourceBatchRounds
open NullableInactiveArmProposal SourceBatchRefinement
open NullableExpansion NullableExpansionWeave

def cross : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | first :: rest, right => right.map (fun second => (first, second)) ++ cross rest right

def edges : Schedule Nat → List (Nat × Nat)
  | .original _ => []
  | .seq left right => edges left ++ edges right ++ cross left.leaves right.leaves
  | .par left right => edges left ++ edges right

def potential : Schedule Nat → Nat
  | .original _ => 0
  | .seq left right => potential left + potential right + left.leaves.length * right.leaves.length
  | .par left right => potential left + potential right

def execute (round : Schedule Nat → Option (Schedule Nat))
    (input : Schedule Nat) : Option (Schedule Nat × Nat) :=
  match round input with
  | none => none
  | some output =>
      if _falling : potential output < potential input then
        match execute round output with
        | none => none
        | some (last, calls) => some (last, calls + 1)
      else if potential output = potential input then some (output, 1)
      else none
termination_by potential input
decreasing_by exact _falling

private theorem cross_mem (left right : List Nat) (first second : Nat) :
    (first, second) ∈ cross left right ↔ first ∈ left ∧ second ∈ right := by
  induction left with
  | nil => simp [cross]
  | cons head tail ih =>
      simp only [cross, List.mem_append, List.mem_map, Prod.mk.injEq,
        List.mem_cons, ih]
      constructor
      · rintro (⟨value, present, same, rfl⟩ | ⟨present, other⟩)
        · exact ⟨Or.inl same.symm, present⟩
        · exact ⟨Or.inr present, other⟩
      · rintro ⟨same | present, other⟩
        · exact Or.inl ⟨second, other, same.symm, rfl⟩
        · exact Or.inr ⟨present, other⟩

private theorem cross_length (left right : List Nat) :
    (cross left right).length = left.length * right.length := by
  induction left with
  | nil => simp [cross]
  | cons head tail ih =>
      simp only [cross, List.length_append, List.length_map, List.length_cons, ih,
        Nat.succ_mul]
      omega

private theorem cross_distinct (left right : List Nat)
    (one : left.Nodup) (two : right.Nodup) : (cross left right).Nodup := by
  induction left with
  | nil => simp [cross]
  | cons head tail ih =>
      obtain ⟨absent, rest⟩ := List.nodup_cons.mp one
      apply List.nodup_append.mpr
      refine ⟨?_, ih rest, ?_⟩
      · exact List.Pairwise.map (fun value => (head, value))
          (fun _ _ different same => different (congrArg Prod.snd same)) two
      · intro first present second other same
        obtain ⟨value, _, rfl⟩ := List.mem_map.mp present
        cases same
        exact absent ((cross_mem tail right head value).mp other).1

private theorem edge_mem (tree : Schedule Nat) (first second : Nat) :
    (first, second) ∈ edges tree ↔ tree.Before first second := by
  induction tree with
  | original value => simp [edges, Schedule.Before]
  | seq left right ihLeft ihRight =>
      simp only [edges, List.mem_append, ihLeft, ihRight, cross_mem,
        Schedule.Before, or_assoc]
  | par left right ihLeft ihRight =>
      simp only [edges, List.mem_append, ihLeft, ihRight, Schedule.Before]

private theorem edge_length (tree : Schedule Nat) :
    (edges tree).length = potential tree := by
  induction tree with
  | original value => rfl
  | seq left right ihLeft ihRight =>
      simp only [edges, List.length_append, cross_length, ihLeft, ihRight, potential]
  | par left right ihLeft ihRight =>
      simp only [edges, List.length_append, ihLeft, ihRight, potential]

private theorem before_members (tree : Schedule Nat) (first second : Nat)
    (before : tree.Before first second) : first ∈ tree.leaves ∧ second ∈ tree.leaves := by
  induction tree with
  | original value => exact False.elim before
  | seq left right ihLeft ihRight =>
      rcases before with one | two | cross
      · exact ⟨List.mem_append_left _ (ihLeft one).1, List.mem_append_left _ (ihLeft one).2⟩
      · exact ⟨List.mem_append_right _ (ihRight two).1, List.mem_append_right _ (ihRight two).2⟩
      · exact ⟨List.mem_append_left _ cross.1, List.mem_append_right _ cross.2⟩
  | par left right ihLeft ihRight =>
      rcases before with one | two
      · exact ⟨List.mem_append_left _ (ihLeft one).1, List.mem_append_left _ (ihLeft one).2⟩
      · exact ⟨List.mem_append_right _ (ihRight two).1, List.mem_append_right _ (ihRight two).2⟩

private theorem internal_distinct (left right : Schedule Nat)
    (apart : ∀ first ∈ left.leaves, ∀ second ∈ right.leaves, first ≠ second) :
    ∀ first ∈ edges left, ∀ second ∈ edges right, first ≠ second := by
  intro first one second two same
  have a := before_members left first.1 first.2 ((edge_mem left first.1 first.2).mp one)
  have b := before_members right second.1 second.2 ((edge_mem right second.1 second.2).mp two)
  exact apart first.1 a.1 second.1 b.1 (congrArg Prod.fst same)

private theorem edge_distinct (tree : Schedule Nat) (distinct : tree.leaves.Nodup) :
    (edges tree).Nodup := by
  induction tree with
  | original value => exact List.nodup_nil
  | seq left right ihLeft ihRight =>
      obtain ⟨one, two, apart⟩ := List.nodup_append.mp distinct
      have inner := List.nodup_append.mpr
        ⟨ihLeft one, ihRight two, internal_distinct left right apart⟩
      apply List.nodup_append.mpr
      refine ⟨inner, cross_distinct left.leaves right.leaves one two, ?_⟩
      intro first inside second crossing same
      have cross := (cross_mem left.leaves right.leaves second.1 second.2).mp crossing
      rcases List.mem_append.mp inside with inLeft | inRight
      · have before := before_members left first.1 first.2
          ((edge_mem left first.1 first.2).mp inLeft)
        exact apart first.2 before.2 second.2 cross.2 (congrArg Prod.snd same)
      · have before := before_members right first.1 first.2
          ((edge_mem right first.1 first.2).mp inRight)
        exact apart second.1 cross.1 first.1 before.1 (congrArg Prod.fst same).symm
  | par left right ihLeft ihRight =>
      obtain ⟨one, two, apart⟩ := List.nodup_append.mp distinct
      exact List.nodup_append.mpr
        ⟨ihLeft one, ihRight two, internal_distinct left right apart⟩

private theorem finite_subset {α : Type} (left right : List α)
    (distinct : left.Nodup) (included : ∀ value ∈ left, value ∈ right) :
    left.length ≤ right.length ∧
      (left.length = right.length → ∀ value ∈ right, value ∈ left) := by
  induction left generalizing right with
  | nil =>
      refine ⟨Nat.zero_le _, ?_⟩
      intro same value present
      cases right with
      | nil => exact present
      | cons head tail => cases same
  | cons head tail ih =>
      obtain ⟨absent, rest⟩ := List.nodup_cons.mp distinct
      have present := included head (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨front, suffix, rfl⟩ := List.append_of_mem present
      have tailIn : ∀ value ∈ tail, value ∈ front ++ suffix := by
        intro value member
        have old := included value (List.mem_cons.mpr (Or.inr member))
        rcases List.mem_append.mp old with before | after
        · exact List.mem_append.mpr (Or.inl before)
        · rcases List.mem_cons.mp after with same | later
          · exact False.elim (absent (same ▸ member))
          · exact List.mem_append.mpr (Or.inr later)
      have counted := ih (front ++ suffix) rest tailIn
      constructor
      · have numeric := Nat.add_le_add_right counted.1 1
        simpa only [List.length_cons, List.length_append, Nat.add_assoc] using numeric
      · intro same value member
        have lengths : tail.length = (front ++ suffix).length := by
          have normalized : tail.length + 1 = (front ++ suffix).length + 1 := by
            simpa only [List.length_cons, List.length_append, Nat.add_assoc] using same
          exact Nat.add_right_cancel normalized
        rcases List.mem_append.mp member with before | after
        · exact List.mem_cons.mpr
            (Or.inr (counted.2 lengths value (List.mem_append.mpr (Or.inl before))))
        · rcases List.mem_cons.mp after with equal | later
          · exact List.mem_cons.mpr (Or.inl equal)
          · exact List.mem_cons.mpr
              (Or.inr (counted.2 lengths value (List.mem_append.mpr (Or.inr later))))

theorem count (tree : Schedule Nat) (distinct : tree.leaves.Nodup) :
    (edges tree).Nodup ∧ (edges tree).length = potential tree ∧
      ∀ first second, (first, second) ∈ edges tree ↔ tree.Before first second := by
  exact ⟨edge_distinct tree distinct, edge_length tree, edge_mem tree⟩

theorem order (required : Nat → Nat → Prop) (input output : Schedule Nat)
    (step : Refines required input output) (distinct : input.leaves.Nodup) :
    potential output ≤ potential input ∧
      (potential output = potential input →
        ∀ first second, output.Before first second ↔ input.Before first second) := by
  have outputDistinct := step.slots.symm.nodup distinct
  have bounded := finite_subset (edges output) (edges input)
    (edge_distinct output outputDistinct)
    (fun pair present => (edge_mem input pair.1 pair.2).mpr
      (step.noNew pair.1 pair.2 ((edge_mem output pair.1 pair.2).mp present)))
  refine ⟨?_, ?_⟩
  · simpa only [edge_length] using bounded.1
  · intro same first second
    constructor
    · exact step.noNew first second
    · intro before
      have lengths : (edges output).length = (edges input).length := by
        simpa only [edge_length] using same
      exact (edge_mem output first second).mp
        (bounded.2 lengths (first, second) ((edge_mem input first second).mpr before))

theorem finite : WellFounded
    (fun output input : Schedule Nat => potential output < potential input) := by
  exact (measure potential).wf

private theorem execute_result (required : Nat → Nat → Prop)
    (round : Schedule Nat → Option (Schedule Nat))
    (sound : ∀ input output, round input = some output → Refines required input output) :
    ∀ input output calls, execute round input = some (output, calls) →
      Refines required input output ∧ calls ≤ potential input + 1 ∧ 0 < calls := by
  intro input
  refine (measure potential).wf.induction
    (C := fun current => ∀ output calls, execute round current = some (output, calls) →
      Refines required current output ∧ calls ≤ potential current + 1 ∧ 0 < calls) input ?_
  intro current ih output calls completed
  rw [execute] at completed
  cases chosen : round current with
  | none =>
      simp only [chosen] at completed
      cases completed
  | some middle =>
      have head := sound current middle chosen
      simp only [chosen] at completed
      by_cases falling : potential middle < potential current
      · simp only [dif_pos falling] at completed
        cases tail : execute round middle with
        | none =>
            simp only [tail] at completed
            cases completed
        | some result =>
            obtain ⟨last, count⟩ := result
            simp only [tail, Option.some.injEq, Prod.mk.injEq] at completed
            obtain ⟨rfl, rfl⟩ := completed
            have rest := ih middle falling last count tail
            refine ⟨compose required current last (.next head (.next rest.1 (.done last))), ?_, ?_⟩
            · omega
            · omega
      · simp only [dif_neg falling] at completed
        by_cases same : potential middle = potential current
        · simp only [if_pos same, Option.some.injEq, Prod.mk.injEq] at completed
          obtain ⟨rfl, rfl⟩ := completed
          exact ⟨head, by omega, by omega⟩
        · simp only [if_neg same] at completed
          cases completed

theorem finish (required : Nat → Nat → Prop)
    (round : Schedule Nat → Option (Schedule Nat))
    (sound : ∀ input output, round input = some output → Refines required input output)
    (input output : Schedule Nat) (calls : Nat)
    (completed : execute round input = some (output, calls))
    (distinct : input.leaves.Nodup) (original : Padded) (choices : Choices) :
    Refines required input output ∧ calls ≤ potential input + 1 ∧ 0 < calls ∧
    output.leaves.Nodup ∧
    (output.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)).Perm
      (input.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)) ∧
    (output.leaves.filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))).Perm
      (input.leaves.filterMap
        (lookup (NullableExpansionAdapter.selectedRows choices original 0))) := by
  have result := execute_result required round sound input output calls completed
  have rows := metadata required input output result.1 distinct original choices
  exact ⟨result.1, result.2.1, result.2.2, rows.1, rows.2.1, rows.2.2⟩

end Hibana.SourceBatchRounds
