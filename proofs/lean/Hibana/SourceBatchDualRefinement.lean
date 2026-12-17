import Hibana.SourceBatchRefinement

set_option autoImplicit false

/-!
The opposite-order view swaps Sequence children recursively and retains
Parallel child order. Native reads and writes must implement this exact view;
literal values and the immutable source/path/cut catalogue do not change.
All existing refinement rules apply to the reversed required relation. Their
transport back removes only original candidate edges and retains every old
required edge. Two finite sweeps compose without a global fixed point.
These geometry and metadata claims neither prove a native loop bound nor
promise that any particular unwanted edge is found or a capture is admitted.
-/
namespace Hibana.SourceBatchDualRefinement
open NullableInactiveArmProposal SourceBatchRefinement
open NullableExpansion NullableExpansionWeave

def mirror : Schedule Nat → Schedule Nat
  | .original value => .original value
  | .seq left right => .seq (mirror right) (mirror left)
  | .par left right => .par (mirror left) (mirror right)

private theorem mirror_twice (tree : Schedule Nat) : mirror (mirror tree) = tree := by
  induction tree with
  | original value => rfl
  | seq left right ihLeft ihRight => simp only [mirror, ihLeft, ihRight]
  | par left right ihLeft ihRight => simp only [mirror, ihLeft, ihRight]

private theorem mirror_slots (tree : Schedule Nat) :
    (mirror tree).leaves.Perm tree.leaves := by
  induction tree with
  | original value => exact List.Perm.refl _
  | seq left right ihLeft ihRight =>
      exact (ihRight.append ihLeft).trans List.perm_append_comm
  | par left right ihLeft ihRight => exact ihLeft.append ihRight

private theorem mirror_before (tree : Schedule Nat) (first second : Nat) :
    (mirror tree).Before first second ↔ tree.Before second first := by
  induction tree with
  | original value => rfl
  | seq left right ihLeft ihRight =>
      change ((mirror right).Before first second ∨
        (mirror left).Before first second ∨
        (first ∈ (mirror right).leaves ∧ second ∈ (mirror left).leaves)) ↔
        (left.Before second first ∨ right.Before second first ∨
          (second ∈ left.leaves ∧ first ∈ right.leaves))
      constructor
      · rintro (insideRight | insideLeft | cross)
        · exact Or.inr (Or.inl (ihRight.mp insideRight))
        · exact Or.inl (ihLeft.mp insideLeft)
        · exact Or.inr (Or.inr ⟨(mirror_slots left).mem_iff.mp cross.2,
            (mirror_slots right).mem_iff.mp cross.1⟩)
      · rintro (insideLeft | insideRight | cross)
        · exact Or.inr (Or.inl (ihLeft.mpr insideLeft))
        · exact Or.inl (ihRight.mpr insideRight)
        · exact Or.inr (Or.inr ⟨(mirror_slots right).mem_iff.mpr cross.2,
            (mirror_slots left).mem_iff.mpr cross.1⟩)
  | par left right ihLeft ihRight => exact or_congr ihLeft ihRight

theorem view (tree : Schedule Nat) :
    mirror (mirror tree) = tree ∧ (mirror tree).leaves.Perm tree.leaves ∧
      ∀ first second, (mirror tree).Before first second ↔ tree.Before second first := by
  exact ⟨mirror_twice tree, mirror_slots tree, mirror_before tree⟩

theorem dual (required : Nat → Nat → Prop) (input output : Schedule Nat)
    (step : Refines (fun first second => required second first)
      (mirror input) (mirror output)) :
    Refines required input output := by
  constructor
  · exact (mirror_slots output).symm.trans (step.slots.trans (mirror_slots input))
  · intro first second edge
    exact (mirror_before input second first).mp
      (step.noNew second first ((mirror_before output second first).mpr edge))
  · intro first second needed edge
    exact (mirror_before output second first).mp
      (step.retains second first needed ((mirror_before input second first).mpr edge))

theorem required (before discharged : Nat → Nat → Bool) :
    (∀ first second, Required (fun one two => before two one)
      (fun one two => discharged two one) first second ↔
        Required before discharged second first) ∧
    (∀ left right, cutGuard (fun one two => before two one)
      (fun one two => discharged two one) left right =
        (left.leaves.all fun first => right.leaves.all fun second =>
          !before second first || discharged second first)) := by
  exact ⟨fun _ _ => Iff.rfl, fun _ _ => rfl⟩

theorem both (required : Nat → Nat → Prop) (input middle output : Schedule Nat)
    (forward : Steps required input middle)
    (backward : Steps (fun first second => required second first)
      (mirror middle) (mirror output))
    (distinct : input.leaves.Nodup) (original : Padded) (choices : Choices) :
    Refines required input output ∧ output.leaves.Nodup ∧
    (output.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)).Perm
      (input.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)) ∧
    (output.leaves.filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))).Perm
      (input.leaves.filterMap
        (lookup (NullableExpansionAdapter.selectedRows choices original 0))) := by
  have first := compose required input middle forward
  have second := dual required middle output
    (compose (fun one two => required two one) (mirror middle) (mirror output) backward)
  have complete := compose required input output
    (.next first (.next second (.done output)))
  exact ⟨complete, metadata required input output complete distinct original choices⟩

end Hibana.SourceBatchDualRefinement
