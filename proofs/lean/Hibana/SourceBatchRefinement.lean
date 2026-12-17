import Hibana.NullableInactiveArmProposal

set_option autoImplicit false

/-!
Local de-coarsening of an observed Seq/Par candidate. The rewrite
Seq(Par(A,C),B) -> Par(Seq(A,B),C) removes C-to-B edges and adds no edge.
Required edges use the immutable original path and its same cut catalogue,
checked on EVERY literal of C and B, including inactive and Dormant slots.
These are geometry claims, not readiness, ownership, cut admission or capture
completeness. Full checking and alternative-prefix replay remain mandatory.
Native decoding, partitioning and original-predicate extraction are explicit
correspondence obligations.
-/
namespace Hibana.SourceBatchRefinement
open NullableInactiveArmProposal NullableExpansion NullableExpansionWeave

structure Refines (required : Nat → Nat → Prop)
    (input output : Schedule Nat) : Prop where
  slots : output.leaves.Perm input.leaves
  noNew : ∀ first second, output.Before first second → input.Before first second
  retains : ∀ first second, required first second →
    input.Before first second → output.Before first second

inductive Context where
  | hole
  | seqLeft (inner : Context) (right : Schedule Nat)
  | seqRight (left : Schedule Nat) (inner : Context)
  | parLeft (inner : Context) (right : Schedule Nat)
  | parRight (left : Schedule Nat) (inner : Context)

def Context.plug : Context → Schedule Nat → Schedule Nat
  | .hole, tree => tree
  | .seqLeft inner right, tree => .seq (inner.plug tree) right
  | .seqRight left inner, tree => .seq left (inner.plug tree)
  | .parLeft inner right, tree => .par (inner.plug tree) right
  | .parRight left inner, tree => .par left (inner.plug tree)

theorem rotation (a c b : Schedule Nat) (first second : Nat) :
    (Schedule.seq (.par a c) b).Before first second ↔
      (Schedule.par (.seq a b) c).Before first second ∨
        (first ∈ c.leaves ∧ second ∈ b.leaves) := by
  simp only [Schedule.Before, Schedule.leaves, List.mem_append]
  constructor
  · rintro ((ha | hc) | hb | ⟨ha | hc, hb⟩)
    · exact Or.inl (Or.inl (Or.inl ha))
    · exact Or.inl (Or.inr hc)
    · exact Or.inl (Or.inl (Or.inr (Or.inl hb)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨ha, hb⟩)))
    · exact Or.inr ⟨hc, hb⟩
  · rintro (((ha | hb | hab) | hc) | hcb)
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨Or.inl hab.1, hab.2⟩)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (Or.inr ⟨Or.inr hcb.1, hcb.2⟩)

theorem rotate (required : Nat → Nat → Prop) (a c b : Schedule Nat)
    (safe : ∀ first ∈ c.leaves, ∀ second ∈ b.leaves, ¬ required first second) :
    Refines required (.seq (.par a c) b) (.par (.seq a b) c) := by
  constructor
  · simpa only [Schedule.leaves, List.append_assoc] using
      (List.Perm.append_left a.leaves
        (List.perm_append_comm (l₁ := b.leaves) (l₂ := c.leaves)))
  · intro first second edge
    exact (rotation a c b first second).mpr (Or.inl edge)
  · intro first second needed edge
    rcases (rotation a c b first second).mp edge with kept | dropped
    · exact kept
    · exact False.elim (safe first dropped.1 second dropped.2 needed)

theorem release (required : Nat → Nat → Prop) (c b : Schedule Nat)
    (safe : ∀ first ∈ c.leaves, ∀ second ∈ b.leaves, ¬ required first second) :
    Refines required (.seq c b) (.par c b) := by
  constructor
  · exact List.Perm.refl _
  · intro first second edge
    exact edge.elim Or.inl (fun right => Or.inr (Or.inl right))
  · intro first second needed edge
    rcases edge with left | right | cross
    · exact Or.inl left
    · exact Or.inr right
    · exact False.elim (safe first cross.1 second cross.2 needed)

private theorem exact_refines (required : Nat → Nat → Prop)
    (input output : Schedule Nat) (slots : output.leaves.Perm input.leaves)
    (same : ∀ first second, output.Before first second ↔ input.Before first second) :
    Refines required input output :=
  ⟨slots, fun first second edge => (same first second).mp edge,
    fun first second _ edge => (same first second).mpr edge⟩

theorem algebra (required : Nat → Nat → Prop) (a b c : Schedule Nat) :
    Refines required (.seq (.seq a b) c) (.seq a (.seq b c)) ∧
    Refines required (.par (.par a b) c) (.par a (.par b c)) ∧
    Refines required (.par a b) (.par b a) := by
  constructor
  · apply exact_refines
    · simp only [Schedule.leaves, List.append_assoc]
      exact List.Perm.refl _
    · intro first second
      simp only [Schedule.Before, Schedule.leaves, List.mem_append,
        and_or_left, or_and_right, or_assoc, or_left_comm, or_comm]
  · constructor
    · apply exact_refines
      · simp only [Schedule.leaves, List.append_assoc]
        exact List.Perm.refl _
      · intro first second
        simp only [Schedule.Before, or_assoc]
    · apply exact_refines
      · exact List.perm_append_comm
      · intro first second
        simp only [Schedule.Before, or_comm]

private theorem seq_left (required : Nat → Nat → Prop)
    (input output sibling : Schedule Nat) (step : Refines required input output) :
    Refines required (.seq input sibling) (.seq output sibling) := by
  constructor
  · exact step.slots.append_right sibling.leaves
  · intro first second edge
    rcases edge with inner | outer | cross
    · exact Or.inl (step.noNew first second inner)
    · exact Or.inr (Or.inl outer)
    · exact Or.inr (Or.inr ⟨step.slots.mem_iff.mp cross.1, cross.2⟩)
  · intro first second needed edge
    rcases edge with inner | outer | cross
    · exact Or.inl (step.retains first second needed inner)
    · exact Or.inr (Or.inl outer)
    · exact Or.inr (Or.inr ⟨step.slots.mem_iff.mpr cross.1, cross.2⟩)

private theorem seq_right (required : Nat → Nat → Prop)
    (input output sibling : Schedule Nat) (step : Refines required input output) :
    Refines required (.seq sibling input) (.seq sibling output) := by
  constructor
  · exact List.Perm.append_left sibling.leaves step.slots
  · intro first second edge
    rcases edge with outer | inner | cross
    · exact Or.inl outer
    · exact Or.inr (Or.inl (step.noNew first second inner))
    · exact Or.inr (Or.inr ⟨cross.1, step.slots.mem_iff.mp cross.2⟩)
  · intro first second needed edge
    rcases edge with outer | inner | cross
    · exact Or.inl outer
    · exact Or.inr (Or.inl (step.retains first second needed inner))
    · exact Or.inr (Or.inr ⟨cross.1, step.slots.mem_iff.mpr cross.2⟩)

private theorem par_left (required : Nat → Nat → Prop)
    (input output sibling : Schedule Nat) (step : Refines required input output) :
    Refines required (.par input sibling) (.par output sibling) := by
  constructor
  · exact step.slots.append_right sibling.leaves
  · intro first second edge
    exact edge.elim (fun inner => Or.inl (step.noNew first second inner)) Or.inr
  · intro first second needed edge
    exact edge.elim (fun inner => Or.inl (step.retains first second needed inner)) Or.inr

private theorem par_right (required : Nat → Nat → Prop)
    (input output sibling : Schedule Nat) (step : Refines required input output) :
    Refines required (.par sibling input) (.par sibling output) := by
  constructor
  · exact List.Perm.append_left sibling.leaves step.slots
  · intro first second edge
    exact edge.elim Or.inl (fun inner => Or.inr (step.noNew first second inner))
  · intro first second needed edge
    exact edge.elim Or.inl (fun inner => Or.inr (step.retains first second needed inner))

theorem contextual (required : Nat → Nat → Prop)
    (input output : Schedule Nat) (step : Refines required input output)
    (context : Context) :
    Refines required (context.plug input) (context.plug output) := by
  induction context with
  | hole => exact step
  | seqLeft inner sibling ih => exact seq_left required _ _ sibling ih
  | seqRight sibling inner ih => exact seq_right required _ _ sibling ih
  | parLeft inner sibling ih => exact par_left required _ _ sibling ih
  | parRight sibling inner ih => exact par_right required _ _ sibling ih

inductive Steps (required : Nat → Nat → Prop) : Schedule Nat → Schedule Nat → Prop
  | done (tree : Schedule Nat) : Steps required tree tree
  | next {input middle output : Schedule Nat}
      (head : Refines required input middle) (tail : Steps required middle output) :
      Steps required input output

theorem compose (required : Nat → Nat → Prop) (input output : Schedule Nat)
    (steps : Steps required input output) : Refines required input output := by
  induction steps with
  | done tree => exact ⟨List.Perm.refl _, fun _ _ edge => edge, fun _ _ _ edge => edge⟩
  | next head tail ih =>
      exact ⟨ih.slots.trans head.slots,
        fun first second edge => head.noNew first second (ih.noNew first second edge),
        fun first second needed edge =>
          ih.retains first second needed (head.retains first second needed edge)⟩

theorem metadata (required : Nat → Nat → Prop) (input output : Schedule Nat)
    (step : Refines required input output) (distinct : input.leaves.Nodup)
    (original : Padded) (choices : Choices) :
    output.leaves.Nodup ∧
    (output.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)).Perm
      (input.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)) ∧
    (output.leaves.filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))).Perm
      (input.leaves.filterMap
        (lookup (NullableExpansionAdapter.selectedRows choices original 0))) := by
  exact ⟨step.slots.symm.nodup distinct, step.slots.map _, step.slots.filterMap _⟩

def Required (before discharged : Nat → Nat → Bool) (first second : Nat) : Prop :=
  before first second = true ∧ discharged first second = false

def cutGuard (before discharged : Nat → Nat → Bool) (c b : Schedule Nat) : Bool :=
  c.leaves.all fun first => b.leaves.all fun second =>
    !before first second || discharged first second

theorem cut (before discharged : Nat → Nat → Bool) (a c b : Schedule Nat)
    (checked : cutGuard before discharged c b = true) :
    Refines (Required before discharged) (.seq (.par a c) b) (.par (.seq a b) c) ∧
    Refines (Required before discharged) (.seq c b) (.par c b) := by
  have safe : ∀ first ∈ c.leaves, ∀ second ∈ b.leaves,
      ¬ Required before discharged first second := by
    intro first one second two needed
    have checkedPair := List.all_eq_true.mp (List.all_eq_true.mp checked first one) second two
    simp only [needed.1, needed.2, Bool.not_true, Bool.false_or] at checkedPair
    contradiction
  exact ⟨rotate _ a c b safe, release _ c b safe⟩

end Hibana.SourceBatchRefinement
