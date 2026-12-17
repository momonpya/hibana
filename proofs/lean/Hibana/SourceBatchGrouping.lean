import Hibana.SourceBatchRefinement

set_option autoImplicit false

/-!
Partition the whole Parallel components on the two sides of a Sequence.
Every component is retained intact. Different groups become Parallel; the
left and right members of one group remain in Sequence. The cross-group
guard is over ALL literal slots with one fixed original path/cut relation.

These are remove-only geometry and metadata results. They do not assert
query readiness, cut stability under selection, or full capture acceptance.
Checked-array decoding, finite component enumeration and grouping emission
remain explicit native correspondence obligations.
-/
namespace Hibana.SourceBatchGrouping
open NullableInactiveArmProposal SourceBatchRefinement
open NullableExpansion NullableExpansionWeave

structure Group where
  left : List (Schedule Nat)
  right : List (Schedule Nat)
  deriving DecidableEq

def parts : Schedule Nat → List (Schedule Nat)
  | .original value => [.original value]
  | .seq left right => [.seq left right]
  | .par left right => parts left ++ parts right

def leaves (components : List (Schedule Nat)) : List Nat :=
  components.flatMap Schedule.leaves

def Before (components : List (Schedule Nat)) (first second : Nat) : Prop :=
  ∃ component ∈ components, component.Before first second

def optionLeaves : Option (Schedule Nat) → List Nat
  | none => []
  | some tree => tree.leaves

def optionBefore : Option (Schedule Nat) → Nat → Nat → Prop
  | none, _, _ => False
  | some tree, first, second => tree.Before first second

def parallel : List (Schedule Nat) → Option (Schedule Nat)
  | [] => none
  | component :: rest => join true (some component) (parallel rest)

def Group.render (group : Group) : Option (Schedule Nat) :=
  join false (parallel group.left) (parallel group.right)

def build : List Group → Option (Schedule Nat)
  | [] => none
  | group :: rest => join true group.render (build rest)

def guarded (before discharged : Nat → Nat → Bool) (groups : List Group) : Bool :=
  groups.all fun one => groups.all fun two =>
    if one = two then true else
      one.left.all fun left => two.right.all fun right =>
        cutGuard before discharged left right

private theorem join_leaves (isParallel : Bool) (left right : Option (Schedule Nat)) :
    optionLeaves (join isParallel left right) = optionLeaves left ++ optionLeaves right := by
  cases left <;> cases right <;> cases isParallel <;>
    simp [join, optionLeaves, Schedule.leaves]

private theorem join_parallel (left right : Option (Schedule Nat)) (first second : Nat) :
    optionBefore (join true left right) first second ↔
      optionBefore left first second ∨ optionBefore right first second := by
  cases left <;> cases right <;> simp [join, optionBefore, Schedule.Before]

private theorem join_sequence (left right : Option (Schedule Nat)) (first second : Nat) :
    optionBefore (join false left right) first second ↔
      optionBefore left first second ∨ optionBefore right first second ∨
        (first ∈ optionLeaves left ∧ second ∈ optionLeaves right) := by
  cases left <;> cases right <;> simp [join, optionBefore, optionLeaves, Schedule.Before]

private theorem parallel_leaves (components : List (Schedule Nat)) :
    optionLeaves (parallel components) = leaves components := by
  induction components with
  | nil => rfl
  | cons component rest ih =>
      rw [parallel, join_leaves]
      change component.leaves ++ optionLeaves (parallel rest) = component.leaves ++ leaves rest
      rw [ih]

private theorem parallel_before (components : List (Schedule Nat)) (first second : Nat) :
    optionBefore (parallel components) first second ↔ Before components first second := by
  induction components with
  | nil => simp [parallel, optionBefore, Before]
  | cons component rest ih =>
      rw [parallel, join_parallel, ih]
      simp only [optionBefore, Before, List.mem_cons]
      constructor
      · rintro (head | ⟨inside, present, edge⟩)
        · exact ⟨component, Or.inl rfl, head⟩
        · exact ⟨inside, Or.inr present, edge⟩
      · rintro ⟨inside, equal | present, edge⟩
        · exact Or.inl (equal ▸ edge)
        · exact Or.inr ⟨inside, present, edge⟩

private theorem parts_leaves (tree : Schedule Nat) : leaves (parts tree) = tree.leaves := by
  induction tree with
  | original value => rfl
  | seq left right => simp [parts, leaves]
  | par left right ihLeft ihRight =>
      change (parts left ++ parts right).flatMap Schedule.leaves = left.leaves ++ right.leaves
      rw [List.flatMap_append]
      change leaves (parts left) ++ leaves (parts right) = left.leaves ++ right.leaves
      rw [ihLeft, ihRight]

private theorem parts_before (tree : Schedule Nat) (first second : Nat) :
    Before (parts tree) first second ↔ tree.Before first second := by
  induction tree with
  | original value => simp [parts, Before]
  | seq left right => simp [parts, Before]
  | par left right ihLeft ihRight =>
      simp only [parts, Before, List.mem_append, Schedule.Before]
      constructor
      · rintro ⟨component, present | present, edge⟩
        · exact Or.inl (ihLeft.mp ⟨component, present, edge⟩)
        · exact Or.inr (ihRight.mp ⟨component, present, edge⟩)
      · rintro (edge | edge)
        · obtain ⟨component, present, kept⟩ := ihLeft.mpr edge
          exact ⟨component, Or.inl present, kept⟩
        · obtain ⟨component, present, kept⟩ := ihRight.mpr edge
          exact ⟨component, Or.inr present, kept⟩

private theorem group_before (group : Group) (first second : Nat) :
    optionBefore group.render first second ↔
      Before group.left first second ∨ Before group.right first second ∨
        (first ∈ leaves group.left ∧ second ∈ leaves group.right) := by
  simp only [Group.render, join_sequence, parallel_before, parallel_leaves]

private theorem build_before (groups : List Group) (first second : Nat) :
    optionBefore (build groups) first second ↔
      ∃ group ∈ groups, Before group.left first second ∨ Before group.right first second ∨
        (first ∈ leaves group.left ∧ second ∈ leaves group.right) := by
  induction groups with
  | nil => simp [build, optionBefore]
  | cons group rest ih =>
      rw [build, join_parallel, group_before, ih]
      constructor
      · rintro (here | ⟨other, present, there⟩)
        · exact ⟨group, List.mem_cons_self, here⟩
        · exact ⟨other, List.mem_cons_of_mem _ present, there⟩
      · rintro ⟨other, membership, there⟩
        rcases List.mem_cons.mp membership with equal | present
        · exact Or.inl (equal ▸ there)
        · exact Or.inr ⟨other, present, there⟩

private theorem build_leaves (groups : List Group) :
    optionLeaves (build groups) = leaves (groups.flatMap fun group => group.left ++ group.right) := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      simp only [build, join_leaves, Group.render, parallel_leaves, ih,
        leaves, List.flatMap_cons, List.flatMap_append]

private theorem group_shuffle (groups : List Group) :
    (groups.flatMap fun group => group.left ++ group.right).Perm
      (groups.flatMap Group.left ++ groups.flatMap Group.right) := by
  induction groups with
  | nil => exact List.Perm.refl _
  | cons group rest ih =>
      simp only [List.flatMap_cons]
      have initial := List.Perm.append_left (group.left ++ group.right) ih
      have middle := (List.perm_append_comm (l₁ := group.right)
        (l₂ := rest.flatMap Group.left)).append_right (rest.flatMap Group.right)
      have rearranged := List.Perm.append_left group.left middle
      exact initial.trans (by simpa only [List.append_assoc] using rearranged)

private theorem component_member (groups : List Group) (side : Group → List (Schedule Nat))
    (tree : Schedule Nat) (permutation : (groups.flatMap side).Perm (parts tree))
    (group : Group) (present : group ∈ groups) (component : Schedule Nat)
    (inside : component ∈ side group) : component ∈ parts tree :=
  permutation.mem_iff.mp (List.mem_flatMap.mpr ⟨group, present, inside⟩)

private theorem leaf_member (groups : List Group) (side : Group → List (Schedule Nat))
    (tree : Schedule Nat) (permutation : (groups.flatMap side).Perm (parts tree))
    (group : Group) (present : group ∈ groups) (slot : Nat)
    (inside : slot ∈ leaves (side group)) : slot ∈ tree.leaves := by
  rw [← parts_leaves tree]
  obtain ⟨component, part, member⟩ := List.mem_flatMap.mp inside
  exact List.mem_flatMap.mpr
    ⟨component, component_member groups side tree permutation group present component part, member⟩

private theorem leaf_group (groups : List Group) (side : Group → List (Schedule Nat))
    (tree : Schedule Nat) (permutation : (groups.flatMap side).Perm (parts tree))
    (slot : Nat) (present : slot ∈ tree.leaves) :
    ∃ group ∈ groups, slot ∈ leaves (side group) := by
  rw [← parts_leaves tree] at present
  obtain ⟨component, part, member⟩ := List.mem_flatMap.mp present
  obtain ⟨group, grouped, inside⟩ := List.mem_flatMap.mp (permutation.mem_iff.mpr part)
  exact ⟨group, grouped, List.mem_flatMap.mpr ⟨component, inside, member⟩⟩

theorem partition (required : Nat → Nat → Prop)
    (left right output : Schedule Nat) (groups : List Group)
    (leftParts : (groups.flatMap Group.left).Perm (parts left))
    (rightParts : (groups.flatMap Group.right).Perm (parts right))
    (safe : ∀ one ∈ groups, ∀ two ∈ groups, one ≠ two →
      ∀ first ∈ leaves one.left, ∀ second ∈ leaves two.right, ¬ required first second)
    (built : build groups = some output) :
    Refines required (.seq left right) output := by
  constructor
  · have componentPerm := (group_shuffle groups).trans (leftParts.append rightParts)
    have slotPerm := componentPerm.flatMap_right Schedule.leaves
    change (leaves (groups.flatMap fun group => group.left ++ group.right)).Perm
      (leaves (parts left ++ parts right)) at slotPerm
    rw [← build_leaves, built] at slotPerm
    have sourceLeaves : leaves (parts left ++ parts right) = (Schedule.seq left right).leaves := by
      change (parts left ++ parts right).flatMap Schedule.leaves = left.leaves ++ right.leaves
      rw [List.flatMap_append]
      change leaves (parts left) ++ leaves (parts right) = left.leaves ++ right.leaves
      rw [parts_leaves, parts_leaves]
    simpa only [sourceLeaves, optionLeaves] using slotPerm
  · intro first second edge
    have inBuild : optionBefore (build groups) first second := by simpa [built, optionBefore] using edge
    obtain ⟨group, present, innerLeft | innerRight | cross⟩ :=
      (build_before groups first second).mp inBuild
    · obtain ⟨component, inside, kept⟩ := innerLeft
      exact Or.inl ((parts_before left first second).mp
        ⟨component, component_member groups Group.left left leftParts group present component inside, kept⟩)
    · obtain ⟨component, inside, kept⟩ := innerRight
      exact Or.inr (Or.inl ((parts_before right first second).mp
        ⟨component, component_member groups Group.right right rightParts group present component inside, kept⟩))
    · exact Or.inr (Or.inr
        ⟨leaf_member groups Group.left left leftParts group present first cross.1,
          leaf_member groups Group.right right rightParts group present second cross.2⟩)
  · intro first second needed edge
    have inBuild : optionBefore (build groups) first second := by
      apply (build_before groups first second).mpr
      rcases edge with innerLeft | innerRight | cross
      · obtain ⟨component, part, kept⟩ := (parts_before left first second).mpr innerLeft
        obtain ⟨group, present, inside⟩ := List.mem_flatMap.mp (leftParts.mem_iff.mpr part)
        exact ⟨group, present, Or.inl ⟨component, inside, kept⟩⟩
      · obtain ⟨component, part, kept⟩ := (parts_before right first second).mpr innerRight
        obtain ⟨group, present, inside⟩ := List.mem_flatMap.mp (rightParts.mem_iff.mpr part)
        exact ⟨group, present, Or.inr (Or.inl ⟨component, inside, kept⟩)⟩
      · obtain ⟨one, inOne, firstIn⟩ := leaf_group groups Group.left left leftParts first cross.1
        obtain ⟨two, inTwo, secondIn⟩ := leaf_group groups Group.right right rightParts second cross.2
        by_cases same : one = two
        · exact ⟨one, inOne, Or.inr (Or.inr ⟨firstIn, same ▸ secondIn⟩)⟩
        · exact False.elim (safe one inOne two inTwo same first firstIn second secondIn needed)
    simpa [built, optionBefore] using inBuild

theorem cut (before discharged : Nat → Nat → Bool)
    (left right output : Schedule Nat) (groups : List Group)
    (leftParts : (groups.flatMap Group.left).Perm (parts left))
    (rightParts : (groups.flatMap Group.right).Perm (parts right))
    (checked : guarded before discharged groups = true)
    (built : build groups = some output)
    (distinct : (Schedule.seq left right).leaves.Nodup)
    (original : Padded) (choices : Choices) :
    Refines (Required before discharged) (.seq left right) output ∧
    output.leaves.Nodup ∧
    (output.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)).Perm
      ((Schedule.seq left right).leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)) ∧
    (output.leaves.filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))).Perm
      ((Schedule.seq left right).leaves.filterMap
        (lookup (NullableExpansionAdapter.selectedRows choices original 0))) := by
  have safe : ∀ one ∈ groups, ∀ two ∈ groups, one ≠ two →
      ∀ first ∈ leaves one.left, ∀ second ∈ leaves two.right,
        ¬ Required before discharged first second := by
    intro one inOne two inTwo different first firstIn second secondIn needed
    have pair := List.all_eq_true.mp (List.all_eq_true.mp checked one inOne) two inTwo
    simp only [different, ↓reduceIte] at pair
    obtain ⟨leftPart, leftIn, firstInPart⟩ := List.mem_flatMap.mp firstIn
    obtain ⟨rightPart, rightIn, secondInPart⟩ := List.mem_flatMap.mp secondIn
    have componentCheck := List.all_eq_true.mp (List.all_eq_true.mp pair leftPart leftIn) rightPart rightIn
    have literalCheck := List.all_eq_true.mp
      (List.all_eq_true.mp componentCheck first firstInPart) second secondInPart
    simp only [needed.1, needed.2, Bool.not_true, Bool.false_or] at literalCheck
    contradiction
  have refinement := partition (Required before discharged) left right output groups
    leftParts rightParts safe built
  exact ⟨refinement, metadata _ _ _ refinement distinct original choices⟩

def merge (labels : Nat → Nat) (edge : Nat × Nat) (index : Nat) : Nat :=
  if labels index = max (labels edge.1) (labels edge.2) then
    min (labels edge.1) (labels edge.2)
  else labels index

def scan (safe : Nat → Nat → Bool) : List (Nat × Nat) → (Nat → Nat) → Nat → Nat
  | [], labels => labels
  | edge :: rest, labels =>
      scan safe rest (if safe edge.1 edge.2 then labels else merge labels edge)

private theorem merge_preserves (labels : Nat → Nat) (edge : Nat × Nat)
    (first second : Nat) (same : labels first = labels second) :
    merge labels edge first = merge labels edge second := by
  simp only [merge, same]

private theorem merge_joins (labels : Nat → Nat) (edge : Nat × Nat) :
    merge labels edge edge.1 = merge labels edge edge.2 := by
  rcases Nat.le_total (labels edge.1) (labels edge.2) with order | order
  · simp [merge, Nat.min_eq_left order, Nat.max_eq_right order]
  · simp [merge, Nat.min_eq_right order, Nat.max_eq_left order]

private theorem scan_preserves (safe : Nat → Nat → Bool) (edges : List (Nat × Nat))
    (labels : Nat → Nat) (first second : Nat) (same : labels first = labels second) :
    scan safe edges labels first = scan safe edges labels second := by
  induction edges generalizing labels with
  | nil => exact same
  | cons edge rest ih =>
      cases decision : safe edge.1 edge.2 with
      | false =>
          simpa only [scan, decision, Bool.false_eq_true, ite_false] using
            (ih (merge labels edge) (merge_preserves labels edge first second same))
      | true =>
          simpa only [scan, decision, ite_true] using ih labels same

private theorem scan_joins (safe : Nat → Nat → Bool) (edges : List (Nat × Nat))
    (labels : Nat → Nat) (edge : Nat × Nat) (present : edge ∈ edges)
    (rejected : safe edge.1 edge.2 = false) :
    scan safe edges labels edge.1 = scan safe edges labels edge.2 := by
  induction edges generalizing labels with
  | nil => simp at present
  | cons head rest ih =>
      rcases List.mem_cons.mp present with same | after
      · subst head
        simpa only [scan, rejected, Bool.false_eq_true, ite_false] using
          scan_preserves safe rest (merge labels edge) edge.1 edge.2 (merge_joins labels edge)
      · cases decision : safe head.1 head.2 with
        | false =>
            simpa only [scan, decision, Bool.false_eq_true, ite_false] using
              (ih (merge labels head) after)
        | true =>
            simpa only [scan, decision, ite_true] using ih labels after

theorem labels (safe : Nat → Nat → Bool) (edges : List (Nat × Nat)) (initial : Nat → Nat) :
    (∀ first second, initial first = initial second →
      scan safe edges initial first = scan safe edges initial second) ∧
    (∀ first second, (first, second) ∈ edges →
      scan safe edges initial first ≠ scan safe edges initial second → safe first second = true) := by
  constructor
  · exact scan_preserves safe edges initial
  · intro first second present different
    cases decision : safe first second with
    | false =>
        exact False.elim (different (scan_joins safe edges initial (first, second) present decision))
    | true => rfl

def connectors (sizes : Nat × Nat) : Nat :=
  (sizes.1 - 1) + (sizes.2 - 1) + if sizes.1 = 0 ∨ sizes.2 = 0 then 0 else 1

private theorem connector_one (sizes : Nat × Nat) (positive : 0 < sizes.1 + sizes.2) :
    connectors sizes + 1 = sizes.1 + sizes.2 := by
  simp only [connectors]
  split <;> omega

private theorem connector_sum (groups : List (Nat × Nat))
    (positive : ∀ group ∈ groups, 0 < group.1 + group.2) :
    (groups.map connectors).sum + groups.length = (groups.map fun group => group.1 + group.2).sum := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      have head := connector_one group (positive group List.mem_cons_self)
      have tail := ih (fun group present => positive group (List.mem_cons_of_mem _ present))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem storage (groups : List (Nat × Nat)) (nonempty : groups ≠ [])
    (positive : ∀ group ∈ groups, 0 < group.1 + group.2) (literals : Nat)
    (atLeastTwo : 2 ≤ (groups.map fun group => group.1 + group.2).sum)
    (within : (groups.map fun group => group.1 + group.2).sum ≤ literals) :
    (groups.map connectors).sum + (groups.length - 1) =
      (groups.map fun group => group.1 + group.2).sum - 1 ∧
    literals + literals + literals + (literals - 1) + (literals - 1) ≤
      3 * (2 * literals - 1) := by
  have total := connector_sum groups positive
  have lengthPositive : 0 < groups.length := by
    cases groups with
    | nil => exact False.elim (nonempty rfl)
    | cons group rest => simp
  constructor <;> omega

end Hibana.SourceBatchGrouping
