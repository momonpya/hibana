import Hibana.SourceParallelRestriction

set_option autoImplicit false

/-!
Finite successful composition of the established four-range reconstruction.
The logical chain records actual nonempty pass results, not checker acceptance
or a runtime allocation. Containing Parallel ancestors preserve the inner
span's exact induced relation and therefore cannot restore removed inner edges.

Source-edge preservation uses one common Source and genuine context/par
witnesses for every boundary. No arbitrary Rust index extraction, whole
Unfolded/Source equality, skipped-context safety, timing or admission is claimed.
-/
namespace Hibana.SourceParallelAncestorChain
open EndpointDelegation NullableExpansion NullableExpansionWeave
open NullableInactiveArmProposal SourceParallelRestriction

inductive SuccessfulChain : Schedule Nat → List Boundary → Schedule Nat → Prop
  | done (tree : Schedule Nat) : SuccessfulChain tree [] tree
  | step {input middle output : Schedule Nat} {boundary : Boundary} {rest : List Boundary}
      (rebuilt : rebuild boundary.classify input = some middle)
      (tail : SuccessfulChain middle rest output) :
      SuccessfulChain input (boundary :: rest) output

theorem successful_chain_keeps_every_original_slot_without_duplication
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) (distinct : input.leaves.Nodup) :
    output.leaves.Perm input.leaves ∧ output.leaves.Nodup := by
  revert distinct
  induction chain with
  | done tree =>
      intro distinct
      exact ⟨List.Perm.refl _, distinct⟩
  | @step input middle output boundary rest rebuilt tail ih =>
      intro distinct
      have step := reconstruction_keeps_every_original_slot_without_duplication
        boundary.classify input distinct
      have kept : middle.leaves.Perm input.leaves ∧ middle.leaves.Nodup := by
        simpa only [rebuilt, optionalLeaves] using step
      have later := ih kept.2
      exact ⟨later.1.trans kept.1, later.2⟩

theorem successful_chain_preserves_all_full_layout_tokens_and_contexts
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) (distinct : input.leaves.Nodup)
    (original : Padded) :
    (output.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)).Perm
      (input.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)) := by
  exact (successful_chain_keeps_every_original_slot_without_duplication
    input output boundaries chain distinct).1.map _

theorem successful_chain_keeps_the_same_original_selected_occurrences
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) (distinct : input.leaves.Nodup)
    (original : Padded) (choices : Choices) :
    (output.leaves.filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))).Perm
    (input.leaves.filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))) := by
  exact (successful_chain_keeps_every_original_slot_without_duplication
    input output boundaries chain distinct).1.filterMap _

def Inside (boundary : Boundary) (slot : Nat) : Prop :=
  boundary.start ≤ slot ∧ slot < boundary.stop

def InOneArm (inner outer : Boundary) : Prop :=
  (outer.start ≤ inner.start ∧ inner.stop ≤ outer.split) ∨
  (outer.split ≤ inner.start ∧ inner.stop ≤ outer.stop)

def NestedFrom (inner : Boundary) : List Boundary → Prop
  | [] => True
  | outer :: rest => InOneArm inner outer ∧ NestedFrom outer rest

theorem the_whole_inner_span_is_classified_into_one_ancestor_arm
    (inner outer : Boundary) (contained : InOneArm inner outer) :
    (∀ slot, Inside inner slot → outer.classify slot = .left) ∨
      (∀ slot, Inside inner slot → outer.classify slot = .right) := by
  rcases contained with ⟨start, stop⟩ | ⟨start, stop⟩
  · left
    intro slot inside
    apply ((the_classifier_is_the_four_native_half_open_ranges outer slot).2.1).mpr
    exact ⟨Nat.le_trans start inside.1, Nat.lt_of_lt_of_le inside.2 stop⟩
  · right
    intro slot inside
    apply ((the_classifier_is_the_four_native_half_open_ranges outer slot).2.2.1).mpr
    exact ⟨Nat.le_trans start inside.1, Nat.lt_of_lt_of_le inside.2 stop⟩

private theorem inside_outer_of_one_arm (inner outer : Boundary) (slot : Nat)
    (contained : InOneArm inner outer) (inside : Inside inner slot) :
    Inside outer slot := by
  rcases contained with ⟨start, stop⟩ | ⟨start, stop⟩
  · exact ⟨Nat.le_trans start inside.1,
      Nat.lt_of_lt_of_le inside.2 (Nat.le_trans stop outer.secondBound)⟩
  · exact ⟨Nat.le_trans outer.firstBound (Nat.le_trans start inside.1),
      Nat.lt_of_lt_of_le inside.2 stop⟩

private theorem inner_pair_has_same_ancestor_classifier
    (inner outer : Boundary) (first second : Nat)
    (contained : InOneArm inner outer) (one : Inside inner first) (two : Inside inner second) :
    outer.classify first = outer.classify second := by
  rcases the_whole_inner_span_is_classified_into_one_ancestor_arm inner outer contained with
      left | right
  · exact (left first one).trans (left second two).symm
  · exact (right first one).trans (right second two).symm

private theorem nested_classifiers_agree
    (inner : Boundary) (ancestors : List Boundary) (first second : Nat)
    (nested : NestedFrom inner ancestors) (one : Inside inner first) (two : Inside inner second) :
    ∀ outer ∈ ancestors, outer.classify first = outer.classify second := by
  induction ancestors generalizing inner with
  | nil =>
      intro outer member
      cases member
  | cons next rest ih =>
      intro outer member
      rcases List.mem_cons.mp member with same | later
      · subst outer
        exact inner_pair_has_same_ancestor_classifier inner next first second nested.1 one two
      · exact ih next nested.2
          (inside_outer_of_one_arm inner next first nested.1 one)
          (inside_outer_of_one_arm inner next second nested.1 two) outer later

private theorem successful_chain_preserves_common_partition
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) (first second : Nat)
    (same : ∀ boundary ∈ boundaries, boundary.classify first = boundary.classify second) :
    output.Before first second ↔ input.Before first second := by
  revert same
  induction chain with
  | done tree =>
      intro _
      rfl
  | @step input middle output boundary rest rebuilt tail ih =>
      intro same
      have step := reconstruction_keeps_each_regions_induced_before_relation
        boundary.classify input first second (same boundary List.mem_cons_self)
      have middleRelation : middle.Before first second ↔ input.Before first second := by
        simpa only [rebuilt, optionalBefore] using step
      have later : ∀ ancestor ∈ rest,
          ancestor.classify first = ancestor.classify second := by
        intro ancestor member
        exact same ancestor (List.mem_cons.mpr (Or.inr member))
      exact (ih later).trans middleRelation

theorem the_ancestor_chain_preserves_the_inner_induced_before_relation
    (inner : Boundary) (ancestors : List Boundary) (input output : Schedule Nat)
    (chain : SuccessfulChain input ancestors output) (nested : NestedFrom inner ancestors)
    (first second : Nat) (one : Inside inner first) (two : Inside inner second) :
    output.Before first second ↔ input.Before first second := by
  exact successful_chain_preserves_common_partition input output ancestors chain first second
    (nested_classifiers_agree inner ancestors first second nested one two)

theorem both_inner_opposite_arm_relations_stay_absent_through_the_ancestor_chain
    (inner : Boundary) (ancestors : List Boundary) (input output : Schedule Nat)
    (chain : SuccessfulChain input (inner :: ancestors) output)
    (nested : NestedFrom inner ancestors) (first second : Nat)
    (one : inner.classify first = .left) (two : inner.classify second = .right) :
    ¬ output.Before first second ∧ ¬ output.Before second first := by
  cases chain with
  | @step input middle output boundary rest rebuilt tail =>
      have leftBounds :=
        ((the_classifier_is_the_four_native_half_open_ranges inner first).2.1).mp one
      have rightBounds :=
        ((the_classifier_is_the_four_native_half_open_ranges inner second).2.2.1).mp two
      have firstInside : Inside inner first :=
        ⟨leftBounds.1, Nat.lt_of_lt_of_le leftBounds.2 inner.secondBound⟩
      have secondInside : Inside inner second :=
        ⟨Nat.le_trans inner.firstBound rightBounds.1, rightBounds.2⟩
      have removed := reconstruction_removes_both_opposite_parallel_arm_relations
        inner.classify input first second one two
      have absent : ¬ middle.Before first second ∧ ¬ middle.Before second first := by
        simpa only [rebuilt, optionalBefore] using removed
      have forward := the_ancestor_chain_preserves_the_inner_induced_before_relation
        inner ancestors middle output tail nested first second firstInside secondInside
      have reverse := the_ancestor_chain_preserves_the_inner_induced_before_relation
        inner ancestors middle output tail nested second first secondInside firstInside
      exact ⟨fun edge => absent.1 (forward.mp edge), fun edge => absent.2 (reverse.mp edge)⟩

def GenuineSourceBoundary (source : Source) (boundary : Boundary) : Prop :=
  ∃ (outer : RetainedBorrowSuccessor.Context) (left right : Source),
    source = outer.plug (.par left right) ∧ boundary = sourceBoundary outer left right

def RetainsRequired (source : Source) (discharged : Nat → Nat → Bool)
    (tree : Schedule Nat) : Prop :=
  ∀ first second, source.before first second = true →
    discharged first second = false → tree.Before first second

theorem successful_chain_retains_every_required_original_source_edge
    (source : Source) (discharged : Nat → Nat → Bool)
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output)
    (witnesses : ∀ boundary ∈ boundaries, GenuineSourceBoundary source boundary)
    (retained : RetainsRequired source discharged input) :
    RetainsRequired source discharged output := by
  revert retained
  revert witnesses
  induction chain with
  | done tree =>
      intro _ retained
      exact retained
  | @step input middle output boundary rest rebuilt tail ih =>
      intro witnesses retained
      rcases witnesses boundary List.mem_cons_self with
        ⟨outer, left, right, sameSource, sameBoundary⟩
      have next : RetainsRequired source discharged middle := by
        intro first second sourceEdge required
        have original : ∀ before after,
            (outer.plug (.par left right)).before before after = true →
            discharged before after = false → input.Before before after := by
          intro before after edge needed
          exact retained before after (by simpa only [sameSource] using edge) needed
        have kept := reconstruction_retains_every_required_original_source_edge
          outer left right input discharged original first second
          (by simpa only [sameSource] using sourceEdge) required
        have actual : rebuild (sourceBoundary outer left right).classify input = some middle := by
          simpa only [sameBoundary] using rebuilt
        simpa only [actual, optionalBefore] using kept
      have remaining : ∀ ancestor ∈ rest, GenuineSourceBoundary source ancestor := by
        intro ancestor member
        exact witnesses ancestor (List.mem_cons.mpr (Or.inr member))
      exact ih remaining next

private theorem successful_chain_keeps_node_count
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) :
    nodeCount output = nodeCount input := by
  induction chain with
  | done tree => rfl
  | @step input middle output boundary rest rebuilt tail ih =>
      exact ih.trans
        (reconstruction_fits_the_original_node_and_result_map_capacity
          boundary.classify input middle rebuilt).1

theorem each_successful_nonempty_chain_fits_the_original_node_and_map_capacity
    (input output : Schedule Nat) (boundary : Boundary) (rest : List Boundary)
    (chain : SuccessfulChain input (boundary :: rest) output)
    (cachedEntries : Nat) (cacheBound : cachedEntries ≤ input.leaves.length) :
    nodeCount output = nodeCount input ∧
      3 * nodeCount output ≤ 6 * input.leaves.length ∧
      nodeCount output ≤ 2 * input.leaves.length ∧
      2 * cachedEntries + 2 * input.leaves.length ≤ 4 * input.leaves.length := by
  cases chain with
  | @step input middle output boundary rest rebuilt tail =>
      have first := reconstruction_fits_the_original_node_and_result_map_capacity
        boundary.classify input middle rebuilt
      have same : nodeCount output = nodeCount input :=
        (successful_chain_keeps_node_count middle output rest tail).trans first.1
      refine ⟨same, ?_, ?_, ?_⟩
      · rw [same]
        simpa only [first.1] using first.2.1
      · rw [same]
        exact first.2.2
      · calc
          2 * cachedEntries + 2 * input.leaves.length ≤
              2 * input.leaves.length + 2 * input.leaves.length :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 cacheBound) _
          _ = (2 + 2) * input.leaves.length := (Nat.add_mul 2 2 _).symm
          _ = 4 * input.leaves.length := rfl

end Hibana.SourceParallelAncestorChain
