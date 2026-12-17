import Hibana.SourceParallelAncestorChain

set_option autoImplicit false

/-!
Successful finite restoration lists may cover several source-Parallel branches.
A later compatible boundary contains the whole earlier span in one arm or is
disjoint from it. This preserves every already restored inner separation.

Protected intervals require explicit constant classification at every pass.
This preserves their internal relation, not moves across outside blocks. No
source traversal, native storage, readiness or unconditional success is claimed.
-/
namespace Hibana.SourceParallelForest
open EndpointDelegation NullableExpansion NullableExpansionWeave
open NullableInactiveArmProposal SourceParallelRestriction SourceParallelAncestorChain

def LaterCompatible (earlier later : Boundary) : Prop :=
  InOneArm earlier later ∨ earlier.stop ≤ later.start ∨ later.stop ≤ earlier.start

def CompatibleForest : List Boundary → Prop
  | [] => True
  | boundary :: rest =>
      (∀ later ∈ rest, LaterCompatible boundary later) ∧ CompatibleForest rest

theorem a_later_compatible_boundary_classifies_the_whole_earlier_span_uniformly
    (earlier later : Boundary) (compatible : LaterCompatible earlier later) :
    ∃ part : Part, ∀ slot, Inside earlier slot → later.classify slot = part := by
  rcases compatible with contained | before | after
  · rcases the_whole_inner_span_is_classified_into_one_ancestor_arm
      earlier later contained with left | right
    · exact ⟨.left, left⟩
    · exact ⟨.right, right⟩
  · refine ⟨.pre, ?_⟩
    intro slot inside
    exact (the_classifier_is_the_four_native_half_open_ranges later slot).1.mpr
      (Nat.lt_of_lt_of_le inside.2 before)
  · refine ⟨.post, ?_⟩
    intro slot inside
    exact ((the_classifier_is_the_four_native_half_open_ranges later slot).2.2.2).mpr
      (Nat.le_trans after inside.1)

private theorem a_successful_list_preserves_a_common_partition_pair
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

theorem every_processed_parallel_boundary_stays_separated_in_a_successful_forest
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output)
    (compatible : CompatibleForest boundaries) :
    ∀ boundary ∈ boundaries, ∀ first second,
      boundary.classify first = .left → boundary.classify second = .right →
      ¬ output.Before first second ∧ ¬ output.Before second first := by
  revert compatible
  induction chain with
  | done tree =>
      intro _ boundary member
      cases member
  | @step input middle output boundary rest rebuilt tail ih =>
      intro compatible chosen member first second one two
      rcases List.mem_cons.mp member with sameBoundary | later
      · subst chosen
        have leftBounds :=
          ((the_classifier_is_the_four_native_half_open_ranges boundary first).2.1).mp one
        have rightBounds :=
          ((the_classifier_is_the_four_native_half_open_ranges boundary second).2.2.1).mp two
        have firstInside : Inside boundary first :=
          ⟨leftBounds.1, Nat.lt_of_lt_of_le leftBounds.2 boundary.secondBound⟩
        have secondInside : Inside boundary second :=
          ⟨Nat.le_trans boundary.firstBound rightBounds.1, rightBounds.2⟩
        have same : ∀ ancestor ∈ rest,
            ancestor.classify first = ancestor.classify second := by
          intro ancestor ancestorMember
          rcases a_later_compatible_boundary_classifies_the_whole_earlier_span_uniformly
            boundary ancestor (compatible.1 ancestor ancestorMember) with ⟨part, uniform⟩
          exact (uniform first firstInside).trans (uniform second secondInside).symm
        have removed := reconstruction_removes_both_opposite_parallel_arm_relations
          boundary.classify input first second one two
        have absent : ¬ middle.Before first second ∧ ¬ middle.Before second first := by
          simpa only [rebuilt, optionalBefore] using removed
        have forward := a_successful_list_preserves_a_common_partition_pair
          middle output rest tail first second same
        have reverse := a_successful_list_preserves_a_common_partition_pair
          middle output rest tail second first (fun ancestor member => (same ancestor member).symm)
        exact ⟨fun edge => absent.1 (forward.mp edge), fun edge => absent.2 (reverse.mp edge)⟩
      · exact ih compatible.2 chosen later first second one two

theorem a_successful_list_preserves_the_exact_relation_inside_a_protected_interval
    (input output : Schedule Nat) (boundaries : List Boundary)
    (chain : SuccessfulChain input boundaries output) (start stop : Nat)
    (uniform : ∀ boundary ∈ boundaries, ∃ part : Part,
      ∀ slot, start ≤ slot ∧ slot < stop → boundary.classify slot = part)
    (first second : Nat)
    (one : start ≤ first ∧ first < stop) (two : start ≤ second ∧ second < stop) :
    output.Before first second ↔ input.Before first second := by
  apply a_successful_list_preserves_a_common_partition_pair input output boundaries chain
    first second
  intro boundary member
  rcases uniform boundary member with ⟨part, same⟩
  exact (same first one).trans (same second two).symm

end Hibana.SourceParallelForest
