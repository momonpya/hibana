import Hibana.NullableInactiveArmProposal
import Hibana.RetainedBorrowSuccessor

set_option autoImplicit false

/-!
Restriction of an observed Original/Seq/Par proposal to the four literal-slot
regions of an actual checked source Parallel. The selected occurrence table,
full layout tokens, dormant slots and original invocation contexts are read
unchanged. Empty restrictions disappear; a surviving sole child is reused.

The reconstruction prefix ; (left | right) ; suffix preserves each region's
induced relation and removes every opposite-arm edge. It can add outer
prefix/suffix edges, so it is NOT claimed to be an unconditional weakening.
Required source edges are retained using the established strict-source-order
and nested-source-Parallel theorems. Ownership normalization, nullable cuts,
prospective history queries and the complete record interpreter remain the
unchanged final acceptance gate.

The indexed native boundary must decode to the actual Source.par context
used below. Raw integer triples, guessed source positions, LayoutCut and
Choice nodes are not certificates. The postorder pass theorem covers the
checked Original/Seq/Par decoder, not arbitrary Rust byte extraction.
-/
namespace Hibana.SourceParallelRestriction
open EndpointDelegation NullableExpansion NullableExpansionWeave
open NullableInactiveArmProposal

def optionalLeaves {α : Type} : Option (Schedule α) → List α
  | none => []
  | some tree => tree.leaves

def optionalBefore {α : Type} : Option (Schedule α) → α → α → Prop
  | none, _, _ => False
  | some tree, first, second => tree.Before first second

def restrict (keep : Nat → Bool) (tree : Schedule Nat) : Option (Schedule Nat) :=
  tree.erase fun slot => if keep slot then some slot else none

private theorem join_leaves {α : Type} (parallel : Bool)
    (left right : Option (Schedule α)) :
    optionalLeaves (join parallel left right) = optionalLeaves left ++ optionalLeaves right := by
  cases left <;> cases right <;> cases parallel <;>
    simp [join, optionalLeaves, Schedule.leaves]

private theorem join_before {α : Type} (parallel : Bool)
    (left right : Option (Schedule α)) (first second : α) :
    optionalBefore (join parallel left right) first second ↔
      optionalBefore left first second ∨ optionalBefore right first second ∨
        (parallel = false ∧ first ∈ optionalLeaves left ∧ second ∈ optionalLeaves right) := by
  cases left <;> cases right <;> cases parallel <;>
    simp [join, optionalBefore, optionalLeaves, Schedule.Before]

private theorem before_members {α : Type} (tree : Schedule α) (first second : α)
    (before : tree.Before first second) : first ∈ tree.leaves ∧ second ∈ tree.leaves := by
  induction tree with
  | original => exact False.elim before
  | seq left right ihl ihr =>
      rcases before with earlier | later | between
      · have both := ihl earlier
        exact ⟨List.mem_append_left _ both.1, List.mem_append_left _ both.2⟩
      · have both := ihr later
        exact ⟨List.mem_append_right _ both.1, List.mem_append_right _ both.2⟩
      · exact ⟨List.mem_append_left _ between.1, List.mem_append_right _ between.2⟩
  | par left right ihl ihr =>
      rcases before with earlier | later
      · have both := ihl earlier
        exact ⟨List.mem_append_left _ both.1, List.mem_append_left _ both.2⟩
      · have both := ihr later
        exact ⟨List.mem_append_right _ both.1, List.mem_append_right _ both.2⟩

theorem restriction_keeps_exactly_the_filtered_literal_slots
    (keep : Nat → Bool) (tree : Schedule Nat) :
    optionalLeaves (restrict keep tree) = tree.leaves.filter keep := by
  induction tree with
  | original slot => cases kept : keep slot <;> simp [restrict, Schedule.erase, kept, optionalLeaves, Schedule.leaves]
  | seq left right ihl ihr =>
      change optionalLeaves (join false (restrict keep left) (restrict keep right)) = _
      rw [join_leaves, ihl, ihr]
      simp [Schedule.leaves, List.filter_append]
  | par left right ihl ihr =>
      change optionalLeaves (join true (restrict keep left) (restrict keep right)) = _
      rw [join_leaves, ihl, ihr]
      simp [Schedule.leaves, List.filter_append]

theorem restriction_preserves_the_exact_induced_before_relation
    (keep : Nat → Bool) (tree : Schedule Nat) (first second : Nat) :
    optionalBefore (restrict keep tree) first second ↔
      tree.Before first second ∧ keep first = true ∧ keep second = true := by
  induction tree with
  | original slot =>
      cases kept : keep slot <;>
        simp [restrict, Schedule.erase, kept, optionalBefore, Schedule.Before]
  | seq left right ihl ihr =>
      change optionalBefore (join false (restrict keep left) (restrict keep right)) first second ↔ _
      rw [join_before, ihl, ihr,
        restriction_keeps_exactly_the_filtered_literal_slots,
        restriction_keeps_exactly_the_filtered_literal_slots]
      simp only [List.mem_filter, true_and, Schedule.Before]
      constructor
      · rintro (⟨edge, one, two⟩ | ⟨edge, one, two⟩ | ⟨⟨one, keepOne⟩, ⟨two, keepTwo⟩⟩)
        · exact ⟨Or.inl edge, one, two⟩
        · exact ⟨Or.inr (Or.inl edge), one, two⟩
        · exact ⟨Or.inr (Or.inr ⟨one, two⟩), keepOne, keepTwo⟩
      · rintro ⟨edge, one, two⟩
        rcases edge with leftEdge | rightEdge | between
        · exact Or.inl ⟨leftEdge, one, two⟩
        · exact Or.inr (Or.inl ⟨rightEdge, one, two⟩)
        · exact Or.inr (Or.inr ⟨⟨between.1, one⟩, ⟨between.2, two⟩⟩)
  | par left right ihl ihr =>
      change optionalBefore (join true (restrict keep left) (restrict keep right)) first second ↔ _
      rw [join_before, ihl, ihr]
      simp only [Bool.true_eq_false, false_and, or_false, Schedule.Before]
      constructor
      · rintro (⟨edge, one, two⟩ | ⟨edge, one, two⟩)
        · exact ⟨Or.inl edge, one, two⟩
        · exact ⟨Or.inr edge, one, two⟩
      · rintro ⟨edge, one, two⟩
        rcases edge with leftEdge | rightEdge
        · exact Or.inl ⟨leftEdge, one, two⟩
        · exact Or.inr ⟨rightEdge, one, two⟩

inductive Part where
  | pre | left | right | post
  deriving Repr, DecidableEq

def Part.rank : Part → Nat
  | .pre => 0 | .left => 1 | .right => 2 | .post => 3

def Part.Before : Part → Part → Prop
  | .pre, .left | .pre, .right | .pre, .post | .left, .post | .right, .post => True
  | _, _ => False

def pick (part : Part) (classify : Nat → Part) (slot : Nat) : Bool :=
  decide (classify slot = part)

def rebuild (classify : Nat → Part) (tree : Schedule Nat) : Option (Schedule Nat) :=
  join false
    (join false (restrict (pick .pre classify) tree)
      (join true (restrict (pick .left classify) tree) (restrict (pick .right classify) tree)))
    (restrict (pick .post classify) tree)

private def grouped (classify : Nat → Part) (slots : List Nat) : List Nat :=
  slots.filter (pick .pre classify) ++
    slots.filter (pick .left classify) ++
    slots.filter (pick .right classify) ++
    slots.filter (pick .post classify)

private theorem rebuild_leaves (classify : Nat → Part) (tree : Schedule Nat) :
    optionalLeaves (rebuild classify tree) = grouped classify tree.leaves := by
  simp only [rebuild, join_leaves, restriction_keeps_exactly_the_filtered_literal_slots,
    grouped, List.append_assoc]

private theorem grouped_permutation (classify : Nat → Part) (slots : List Nat) :
    (grouped classify slots).Perm slots := by
  induction slots with
  | nil => simp [grouped]
  | cons head rest ih =>
      have moved (before after : List Nat) :
          (before ++ head :: after).Perm (head :: (before ++ after)) := List.perm_middle
      cases part : classify head with
      | pre => simpa [grouped, pick, part, List.append_assoc] using List.Perm.cons head ih
      | left =>
          have step : (rest.filter (pick .pre classify) ++
              head :: (rest.filter (pick .left classify) ++ rest.filter (pick .right classify) ++
                rest.filter (pick .post classify))).Perm (head :: grouped classify rest) := by
            simpa only [grouped, List.append_assoc] using
              moved (rest.filter (pick .pre classify))
                (rest.filter (pick .left classify) ++ rest.filter (pick .right classify) ++
                  rest.filter (pick .post classify))
          have perm := step.trans (List.Perm.cons head ih)
          simpa [grouped, pick, part, List.append_assoc] using perm
      | right =>
          have step : ((rest.filter (pick .pre classify) ++ rest.filter (pick .left classify)) ++
              head :: (rest.filter (pick .right classify) ++ rest.filter (pick .post classify))).Perm
                (head :: grouped classify rest) := by
            simpa only [grouped, List.append_assoc] using
              moved (rest.filter (pick .pre classify) ++ rest.filter (pick .left classify))
                (rest.filter (pick .right classify) ++ rest.filter (pick .post classify))
          have perm := step.trans (List.Perm.cons head ih)
          simpa [grouped, pick, part, List.append_assoc] using perm
      | post =>
          have step : ((rest.filter (pick .pre classify) ++ rest.filter (pick .left classify) ++
              rest.filter (pick .right classify)) ++ head :: rest.filter (pick .post classify)).Perm
                (head :: grouped classify rest) := by
            simpa only [grouped, List.append_assoc] using
              moved (rest.filter (pick .pre classify) ++ rest.filter (pick .left classify) ++
                rest.filter (pick .right classify)) (rest.filter (pick .post classify))
          have perm := step.trans (List.Perm.cons head ih)
          simpa [grouped, pick, part, List.append_assoc] using perm

private theorem perm_nodup {α : Type} {one two : List α}
    (same : one.Perm two) (distinct : one.Nodup) : two.Nodup := by
  induction same with
  | nil => exact List.nodup_nil
  | @cons head before after same ih =>
      have fields := List.nodup_cons.mp distinct
      exact List.nodup_cons.mpr
        ⟨fun present => fields.1 (same.mem_iff.mpr present), ih fields.2⟩
  | swap first second rest =>
      have one := List.nodup_cons.mp distinct
      have two := List.nodup_cons.mp one.2
      apply List.nodup_cons.mpr
      constructor
      · intro present
        rcases List.mem_cons.mp present with same | after
        · exact one.1 (List.mem_cons.mpr (Or.inl same.symm))
        · exact two.1 after
      · exact List.nodup_cons.mpr
          ⟨fun present => one.1 (List.mem_cons.mpr (Or.inr present)), two.2⟩
  | trans first second ihFirst ihSecond => exact ihSecond (ihFirst distinct)

theorem reconstruction_keeps_every_original_slot_without_duplication
    (classify : Nat → Part) (tree : Schedule Nat) (distinct : tree.leaves.Nodup) :
    (optionalLeaves (rebuild classify tree)).Perm tree.leaves ∧
      (optionalLeaves (rebuild classify tree)).Nodup := by
  have same : (optionalLeaves (rebuild classify tree)).Perm tree.leaves := by
    rw [rebuild_leaves]
    exact grouped_permutation classify tree.leaves
  exact ⟨same, perm_nodup same.symm distinct⟩

theorem reconstruction_preserves_all_full_layout_tokens_and_contexts
    (classify : Nat → Part) (tree : Schedule Nat) (original : Padded) :
    ((optionalLeaves (rebuild classify tree)).map fun slot =>
      (slot, lookup (layoutRows original 0) slot)).Perm
    (tree.leaves.map fun slot => (slot, lookup (layoutRows original 0) slot)) := by
  rw [rebuild_leaves]
  exact (grouped_permutation classify tree.leaves).map _

theorem reconstruction_keeps_the_same_original_selected_occurrences
    (classify : Nat → Part) (tree : Schedule Nat) (original : Padded) (choices : Choices) :
    ((optionalLeaves (rebuild classify tree)).filterMap
      (lookup (NullableExpansionAdapter.selectedRows choices original 0))).Perm
    (tree.leaves.filterMap (lookup (NullableExpansionAdapter.selectedRows choices original 0))) := by
  rw [rebuild_leaves]
  exact (grouped_permutation classify tree.leaves).filterMap _

theorem reconstruction_has_exactly_the_stated_relation
    (classify : Nat → Part) (tree : Schedule Nat) (first second : Nat) :
    optionalBefore (rebuild classify tree) first second ↔
      (tree.Before first second ∧ classify first = classify second) ∨
      (first ∈ tree.leaves ∧ second ∈ tree.leaves ∧
        Part.Before (classify first) (classify second)) := by
  simp only [rebuild, join_before, join_leaves,
    restriction_preserves_the_exact_induced_before_relation,
    restriction_keeps_exactly_the_filtered_literal_slots, List.mem_append, List.mem_filter]
  cases one : classify first <;> cases two : classify second <;>
    simp [pick, one, two, Part.Before]

theorem reconstruction_keeps_each_regions_induced_before_relation
    (classify : Nat → Part) (tree : Schedule Nat) (first second : Nat)
    (same : classify first = classify second) :
    optionalBefore (rebuild classify tree) first second ↔ tree.Before first second := by
  rw [reconstruction_has_exactly_the_stated_relation, same]
  cases classify second <;> simp [Part.Before]

theorem reconstruction_removes_both_opposite_parallel_arm_relations
    (classify : Nat → Part) (tree : Schedule Nat) (first second : Nat)
    (one : classify first = .left) (two : classify second = .right) :
    ¬ optionalBefore (rebuild classify tree) first second ∧
      ¬ optionalBefore (rebuild classify tree) second first := by
  simp [reconstruction_has_exactly_the_stated_relation, one, two, Part.Before]

structure Boundary where
  start : Nat
  split : Nat
  stop : Nat
  firstBound : start ≤ split
  secondBound : split ≤ stop

def Boundary.classify (boundary : Boundary) (slot : Nat) : Part :=
  if slot < boundary.start then .pre
  else if slot < boundary.split then .left
  else if slot < boundary.stop then .right else .post

theorem the_classifier_is_the_four_native_half_open_ranges
    (boundary : Boundary) (slot : Nat) :
    (boundary.classify slot = .pre ↔ slot < boundary.start) ∧
    (boundary.classify slot = .left ↔ boundary.start ≤ slot ∧ slot < boundary.split) ∧
    (boundary.classify slot = .right ↔ boundary.split ≤ slot ∧ slot < boundary.stop) ∧
    (boundary.classify slot = .post ↔ boundary.stop ≤ slot) := by
  by_cases pre : slot < boundary.start
  · have left := Nat.lt_of_lt_of_le pre boundary.firstBound
    have right := Nat.lt_of_lt_of_le left boundary.secondBound
    simp [Boundary.classify, pre, left, right, Nat.not_le_of_lt]
  · have afterStart := Nat.le_of_not_gt pre
    by_cases left : slot < boundary.split
    · have right := Nat.lt_of_lt_of_le left boundary.secondBound
      simp [Boundary.classify, pre, left, right, afterStart, Nat.not_le_of_lt]
    · have afterSplit := Nat.le_of_not_gt left
      by_cases right : slot < boundary.stop
      · simp [Boundary.classify, pre, left, right, afterStart, afterSplit, Nat.not_le_of_lt]
      · have afterStop := Nat.le_of_not_gt right
        simp [Boundary.classify, pre, left, right, afterStart, afterSplit, afterStop]

private theorem classifier_monotone (boundary : Boundary) (first second : Nat)
    (ordered : first < second) :
    (boundary.classify first).rank ≤ (boundary.classify second).rank := by
  by_cases pre : first < boundary.start
  · simp only [Boundary.classify, pre, ↓reduceIte, Part.rank]
    exact Nat.zero_le _
  · have secondNotPre : ¬ second < boundary.start :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_gt pre) (Nat.le_of_lt ordered))
    by_cases left : first < boundary.split
    · by_cases secondLeft : second < boundary.split
      · simp [Boundary.classify, pre, secondNotPre, left, secondLeft, Part.rank]
      · by_cases secondRight : second < boundary.stop <;>
          simp [Boundary.classify, pre, secondNotPre, left, secondLeft, secondRight, Part.rank]
    · have secondNotLeft : ¬ second < boundary.split :=
        Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_gt left) (Nat.le_of_lt ordered))
      by_cases right : first < boundary.stop
      · by_cases secondRight : second < boundary.stop <;>
          simp [Boundary.classify, pre, secondNotPre, left, secondNotLeft, right, secondRight, Part.rank]
      · have secondNotRight : ¬ second < boundary.stop :=
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_gt right) (Nat.le_of_lt ordered))
        simp [Boundary.classify, pre, secondNotPre, left, secondNotLeft, right, secondNotRight, Part.rank]

def sourceBoundary (outer : RetainedBorrowSuccessor.Context) (left right : Source) : Boundary where
  start := outer.offset
  split := outer.offset + left.eventCount
  stop := outer.offset + (left.eventCount + right.eventCount)
  firstBound := Nat.le_add_right _ _
  secondBound := Nat.add_le_add_left (Nat.le_add_right _ _) _

private theorem source_parallel_no_cross
    (outer : RetainedBorrowSuccessor.Context) (left right : Source) (first second : Nat)
    (one : (sourceBoundary outer left right).classify first = .left)
    (two : (sourceBoundary outer left right).classify second = .right) :
    (outer.plug (.par left right)).before first second = false := by
  have oneBounds := ((the_classifier_is_the_four_native_half_open_ranges _ first).2.1).mp one
  have twoBounds := ((the_classifier_is_the_four_native_half_open_ranges _ second).2.2.1).mp two
  have firstInside : first - outer.offset < left.eventCount :=
    Nat.sub_lt_left_of_lt_add oneBounds.1 oneBounds.2
  have secondInside : second - (outer.offset + left.eventCount) < right.eventCount := by
    apply Nat.sub_lt_left_of_lt_add twoBounds.1
    simpa [sourceBoundary, Nat.add_assoc] using twoBounds.2
  have firstRestore : outer.offset + (first - outer.offset) = first :=
    Nat.add_sub_of_le oneBounds.1
  have secondRestore : outer.offset + (left.eventCount +
      (second - (outer.offset + left.eventCount))) = second := by
    rw [← Nat.add_assoc]
    exact Nat.add_sub_of_le twoBounds.1
  simpa only [firstRestore, secondRestore] using
    RetainedBorrowSuccessor.independent_parallel_arms_have_no_source_order
      outer left right (first - outer.offset) (second - (outer.offset + left.eventCount))
      firstInside secondInside

theorem reconstruction_retains_every_required_original_source_edge
    (outer : RetainedBorrowSuccessor.Context) (left right : Source)
    (tree : Schedule Nat) (discharged : Nat → Nat → Bool)
    (retained : ∀ first second,
      (outer.plug (.par left right)).before first second = true →
      discharged first second = false → tree.Before first second)
    (first second : Nat)
    (sourceEdge : (outer.plug (.par left right)).before first second = true)
    (required : discharged first second = false) :
    optionalBefore (rebuild (sourceBoundary outer left right).classify tree) first second := by
  have old := retained first second sourceEdge required
  apply (reconstruction_has_exactly_the_stated_relation _ _ _ _).mpr
  by_cases same : (sourceBoundary outer left right).classify first =
      (sourceBoundary outer left right).classify second
  · exact Or.inl ⟨old, same⟩
  · have ordered := RetainedBorrowSuccessor.source_order_is_strict _ _ _ sourceEdge
    have monotone := classifier_monotone (sourceBoundary outer left right) first second ordered
    have notCross : ¬ ((sourceBoundary outer left right).classify first = .left ∧
        (sourceBoundary outer left right).classify second = .right) := by
      rintro ⟨one, two⟩
      have absent := source_parallel_no_cross outer left right first second one two
      rw [sourceEdge] at absent
      contradiction
    have forward : Part.Before ((sourceBoundary outer left right).classify first)
        ((sourceBoundary outer left right).classify second) := by
      cases one : (sourceBoundary outer left right).classify first <;>
        cases two : (sourceBoundary outer left right).classify second <;>
        simp_all [Part.rank, Part.Before]
    have members := before_members tree first second old
    exact Or.inr ⟨members.1, members.2, forward⟩

inductive Instruction where
  | original (slot : Nat)
  | seq (left right : Nat)
  | par (left right : Nat)
  deriving Repr, DecidableEq

def passStep (keep : Nat → Bool) (cache : List (Option (Schedule Nat))) :
    Instruction → List (Option (Schedule Nat))
  | .original slot => cache ++ [if keep slot then some (.original slot) else none]
  | .seq left right => cache ++ [join false ((cache[left]?).getD none) ((cache[right]?).getD none)]
  | .par left right => cache ++ [join true ((cache[left]?).getD none) ((cache[right]?).getD none)]

/-- The original checked postorder decoder supplies each referenced child
from an earlier result. This says nothing about the restricted output. -/
inductive DecodedPass : List Instruction → List (Schedule Nat) → List (Schedule Nat) → Prop
  | done (cache : List (Schedule Nat)) : DecodedPass [] cache cache
  | original (slot : Nat) (rest : List Instruction) (before after : List (Schedule Nat))
      (tail : DecodedPass rest (before ++ [.original slot]) after) :
      DecodedPass (.original slot :: rest) before after
  | seq (left right : Nat) (one two : Schedule Nat) (rest : List Instruction)
      (before after : List (Schedule Nat))
      (oneAt : before[left]? = some one) (twoAt : before[right]? = some two)
      (tail : DecodedPass rest (before ++ [.seq one two]) after) :
      DecodedPass (.seq left right :: rest) before after
  | par (left right : Nat) (one two : Schedule Nat) (rest : List Instruction)
      (before after : List (Schedule Nat))
      (oneAt : before[left]? = some one) (twoAt : before[right]? = some two)
      (tail : DecodedPass rest (before ++ [.par one two]) after) :
      DecodedPass (.par left right :: rest) before after

theorem the_native_postorder_pass_implements_structural_restriction
    (keep : Nat → Bool) (code : List Instruction)
    (before after : List (Schedule Nat)) (decoded : DecodedPass code before after) :
    code.foldl (passStep keep) (before.map (restrict keep)) = after.map (restrict keep) := by
  induction decoded with
  | done => rfl
  | original slot rest before after tail ih =>
      simp only [List.foldl_cons]
      have step : passStep keep (before.map (restrict keep)) (.original slot) =
          (before ++ [Schedule.original slot]).map (restrict keep) := by
        cases kept : keep slot <;> simp [passStep, List.map_append, restrict, Schedule.erase, kept]
      rw [step]
      exact ih
  | seq left right one two rest before after oneAt twoAt tail ih =>
      simp only [List.foldl_cons]
      have step : passStep keep (before.map (restrict keep)) (.seq left right) =
          (before ++ [Schedule.seq one two]).map (restrict keep) := by
        simp [passStep, List.getElem?_map, oneAt, twoAt, restrict, Schedule.erase]
      rw [step]
      exact ih
  | par left right one two rest before after oneAt twoAt tail ih =>
      simp only [List.foldl_cons]
      have step : passStep keep (before.map (restrict keep)) (.par left right) =
          (before ++ [Schedule.par one two]).map (restrict keep) := by
        simp [passStep, List.getElem?_map, oneAt, twoAt, restrict, Schedule.erase]
      rw [step]
      exact ih

def nodeCount {α : Type} : Schedule α → Nat
  | .original _ => 1
  | .seq left right | .par left right => nodeCount left + nodeCount right + 1

private theorem node_count_exact {α : Type} (tree : Schedule α) :
    nodeCount tree + 1 = 2 * tree.leaves.length := by
  induction tree with
  | original => rfl
  | seq left right ihl ihr | par left right ihl ihr =>
      calc
        nodeCount left + nodeCount right + 1 + 1 =
            (nodeCount left + 1) + (nodeCount right + 1) := by
          simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        _ = 2 * left.leaves.length + 2 * right.leaves.length := by rw [ihl, ihr]
        _ = 2 * (left.leaves.length + right.leaves.length) := (Nat.mul_add _ _ _).symm
        _ = 2 * (Schedule.leaves (.seq left right)).length := by
          simp [Schedule.leaves]

theorem reconstruction_fits_the_original_node_and_result_map_capacity
    (classify : Nat → Part) (tree output : Schedule Nat)
    (returned : rebuild classify tree = some output) :
    nodeCount output = nodeCount tree ∧
      3 * nodeCount output ≤ 6 * tree.leaves.length ∧
      nodeCount tree ≤ 2 * tree.leaves.length := by
  have same : output.leaves.Perm tree.leaves := by
    have relation := grouped_permutation classify tree.leaves
    rw [← rebuild_leaves, returned] at relation
    exact relation
  have inputCount := node_count_exact tree
  have outputCount := node_count_exact output
  have equalNodes : nodeCount output = nodeCount tree := by
    have sameSuccessor : nodeCount output + 1 = nodeCount tree + 1 := by
      rw [outputCount, inputCount, same.length_eq]
    exact Nat.add_right_cancel sameSuccessor
  have bound : nodeCount tree ≤ 2 * tree.leaves.length := by
    rw [← inputCount]
    exact Nat.le_add_right _ _
  refine ⟨equalNodes, ?_, bound⟩
  rw [equalNodes]
  have multiplied := Nat.mul_le_mul_left 3 bound
  simpa only [← Nat.mul_assoc] using multiplied

end Hibana.SourceParallelRestriction
