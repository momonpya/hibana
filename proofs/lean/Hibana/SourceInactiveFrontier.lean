import Hibana.SourceParallelRestriction

set_option autoImplicit false

/-!
Source-frontier completion of literal, wholly unselected occurrence arms.
The transformation is the existing stable whole-block relocation, applied to
the actual current proposal after any earlier preview. Its prefix, moved
singletons and remainder are derived from that input; no repaired edge is
assumed to have existed before the move.

The required relation is supplied by the immutable checked source. Every
outside predecessor and successor is checked, including other inactive
contexts. Internal moved-group order is an explicit condition. Exact expanded
Choice occurrence discovery, checked array decoding and a concrete feasible
frontier are native obligations. No callback, Dormant cell or proof supplies
readiness, ownership credit, a cut discharge, or unconditional acceptance.
-/
namespace Hibana.SourceInactiveFrontier
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave NullableInactiveArmProposal
open SourceParallelRestriction

def Order (blocks : List (Schedule Nat)) (first second : Nat) : Prop :=
  optionalBefore (render blocks) first second

def «prefix» (move : Move) (blocks : List (Schedule Nat)) : List (Schedule Nat) :=
  blocks.take move.anchor

def moving (move : Move) (blocks : List (Schedule Nat)) : List (Schedule Nat) :=
  (blocks.drop move.anchor).filter (moved move.first move.stop)

def remaining (move : Move) (blocks : List (Schedule Nat)) : List (Schedule Nat) :=
  (blocks.drop move.anchor).filter (fun block => !moved move.first move.stop block)

def Incident (move : Move) (first second : Nat) : Prop :=
  inArm move.first move.stop first = true ∨ inArm move.first move.stop second = true

/-- Every obligation refers to the current input and the same required-source
relation. The quantifiers include selected, inactive, and retained literal
outside slots; they are not restricted to the originally selected path. -/
structure Frontier (required : Nat → Nat → Prop) (move : Move)
    (blocks : List (Schedule Nat)) : Prop where
  whole : ∀ slot, inArm move.first move.stop slot = true →
    Schedule.original slot ∈ moving move blocks
  prefixClear : ∀ slot ∈ allSlots («prefix» move blocks),
    inArm move.first move.stop slot = false
  internal : ∀ first second, required first second →
    inArm move.first move.stop first = true →
    inArm move.first move.stop second = true →
    Order (moving move blocks) first second
  predecessors : ∀ first second, required first second →
    inArm move.first move.stop first = false →
    inArm move.first move.stop second = true →
    first ∈ allSlots («prefix» move blocks)
  successors : ∀ first second, required first second →
    inArm move.first move.stop first = true →
    inArm move.first move.stop second = false →
    second ∈ allSlots (remaining move blocks)

/-- A fresh frontier is checked on each actual preceding output. -/
def Frontiers (required : Nat → Nat → Prop) :
    List Move → List (Schedule Nat) → Prop
  | [], _ => True
  | move :: rest, blocks =>
      Frontier required move blocks ∧
        Frontiers required rest (relocate move.first move.stop move.anchor blocks)

private def blockBefore : List (Schedule Nat) → Nat → Nat → Prop
  | [], _, _ => False
  | block :: rest, first, second =>
      block.Before first second ∨ blockBefore rest first second ∨
        (first ∈ block.leaves ∧ second ∈ allSlots rest)

/- This mathematical selector specializes the existing source-Parallel
result to one already present edge. It never changes a native cut input. -/
private theorem source_parallel_retains_one_present_source_edge
    (outer : RetainedBorrowSuccessor.Context) (left right : Source)
    (tree : Schedule Nat) (first second : Nat)
    (sourceEdge : (outer.plug (.par left right)).before first second = true)
    (present : tree.Before first second) :
    optionalBefore (rebuild (sourceBoundary outer left right).classify tree) first second := by
  let otherPairs : Nat → Nat → Bool := fun a b =>
    if a = first ∧ b = second then false else true
  have retained : ∀ a b,
      (outer.plug (.par left right)).before a b = true →
      otherPairs a b = false → tree.Before a b := by
    intro a b _ kept
    by_cases target : a = first ∧ b = second
    · rcases target with ⟨rfl, rfl⟩
      exact present
    · have impossible : true = false := (if_neg target).symm.trans kept
      cases impossible
  have targetKept : otherPairs first second = false := by
    change (if first = first ∧ second = second then false else true) = false
    exact if_pos ⟨rfl, rfl⟩
  exact reconstruction_retains_every_required_original_source_edge
    outer left right tree otherPairs retained first second sourceEdge targetKept

private theorem all_slots_append (left right : List (Schedule Nat)) :
    allSlots (left ++ right) = allSlots left ++ allSlots right := by
  simp only [allSlots, List.flatMap_append]

private theorem join_sequence_leaves (prior : Option (Schedule Nat))
    (block : Schedule Nat) :
    optionalLeaves (join false prior (some block)) =
      optionalLeaves prior ++ block.leaves := by
  cases prior <;> simp [join, optionalLeaves, Schedule.leaves]

private theorem join_sequence_before (prior : Option (Schedule Nat))
    (block : Schedule Nat) (first second : Nat) :
    optionalBefore (join false prior (some block)) first second ↔
      optionalBefore prior first second ∨ block.Before first second ∨
        (first ∈ optionalLeaves prior ∧ second ∈ block.leaves) := by
  cases prior <;> simp [join, optionalBefore, optionalLeaves, Schedule.Before]

private theorem fold_leaves (blocks : List (Schedule Nat))
    (prior : Option (Schedule Nat)) :
    optionalLeaves
        (blocks.foldl (fun before block => join false before (some block)) prior) =
      optionalLeaves prior ++ allSlots blocks := by
  induction blocks generalizing prior with
  | nil => simp [allSlots]
  | cons block rest ih =>
      rw [List.foldl_cons, ih, join_sequence_leaves]
      simp [allSlots, List.append_assoc]

private theorem fold_before (blocks : List (Schedule Nat))
    (prior : Option (Schedule Nat)) (first second : Nat) :
    optionalBefore
        (blocks.foldl (fun before block => join false before (some block)) prior)
        first second ↔
      optionalBefore prior first second ∨ blockBefore blocks first second ∨
        (first ∈ optionalLeaves prior ∧ second ∈ allSlots blocks) := by
  induction blocks generalizing prior with
  | nil => simp [blockBefore, allSlots]
  | cons block rest ih =>
      rw [List.foldl_cons, ih, join_sequence_before, join_sequence_leaves]
      simp only [blockBefore, allSlots, List.flatMap_cons, List.mem_append]
      constructor
      · intro relation
        rcases relation with initial | later | crossing
        · rcases initial with priorEdge | blockEdge | between
          · exact Or.inl priorEdge
          · exact Or.inr (Or.inl (Or.inl blockEdge))
          · exact Or.inr (Or.inr ⟨between.1, Or.inl between.2⟩)
        · exact Or.inr (Or.inl (Or.inr (Or.inl later)))
        · rcases crossing.1 with fromPrior | fromBlock
          · exact Or.inr (Or.inr ⟨fromPrior, Or.inr crossing.2⟩)
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨fromBlock, crossing.2⟩)))
      · intro relation
        rcases relation with priorEdge | after | crossing
        · exact Or.inl (Or.inl priorEdge)
        · rcases after with blockEdge | later | between
          · exact Or.inl (Or.inr (Or.inl blockEdge))
          · exact Or.inr (Or.inl later)
          · exact Or.inr (Or.inr ⟨Or.inr between.1, between.2⟩)
        · rcases crossing.2 with inBlock | inRest
          · exact Or.inl (Or.inr (Or.inr ⟨crossing.1, inBlock⟩))
          · exact Or.inr (Or.inr ⟨Or.inl crossing.1, inRest⟩)

private theorem render_leaves (blocks : List (Schedule Nat)) :
    optionalLeaves (render blocks) = allSlots blocks := by
  simpa only [render, optionalLeaves, List.nil_append] using fold_leaves blocks none

private theorem order_iff (blocks : List (Schedule Nat)) (first second : Nat) :
    Order blocks first second ↔ blockBefore blocks first second := by
  simpa only [Order, render, optionalBefore, optionalLeaves, List.not_mem_nil,
    false_and, false_or, or_false] using fold_before blocks none first second

private theorem order_append (left right : List (Schedule Nat)) (first second : Nat) :
    Order (left ++ right) first second ↔
      Order left first second ∨ Order right first second ∨
        (first ∈ allSlots left ∧ second ∈ allSlots right) := by
  have rendered : render (left ++ right) =
      right.foldl (fun before block => join false before (some block)) (render left) := by
    simp only [render, List.foldl_append]
  change optionalBefore (render (left ++ right)) first second ↔ _
  rw [rendered, fold_before, ← order_iff right first second, render_leaves]
  rfl

private theorem schedule_before_members (tree : Schedule Nat) (first second : Nat)
    (relation : tree.Before first second) : first ∈ tree.leaves ∧ second ∈ tree.leaves := by
  induction tree with
  | original => exact False.elim relation
  | seq left right ihl ihr =>
      rcases relation with earlier | later | between
      · have both := ihl earlier
        exact ⟨List.mem_append_left _ both.1, List.mem_append_left _ both.2⟩
      · have both := ihr later
        exact ⟨List.mem_append_right _ both.1, List.mem_append_right _ both.2⟩
      · exact ⟨List.mem_append_left _ between.1, List.mem_append_right _ between.2⟩
  | par left right ihl ihr =>
      rcases relation with earlier | later
      · have both := ihl earlier
        exact ⟨List.mem_append_left _ both.1, List.mem_append_left _ both.2⟩
      · have both := ihr later
        exact ⟨List.mem_append_right _ both.1, List.mem_append_right _ both.2⟩

private theorem block_before_members (blocks : List (Schedule Nat)) (first second : Nat)
    (relation : blockBefore blocks first second) :
    first ∈ allSlots blocks ∧ second ∈ allSlots blocks := by
  induction blocks with
  | nil => exact False.elim relation
  | cons block rest ih =>
      rcases relation with within | later | between
      · have both := schedule_before_members block first second within
        exact ⟨List.mem_append_left _ both.1, List.mem_append_left _ both.2⟩
      · have both := ih later
        exact ⟨List.mem_append_right _ both.1, List.mem_append_right _ both.2⟩
      · exact ⟨List.mem_append_left _ between.1, List.mem_append_right _ between.2⟩

private theorem order_members (blocks : List (Schedule Nat)) (first second : Nat)
    (relation : Order blocks first second) :
    first ∈ allSlots blocks ∧ second ∈ allSlots blocks :=
  block_before_members blocks first second ((order_iff blocks first second).mp relation)

private theorem filter_slots (keep : Schedule Nat → Bool) (blocks : List (Schedule Nat))
    (slot : Nat)
    (discard : ∀ block ∈ blocks, keep block = false → slot ∉ block.leaves) :
    slot ∈ allSlots (blocks.filter keep) ↔ slot ∈ allSlots blocks := by
  constructor
  · intro member
    obtain ⟨block, present, inside⟩ := List.mem_flatMap.mp member
    exact List.mem_flatMap.mpr ⟨block, (List.mem_filter.mp present).1, inside⟩
  · intro member
    obtain ⟨block, present, inside⟩ := List.mem_flatMap.mp member
    have kept : keep block = true := by
      cases selected : keep block with
      | false => exact False.elim (discard block present selected inside)
      | true => rfl
    exact List.mem_flatMap.mpr ⟨block, List.mem_filter.mpr ⟨present, kept⟩, inside⟩

private theorem filter_block_before (keep : Schedule Nat → Bool)
    (blocks : List (Schedule Nat)) (first second : Nat)
    (discard : ∀ block ∈ blocks, keep block = false →
      first ∉ block.leaves ∧ second ∉ block.leaves) :
    blockBefore (blocks.filter keep) first second ↔ blockBefore blocks first second := by
  induction blocks with
  | nil => simp [blockBefore]
  | cons block rest ih =>
      have tail : ∀ item ∈ rest, keep item = false →
          first ∉ item.leaves ∧ second ∉ item.leaves :=
        fun item member omitted => discard item (List.mem_cons_of_mem _ member) omitted
      have same := ih tail
      have secondKept := filter_slots keep rest second
        (fun item member omitted => (tail item member omitted).2)
      cases kept : keep block with
      | false =>
          have outside := discard block List.mem_cons_self kept
          have absent : ¬ block.Before first second :=
            fun edge => outside.1 (schedule_before_members block first second edge).1
          simp [kept, blockBefore, same, absent, outside.1]
      | true =>
          simp [kept, blockBefore, same, secondKept]

private theorem filter_order (keep : Schedule Nat → Bool)
    (blocks : List (Schedule Nat)) (first second : Nat)
    (discard : ∀ block ∈ blocks, keep block = false →
      first ∉ block.leaves ∧ second ∉ block.leaves) :
    Order (blocks.filter keep) first second ↔ Order blocks first second :=
  (order_iff _ _ _).trans
    ((filter_block_before keep blocks first second discard).trans (order_iff _ _ _).symm)

private theorem moved_has_no_outside_slot (move : Move) (block : Schedule Nat)
    (slot : Nat) (outside : inArm move.first move.stop slot = false)
    (picked : moved move.first move.stop block = true) : slot ∉ block.leaves := by
  cases block with
  | original actual =>
      intro member
      have equal : slot = actual := List.mem_singleton.mp member
      subst actual
      simp [moved, outside] at picked
  | seq => simp [moved] at picked
  | par => simp [moved] at picked

private theorem moving_has_no_outside_slot (move : Move)
    (blocks : List (Schedule Nat)) (slot : Nat)
    (outside : inArm move.first move.stop slot = false) :
    slot ∉ allSlots (moving move blocks) := by
  intro member
  obtain ⟨block, present, inside⟩ := List.mem_flatMap.mp member
  exact moved_has_no_outside_slot move block slot outside
    (List.mem_filter.mp present).2 inside

private theorem whole_slot_is_moving (required : Nat → Nat → Prop) (move : Move)
    (blocks : List (Schedule Nat)) (frontier : Frontier required move blocks) (slot : Nat)
    (inside : inArm move.first move.stop slot = true) :
    slot ∈ allSlots (moving move blocks) :=
  List.mem_flatMap.mpr ⟨Schedule.original slot, frontier.whole slot inside,
    List.mem_singleton.mpr rfl⟩

private theorem relocation_keeps_the_outside_relation (move : Move)
    (blocks : List (Schedule Nat)) (first second : Nat)
    (one : inArm move.first move.stop first = false)
    (two : inArm move.first move.stop second = false) :
    Order (relocate move.first move.stop move.anchor blocks) first second ↔
      Order blocks first second := by
  have omitted : ∀ block ∈ blocks.drop move.anchor,
      (!moved move.first move.stop block) = false →
      first ∉ block.leaves ∧ second ∉ block.leaves := by
    intro block _ absent
    cases picked : moved move.first move.stop block with
    | false => simp [picked] at absent
    | true =>
        exact ⟨moved_has_no_outside_slot move block first one picked,
          moved_has_no_outside_slot move block second two picked⟩
  have remainOrder := filter_order (fun block => !moved move.first move.stop block)
    (blocks.drop move.anchor) first second omitted
  have remainSecond := filter_slots (fun block => !moved move.first move.stop block)
    (blocks.drop move.anchor) second
    (fun block present absent => (omitted block present absent).2)
  have noFirst := moving_has_no_outside_slot move blocks first one
  have noSecond := moving_has_no_outside_slot move blocks second two
  have noOrder : ¬ Order (moving move blocks) first second :=
    fun edge => noFirst (order_members _ _ _ edge).1
  change Order («prefix» move blocks ++ (moving move blocks ++ remaining move blocks))
    first second ↔ Order blocks first second
  calc
    Order («prefix» move blocks ++ (moving move blocks ++ remaining move blocks)) first second
        ↔ Order («prefix» move blocks ++ remaining move blocks) first second := by
          simp only [order_append, all_slots_append, List.mem_append,
            noOrder, noFirst, noSecond, false_and, false_or, or_false]
    _ ↔ Order («prefix» move blocks ++ blocks.drop move.anchor) first second := by
          simp only [order_append, remaining, remainOrder, remainSecond]
    _ ↔ Order blocks first second := by
          simp only [«prefix», List.take_append_drop]

theorem a_legal_frontier_repairs_incident_required_edges_and_retains_satisfied_edges
    (required : Nat → Nat → Prop) (move : Move) (blocks : List (Schedule Nat))
    (frontier : Frontier required move blocks) :
    (∀ first second, required first second → Incident move first second →
      Order (relocate move.first move.stop move.anchor blocks) first second) ∧
    (∀ first second, required first second → Order blocks first second →
      Order (relocate move.first move.stop move.anchor blocks) first second) := by
  have repaired : ∀ first second, required first second → Incident move first second →
      Order (relocate move.first move.stop move.anchor blocks) first second := by
    intro first second requiredEdge incident
    change Order («prefix» move blocks ++ (moving move blocks ++ remaining move blocks))
      first second
    cases one : inArm move.first move.stop first with
    | false =>
        have two : inArm move.first move.stop second = true := by
          simpa only [Incident, one, Bool.false_eq_true, false_or] using incident
        apply (order_append _ _ first second).mpr
        refine Or.inr (Or.inr ⟨frontier.predecessors first second requiredEdge one two, ?_⟩)
        rw [all_slots_append]
        exact List.mem_append.mpr
          (Or.inl (whole_slot_is_moving required move blocks frontier second two))
    | true =>
        apply (order_append _ _ first second).mpr
        apply Or.inr
        apply Or.inl
        apply (order_append _ _ first second).mpr
        cases two : inArm move.first move.stop second with
        | false =>
            exact Or.inr (Or.inr
              ⟨whole_slot_is_moving required move blocks frontier first one,
                frontier.successors first second requiredEdge one two⟩)
        | true => exact Or.inl (frontier.internal first second requiredEdge one two)
  refine ⟨repaired, ?_⟩
  intro first second requiredEdge oldEdge
  cases one : inArm move.first move.stop first with
  | true => exact repaired first second requiredEdge (Or.inl one)
  | false =>
      cases two : inArm move.first move.stop second with
      | true => exact repaired first second requiredEdge (Or.inr two)
      | false =>
          exact (relocation_keeps_the_outside_relation move blocks first second one two).mpr oldEdge

theorem a_finite_checked_frontier_list_establishes_every_covered_required_edge
    (required : Nat → Nat → Prop) (moves : List Move) (blocks : List (Schedule Nat))
    (frontiers : Frontiers required moves blocks)
    (covered : ∀ first second, required first second →
      Order blocks first second ∨
        ∃ move ∈ moves, Incident move first second) :
    ∀ first second, required first second →
      Order (repeated moves blocks) first second := by
  induction moves generalizing blocks with
  | nil =>
      intro first second requiredEdge
      rcases covered first second requiredEdge with oldEdge | ⟨move, member, _⟩
      · exact oldEdge
      · cases member
  | cons move rest ih =>
      have step := a_legal_frontier_repairs_incident_required_edges_and_retains_satisfied_edges
        required move blocks frontiers.1
      apply ih (relocate move.first move.stop move.anchor blocks) frontiers.2
      intro first second requiredEdge
      rcases covered first second requiredEdge with oldEdge | ⟨chosen, member, incident⟩
      · exact Or.inl (step.2 first second requiredEdge oldEdge)
      · rcases List.mem_cons.mp member with same | later
        · subst chosen
          exact Or.inl (step.1 first second requiredEdge incident)
        · exact Or.inr ⟨chosen, later, incident⟩

private theorem repeated_blocks_permutation (moves : List Move)
    (blocks : List (Schedule Nat)) : (repeated moves blocks).Perm blocks := by
  induction moves generalizing blocks with
  | nil => exact List.Perm.refl _
  | cons move rest ih =>
      exact (ih (relocate move.first move.stop move.anchor blocks)).trans
        (relocation_is_a_permutation_of_the_exact_old_blocks
          move.first move.stop move.anchor blocks)

theorem the_same_checked_relocations_keep_selected_blocks_ownership_and_literal_slots
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree)
    (moves : List Move) (blocks : List (Schedule Nat))
    (checked : ∀ move ∈ moves, armChecked indexed move.first move.stop = true)
    (issuance : List Issuance) :
    selectedBlocks choices tree (repeated moves blocks) = selectedBlocks choices tree blocks ∧
    normalizeSelected original issuance
        (selectedSource choices tree (repeated moves blocks)) =
      normalizeSelected original issuance (selectedSource choices tree blocks) ∧
    (allSlots (repeated moves blocks)).Perm (allSlots blocks) ∧
    ∀ left right, Schedule.par left right ∈ blocks →
      Schedule.par left right ∈ repeated moves blocks := by
  have selected := repeated_relocations_use_the_same_original_selected_erasure
    indexed moves checked blocks
  refine ⟨selected, ?_, repeated_relocations_keep_every_original_slot_once moves blocks, ?_⟩
  · unfold selectedSource selectedSchedule
    rw [selected]
  · intro left right present
    exact (repeated_blocks_permutation moves blocks).mem_iff.mpr present

end Hibana.SourceInactiveFrontier
