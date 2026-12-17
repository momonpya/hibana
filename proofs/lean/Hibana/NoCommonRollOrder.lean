import Hibana.ReceiptPaths

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion

/-- All original Roll intervals, including enclosing and nested Rolls.
    These are source positions; selected visit ordinals are not collapsed. -/
def rollIntervals : Source → Nat → List (Nat × Nat)
  | .send _, _ => []
  | .seq left right, start | .par left right, start | .route _ left right, start =>
      rollIntervals left start ++ rollIntervals right (start + left.eventCount)
  | .roll body, start => (start, start + body.eventCount) :: rollIntervals body start

def NoCommonRoll (source : Source) (start first last : Nat) : Prop :=
  ∀ range ∈ rollIntervals source start,
    ¬ (range.1 ≤ first ∧ first < range.2 ∧ range.1 ≤ last ∧ last < range.2)

/-- The native sufficient guard can exclude every Roll overlapping the
    active-arm interval and containing the relay row. It needs no unproved
    claim that one query endpoint identifies every enclosing Roll. -/
def NoOverlappingRollTarget (source : Source) (start lower upper target : Nat) : Prop :=
  ∀ range ∈ rollIntervals source start,
    range.1 < upper → lower < range.2 → ¬ (range.1 ≤ target ∧ target < range.2)

theorem the_overlap_guard_separates_every_active_occurrence
    {source : Source} {start lower upper target event : Nat}
    (guarded : NoOverlappingRollTarget source start lower upper target)
    (inside : lower ≤ event ∧ event < upper) :
    NoCommonRoll source start event target := by
  intro range member both
  apply guarded range member
    (Nat.lt_of_le_of_lt both.1 inside.2)
    (Nat.lt_of_le_of_lt inside.1 both.2.1)
  exact ⟨both.2.2.1, both.2.2.2⟩

theorem original_message_entries_stay_inside_the_source
    (source : Source) (start event : Nat) (message : Message)
    (member : (event, message) ∈ source.messageEntries start) :
    start ≤ event ∧ event < start + source.eventCount := by
  induction source generalizing start with
  | send item =>
      have same := List.mem_singleton.mp member
      cases same
      simp [Source.eventCount]
  | seq left right ihl ihr | par left right ihl ihr | route resolver left right ihl ihr =>
      rcases List.mem_append.mp member with found | found
      · have bounds := ihl start found
        simp only [Source.eventCount]
        exact ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2
          (Nat.add_le_add_left (Nat.le_add_right left.eventCount right.eventCount) start)⟩
      · have bounds := ihr (start + left.eventCount) found
        simp only [Source.eventCount]
        refine ⟨Nat.le_trans (Nat.le_add_right start left.eventCount) bounds.1, ?_⟩
        simpa only [Nat.add_assoc] using bounds.2
  | roll body ih => exact ih start member

theorem selected_occurrence_keeps_its_original_source_bounds
    (choices : Choices) {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences) :
    start ≤ event.origin ∧ event.origin < start + source.eventCount :=
  original_message_entries_stay_inside_the_source source start event.origin event.message
    (derived_selected_messages_have_exact_original_origins derived choices event selected)

theorem selected_left_of_original_bound
    (choices : Choices) {nullable : Address → Bool} {left right : Source} {site : Address}
    {context : List Stamp} {start : Nat} {first second : Padded}
    (_a : Derives nullable left (0 :: site) context start first)
    (b : Derives nullable right (1 :: site) context (start + left.eventCount) second)
    (event : Occurrence)
    (selected : event ∈ (first.erase choices).occurrences ++ (second.erase choices).occurrences)
    (before : event.origin < start + left.eventCount) :
    event ∈ (first.erase choices).occurrences := by
  rcases List.mem_append.mp selected with found | found
  · exact found
  · have bounds := selected_occurrence_keeps_its_original_source_bounds choices b event found
    exact False.elim (Nat.not_lt_of_ge bounds.1 before)

theorem selected_right_of_original_bound
    (choices : Choices) {nullable : Address → Bool} {left right : Source} {site : Address}
    {context : List Stamp} {start : Nat} {first second : Padded}
    (a : Derives nullable left (0 :: site) context start first)
    (_b : Derives nullable right (1 :: site) context (start + left.eventCount) second)
    (event : Occurrence)
    (selected : event ∈ (first.erase choices).occurrences ++ (second.erase choices).occurrences)
    (after : start + left.eventCount ≤ event.origin) :
    event ∈ (second.erase choices).occurrences := by
  rcases List.mem_append.mp selected with found | found
  · have bounds := selected_occurrence_keeps_its_original_source_bounds choices a event found
    exact False.elim (Nat.not_lt_of_ge after bounds.2)
  · exact found

/-- If no original Roll contains both origins, original source order lifts
    to every surviving pair of full selected occurrences. Different nullable
    or positive visits in disjoint subtrees are allowed. No shared-visit
    association or stamp equality is assumed. -/
theorem original_order_without_a_shared_roll_orders_every_selected_occurrence
    (choices : Choices) {nullable : Address → Bool} {source : Source}
    {site : Address} {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (first last : Occurrence)
    (one : first ∈ (tree.erase choices).occurrences)
    (two : last ∈ (tree.erase choices).occurrences)
    (ordered : source.before (first.origin - start) (last.origin - start) = true)
    (separate : NoCommonRoll source start first.origin last.origin) :
    (tree.erase choices).Before first.identity last.identity := by
  induction source generalizing site context start tree with
  | send message => simp [Source.before] at ordered
  | roll body ih =>
      have bounds1 := selected_occurrence_keeps_its_original_source_bounds choices derived first one
      have bounds2 := selected_occurrence_keeps_its_original_source_bounds choices derived last two
      exact False.elim (separate (start, start + body.eventCount) (List.mem_cons_self)
        ⟨bounds1.1, bounds1.2, bounds2.1, bounds2.2⟩)
  | seq left right ihl ihr =>
      cases derived with
      | seq a b =>
          have bounds1 := selected_occurrence_keeps_its_original_source_bounds choices (.seq a b) first one
          have bounds2 := selected_occurrence_keeps_its_original_source_bounds choices (.seq a b) last two
          have ascending := source_order_strictly_increases_event ordered
          have firstBefore : first.origin - start < left.eventCount ↔
              first.origin < start + left.eventCount :=
            ⟨fun low => by
              simpa only [Nat.add_sub_of_le bounds1.1] using Nat.add_lt_add_left low start,
              Nat.sub_lt_left_of_lt_add bounds1.1⟩
          have lastBefore : last.origin - start < left.eventCount ↔
              last.origin < start + left.eventCount :=
            ⟨fun low => by
              simpa only [Nat.add_sub_of_le bounds2.1] using Nat.add_lt_add_left low start,
              Nat.sub_lt_left_of_lt_add bounds2.1⟩
          have leftSeparate : NoCommonRoll left start first.origin last.origin :=
            fun range member => separate range (List.mem_append_left _ member)
          have rightSeparate : NoCommonRoll right (start + left.eventCount) first.origin last.origin :=
            fun range member => separate range (List.mem_append_right _ member)
          by_cases lastLeft : last.origin - start < left.eventCount
          · have firstLeft : first.origin - start < left.eventCount := Nat.lt_trans ascending lastLeft
            have firstAt := selected_left_of_original_bound choices a b first one (firstBefore.mp firstLeft)
            have lastAt := selected_left_of_original_bound choices a b last two (lastBefore.mp lastLeft)
            have lowOrder : left.before (first.origin - start) (last.origin - start) = true := by
              simpa only [Source.before, firstLeft, lastLeft, Bool.true_and, ↓reduceIte] using ordered
            exact .inl (ihl a firstAt lastAt lowOrder leftSeparate)
          · by_cases firstLeft : first.origin - start < left.eventCount
            · have firstAt := selected_left_of_original_bound choices a b first one (firstBefore.mp firstLeft)
              have lastAt := selected_right_of_original_bound choices a b last two
                (Nat.le_of_not_gt fun below => lastLeft (lastBefore.mpr below))
              exact .inr (.inr ⟨List.mem_map.mpr ⟨first, firstAt, rfl⟩,
                List.mem_map.mpr ⟨last, lastAt, rfl⟩⟩)
            · have firstAt := selected_right_of_original_bound choices a b first one
                (Nat.le_of_not_gt fun below => firstLeft (firstBefore.mpr below))
              have lastAt := selected_right_of_original_bound choices a b last two
                (Nat.le_of_not_gt fun below => lastLeft (lastBefore.mpr below))
              have f : first.origin - start ≥ left.eventCount := Nat.le_of_not_gt firstLeft
              have l : last.origin - start ≥ left.eventCount := Nat.le_of_not_gt lastLeft
              have lowOrder : right.before (first.origin - (start + left.eventCount))
                  (last.origin - (start + left.eventCount)) = true := by
                simpa only [Source.before, firstLeft, lastLeft, f, l, Bool.false_and,
                  Bool.true_and, ↓reduceIte, Nat.sub_sub] using ordered
              exact .inr (.inl (ihr b firstAt lastAt lowOrder rightSeparate))
  | par left right ihl ihr =>
      cases derived with
      | par a b =>
          have bounds1 := selected_occurrence_keeps_its_original_source_bounds choices (.par a b) first one
          have bounds2 := selected_occurrence_keeps_its_original_source_bounds choices (.par a b) last two
          have ascending := source_order_strictly_increases_event ordered
          have firstBefore : first.origin - start < left.eventCount ↔
              first.origin < start + left.eventCount :=
            ⟨fun low => by
              simpa only [Nat.add_sub_of_le bounds1.1] using Nat.add_lt_add_left low start,
              Nat.sub_lt_left_of_lt_add bounds1.1⟩
          have lastBefore : last.origin - start < left.eventCount ↔
              last.origin < start + left.eventCount :=
            ⟨fun low => by
              simpa only [Nat.add_sub_of_le bounds2.1] using Nat.add_lt_add_left low start,
              Nat.sub_lt_left_of_lt_add bounds2.1⟩
          have leftSeparate : NoCommonRoll left start first.origin last.origin :=
            fun range member => separate range (List.mem_append_left _ member)
          have rightSeparate : NoCommonRoll right (start + left.eventCount) first.origin last.origin :=
            fun range member => separate range (List.mem_append_right _ member)
          by_cases lastLeft : last.origin - start < left.eventCount
          · have firstLeft : first.origin - start < left.eventCount := Nat.lt_trans ascending lastLeft
            have firstAt := selected_left_of_original_bound choices a b first one (firstBefore.mp firstLeft)
            have lastAt := selected_left_of_original_bound choices a b last two (lastBefore.mp lastLeft)
            have lowOrder : left.before (first.origin - start) (last.origin - start) = true := by
              simpa only [Source.before, firstLeft, lastLeft, Bool.true_and, ↓reduceIte] using ordered
            exact .inl (ihl a firstAt lastAt lowOrder leftSeparate)
          · by_cases firstLeft : first.origin - start < left.eventCount
            · have f : ¬ first.origin - start ≥ left.eventCount := Nat.not_le_of_gt firstLeft
              simp [Source.before, firstLeft, lastLeft, f] at ordered
            · have firstAt := selected_right_of_original_bound choices a b first one
                (Nat.le_of_not_gt fun below => firstLeft (firstBefore.mpr below))
              have lastAt := selected_right_of_original_bound choices a b last two
                (Nat.le_of_not_gt fun below => lastLeft (lastBefore.mpr below))
              have f : first.origin - start ≥ left.eventCount := Nat.le_of_not_gt firstLeft
              have l : last.origin - start ≥ left.eventCount := Nat.le_of_not_gt lastLeft
              have lowOrder : right.before (first.origin - (start + left.eventCount))
                  (last.origin - (start + left.eventCount)) = true := by
                simpa only [Source.before, firstLeft, lastLeft, f, l, Bool.false_and,
                  Bool.true_and, ↓reduceIte, Nat.sub_sub] using ordered
              exact .inr (ihr b firstAt lastAt lowOrder rightSeparate)
  | route resolver left right ihl ihr =>
      cases derived with
      | route a b =>
          cases chosen : choices ⟨site, context⟩ with
          | left =>
              simp only [Padded.erase, chosen] at one two ⊢
              have bounds1 := selected_occurrence_keeps_its_original_source_bounds choices a first one
              have bounds2 := selected_occurrence_keeps_its_original_source_bounds choices a last two
              have f : first.origin - start < left.eventCount :=
                Nat.sub_lt_left_of_lt_add bounds1.1 bounds1.2
              have l : last.origin - start < left.eventCount :=
                Nat.sub_lt_left_of_lt_add bounds2.1 bounds2.2
              have lowOrder : left.before (first.origin - start) (last.origin - start) = true := by
                simpa only [Source.before, f, l, Bool.true_and, ↓reduceIte] using ordered
              exact ihl a one two lowOrder
                (fun range member => separate range (List.mem_append_left _ member))
          | right =>
              simp only [Padded.erase, chosen] at one two ⊢
              have bounds1 := selected_occurrence_keeps_its_original_source_bounds choices b first one
              have bounds2 := selected_occurrence_keeps_its_original_source_bounds choices b last two
              have f : first.origin - start ≥ left.eventCount := Nat.le_sub_of_add_le' bounds1.1
              have l : last.origin - start ≥ left.eventCount := Nat.le_sub_of_add_le' bounds2.1
              have nf : ¬ first.origin - start < left.eventCount := Nat.not_lt_of_ge f
              have lowOrder : right.before (first.origin - (start + left.eventCount))
                  (last.origin - (start + left.eventCount)) = true := by
                simpa only [Source.before, nf, f, l, Bool.false_and,
                  Bool.true_and, ↓reduceIte, Nat.sub_sub] using ordered
              exact ihr b one two lowOrder
                (fun range member => separate range (List.mem_append_right _ member))

#print axioms the_overlap_guard_separates_every_active_occurrence
#print axioms original_message_entries_stay_inside_the_source
#print axioms selected_occurrence_keeps_its_original_source_bounds
#print axioms selected_left_of_original_bound
#print axioms selected_right_of_original_bound
#print axioms original_order_without_a_shared_roll_orders_every_selected_occurrence

end Hibana.ReceiptFrontier
