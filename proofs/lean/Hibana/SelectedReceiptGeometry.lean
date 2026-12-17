import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.SelectedReceiptGeometry
open EndpointDelegation NullableExpansion NullableExpansionAdapter

def joinedExpansion (serial : Bool) (left right : Expansion) : Expansion :=
  if serial then .seq left right else .par left right

def joinedSource (serial : Bool) (left right : Source) : Source :=
  if serial then .seq left right else .par left right

theorem joined_identities (serial : Bool) (left right : Expansion) :
    (joinedExpansion serial left right).identities = left.identities ++ right.identities := by
  cases serial <;> simp [joinedExpansion, Expansion.identities, Expansion.occurrences]

theorem joined_before (serial : Bool) (left right : Expansion) (first last : Instance) :
    (joinedExpansion serial left right).Before first last ↔
      left.Before first last ∨ right.Before first last ∨
        (serial = true ∧ first ∈ left.identities ∧ last ∈ right.identities) := by
  cases serial <;> simp [joinedExpansion, Expansion.Before]

theorem before_endpoints_are_present (tree : Expansion) (first last : Instance)
    (ordered : tree.Before first last) : first ∈ tree.identities ∧ last ∈ tree.identities := by
  induction tree with
  | empty => contradiction
  | atom => contradiction
  | seq left right ihl ihr =>
      simp only [Expansion.Before] at ordered
      simp only [Expansion.identities, Expansion.occurrences, List.map_append, List.mem_append]
      rcases ordered with one | two | both
      · exact ⟨Or.inl (ihl one).1, Or.inl (ihl one).2⟩
      · exact ⟨Or.inr (ihr two).1, Or.inr (ihr two).2⟩
      · exact ⟨Or.inl both.1, Or.inr both.2⟩
  | par left right ihl ihr =>
      simp only [Expansion.Before] at ordered
      simp only [Expansion.identities, Expansion.occurrences, List.map_append, List.mem_append]
      rcases ordered with one | two
      · exact ⟨Or.inl (ihl one).1, Or.inl (ihl one).2⟩
      · exact ⟨Or.inr (ihr two).1, Or.inr (ihr two).2⟩

/-- Positions remain actual padded-layout coordinates; full semantic IDs
    are used only to rule out cross-subtree aliasing. -/
structure Geometry (start : Nat) (layout : Source) (tree : Expansion)
    (rows : List (Nat × Occurrence)) : Prop where
  identified : rows.map (fun row => row.2.identity) = tree.identities
  bounded : ∀ row ∈ rows, start ≤ row.1 ∧ row.1 < start + layout.eventCount
  ordered : tree.identities.Nodup → ∀ first last : Nat × Occurrence,
    first ∈ rows → last ∈ rows → tree.Before first.2.identity last.2.identity →
    layout.before (first.1 - start) (last.1 - start) = true

theorem row_identity_is_present {start : Nat} {layout : Source} {tree : Expansion}
    {rows : List (Nat × Occurrence)} (image : Geometry start layout tree rows)
    (row : Nat × Occurrence) (present : row ∈ rows) : row.2.identity ∈ tree.identities := by
  rw [← image.identified]
  exact List.mem_map.mpr ⟨row, present, rfl⟩

theorem joining_geometry (serial : Bool) (start : Nat)
    {leftLayout rightLayout : Source} {leftTree rightTree : Expansion}
    {leftRows rightRows : List (Nat × Occurrence)}
    (left : Geometry start leftLayout leftTree leftRows)
    (right : Geometry (start + leftLayout.eventCount) rightLayout rightTree rightRows) :
    Geometry start (joinedSource serial leftLayout rightLayout)
      (joinedExpansion serial leftTree rightTree) (leftRows ++ rightRows) := by
  constructor
  · simp only [List.map_append, left.identified, right.identified, joined_identities]
  · intro row present
    have width : (joinedSource serial leftLayout rightLayout).eventCount =
        leftLayout.eventCount + rightLayout.eventCount := by cases serial <;> rfl
    rw [width]
    rcases List.mem_append.mp present with one | two
    · have bound := left.bounded row one
      exact ⟨bound.1, Nat.lt_of_lt_of_le bound.2
        (Nat.add_le_add_left
          (Nat.le_add_right leftLayout.eventCount rightLayout.eventCount) start)⟩
    · have bound := right.bounded row two
      refine ⟨Nat.le_trans (Nat.le_add_right start leftLayout.eventCount) bound.1, ?_⟩
      simpa only [Nat.add_assoc] using bound.2
  · intro unique first last firstAt lastAt ordered
    rw [joined_identities] at unique
    have distinct := List.nodup_append.mp unique
    have disjoint : ∀ identity, identity ∈ leftTree.identities → identity ∈ rightTree.identities → False := by
      intro identity one two
      exact distinct.2.2 identity one identity two rfl
    rw [joined_before] at ordered
    rcases List.mem_append.mp firstAt with firstLeft | firstRight
    · have firstBound := left.bounded first firstLeft
      have firstId := row_identity_is_present left first firstLeft
      have firstLow : first.1 - start < leftLayout.eventCount :=
        Nat.sub_lt_left_of_lt_add firstBound.1 firstBound.2
      rcases List.mem_append.mp lastAt with lastLeft | lastRight
      · have lastBound := left.bounded last lastLeft
        have lastId := row_identity_is_present left last lastLeft
        have lastLow : last.1 - start < leftLayout.eventCount :=
          Nat.sub_lt_left_of_lt_add lastBound.1 lastBound.2
        have beforeLeft : leftTree.Before first.2.identity last.2.identity := by
          rcases ordered with one | two | both
          · exact one
          · exact False.elim (disjoint _ firstId (before_endpoints_are_present _ _ _ two).1)
          · exact False.elim (disjoint _ lastId both.2.2)
        have result := left.ordered distinct.1 first last firstLeft lastLeft beforeLeft
        cases serial <;>
          simpa [joinedSource, Source.before, firstLow, lastLow] using result
      · have lastBound := right.bounded last lastRight
        have lastId := row_identity_is_present right last lastRight
        have lastHigh : leftLayout.eventCount ≤ last.1 - start :=
          Nat.le_sub_of_add_le' lastBound.1
        have lastNotLow : ¬ last.1 - start < leftLayout.eventCount := Nat.not_lt_of_ge lastHigh
        have serialTrue : serial = true := by
          rcases ordered with one | two | both
          · exact False.elim (disjoint _ (before_endpoints_are_present _ _ _ one).2 lastId)
          · exact False.elim (disjoint _ firstId (before_endpoints_are_present _ _ _ two).1)
          · exact both.1
        simp [joinedSource, serialTrue, Source.before, firstLow, lastHigh, lastNotLow]
    · have firstBound := right.bounded first firstRight
      have firstId := row_identity_is_present right first firstRight
      have firstHigh : leftLayout.eventCount ≤ first.1 - start :=
        Nat.le_sub_of_add_le' firstBound.1
      have firstNotLow : ¬ first.1 - start < leftLayout.eventCount := Nat.not_lt_of_ge firstHigh
      rcases List.mem_append.mp lastAt with lastLeft | lastRight
      · have lastId := row_identity_is_present left last lastLeft
        rcases ordered with one | two | both
        · exact False.elim (disjoint _ (before_endpoints_are_present _ _ _ one).1 firstId)
        · exact False.elim (disjoint _ lastId (before_endpoints_are_present _ _ _ two).2)
        · exact False.elim (disjoint _ both.2.1 firstId)
      · have lastBound := right.bounded last lastRight
        have lastId := row_identity_is_present right last lastRight
        have lastHigh : leftLayout.eventCount ≤ last.1 - start :=
          Nat.le_sub_of_add_le' lastBound.1
        have lastNotLow : ¬ last.1 - start < leftLayout.eventCount := Nat.not_lt_of_ge lastHigh
        have beforeRight : rightTree.Before first.2.identity last.2.identity := by
          rcases ordered with one | two | both
          · exact False.elim (disjoint _ (before_endpoints_are_present _ _ _ one).1 firstId)
          · exact two
          · exact False.elim (disjoint _ both.2.1 firstId)
        have firstSubtract : first.1 - start - leftLayout.eventCount =
            first.1 - (start + leftLayout.eventCount) := Nat.sub_sub _ _ _
        have lastSubtract : last.1 - start - leftLayout.eventCount =
            last.1 - (start + leftLayout.eventCount) := Nat.sub_sub _ _ _
        have result := right.ordered distinct.2.1 first last firstRight lastRight beforeRight
        cases serial <;>
          simpa [joinedSource, Source.before, firstHigh, firstNotLow, lastHigh,
            lastNotLow, firstSubtract, lastSubtract] using result

theorem left_route_geometry (start : Nat) (resolver : Option Nat) (rightLayout : Source)
    {leftLayout : Source} {tree : Expansion} {rows : List (Nat × Occurrence)}
    (image : Geometry start leftLayout tree rows) :
    Geometry start (.route resolver leftLayout rightLayout) tree rows := by
  refine ⟨image.identified, ?_, ?_⟩
  · intro row present
    have bounds := image.bounded row present
    simp only [Source.eventCount]
    exact ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2
      (Nat.add_le_add_left
        (Nat.le_add_right leftLayout.eventCount rightLayout.eventCount) start)⟩
  · intro unique first last firstAt lastAt ordered
    have one := image.bounded first firstAt
    have two := image.bounded last lastAt
    have firstLow : first.1 - start < leftLayout.eventCount :=
      Nat.sub_lt_left_of_lt_add one.1 one.2
    have lastLow : last.1 - start < leftLayout.eventCount :=
      Nat.sub_lt_left_of_lt_add two.1 two.2
    simpa [Source.before, firstLow, lastLow] using
      image.ordered unique first last firstAt lastAt ordered

theorem right_route_geometry (start : Nat) (resolver : Option Nat) (leftLayout : Source)
    {rightLayout : Source} {tree : Expansion} {rows : List (Nat × Occurrence)}
    (image : Geometry (start + leftLayout.eventCount) rightLayout tree rows) :
    Geometry start (.route resolver leftLayout rightLayout) tree rows := by
  refine ⟨image.identified, ?_, ?_⟩
  · intro row present
    have bounds := image.bounded row present
    simp only [Source.eventCount]
    refine ⟨Nat.le_trans (Nat.le_add_right start leftLayout.eventCount) bounds.1, ?_⟩
    simpa only [Nat.add_assoc] using bounds.2
  · intro unique first last firstAt lastAt ordered
    have one := image.bounded first firstAt
    have two := image.bounded last lastAt
    have firstHigh : leftLayout.eventCount ≤ first.1 - start := Nat.le_sub_of_add_le' one.1
    have firstNotLow : ¬ first.1 - start < leftLayout.eventCount := Nat.not_lt_of_ge firstHigh
    have lastHigh : leftLayout.eventCount ≤ last.1 - start := Nat.le_sub_of_add_le' two.1
    have lastNotLow : ¬ last.1 - start < leftLayout.eventCount := Nat.not_lt_of_ge lastHigh
    have firstSubtract : first.1 - start - leftLayout.eventCount =
        first.1 - (start + leftLayout.eventCount) := Nat.sub_sub _ _ _
    have lastSubtract : last.1 - start - leftLayout.eventCount =
        last.1 - (start + leftLayout.eventCount) := Nat.sub_sub _ _ _
    simpa [Source.before, firstHigh, firstNotLow, lastHigh, lastNotLow,
      firstSubtract, lastSubtract] using image.ordered unique first last firstAt lastAt ordered

theorem actual_selected_rows_have_their_full_identity_geometry
    (choices : Choices) (tree : Padded) (start : Nat) :
    Geometry start tree.layout (tree.erase choices) (selectedRows choices tree start) := by
  induction tree generalizing start with
  | dormant invocation origin body =>
      constructor
      · rfl
      · simp [selectedRows]
      · intro unique first last firstAt
        simp [selectedRows] at firstAt
  | atom event =>
      constructor
      · rfl
      · intro row present
        have equal := List.mem_singleton.mp present
        subst row
        simp [Padded.layout, Source.eventCount]
      · intro unique first last firstAt lastAt ordered
        exact False.elim ordered
  | seq left right ihl ihr | more left right ihl ihr =>
      exact joining_geometry true start (ihl start) (ihr (start + left.layout.eventCount))
  | par left right ihl ihr =>
      exact joining_geometry false start (ihl start) (ihr (start + left.layout.eventCount))
  | route invocation resolver left right ihl ihr =>
      cases selected : choices invocation with
      | left =>
          simpa only [Padded.erase, Padded.layout, selectedRows, selected] using
            left_route_geometry start resolver right.layout (ihl start)
      | right =>
          simpa only [Padded.erase, Padded.layout, selectedRows, selected] using
            right_route_geometry start resolver left.layout (ihr (start + left.layout.eventCount))
  | visit invocation ordinal body ih => exact ih start

theorem actual_semantic_before_is_the_original_padded_slot_order
    (choices : Choices) (tree : Padded)
    (unique : (tree.erase choices).identities.Nodup)
    (firstSlot lastSlot : Nat) (first last : Occurrence)
    (firstAt : (firstSlot, first) ∈ selectedRows choices tree 0)
    (lastAt : (lastSlot, last) ∈ selectedRows choices tree 0)
    (ordered : (tree.erase choices).Before first.identity last.identity) :
    tree.layout.before firstSlot lastSlot = true := by
  simpa only [Nat.sub_zero] using
    (actual_selected_rows_have_their_full_identity_geometry choices tree 0).ordered
      unique (firstSlot, first) (lastSlot, last) firstAt lastAt ordered

#print axioms before_endpoints_are_present
#print axioms joining_geometry
#print axioms actual_selected_rows_have_their_full_identity_geometry
#print axioms actual_semantic_before_is_the_original_padded_slot_order
end Hibana.SelectedReceiptGeometry
