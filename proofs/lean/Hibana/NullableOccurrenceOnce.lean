import Hibana.NullableExpansionWeaveMany

set_option autoImplicit false

/-!
The original source event, its complete structural occurrence identity, and
the finite replay's once-only boundary are different objects. This module
connects them without replacing an occurrence by a carrier call key.

Dormant padding has no selected occurrence. Every enclosing positive or
nullable roll makes an original event repeatable; an event outside ALL such
rolls has one full Instance in any original-source derivation. A checked weave
only relocates that same occurrence. The replay predicates below are the
necessary membership/freshness/acceptance clauses of EPF's existing
SourcePath::check_next, not a substitute for ownership, cut admission, record
provenance, or the complete execution checker.
-/
namespace Hibana.NullableOccurrenceOnce
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave NullablePredecessors

def sourceSite : Source → Address → Nat → Nat → Address
  | .send _, site, _, _ => site
  | .seq left right, site, start, event
  | .par left right, site, start, event
  | .route _ left right, site, start, event =>
      if event < start + left.eventCount then sourceSite left (0 :: site) start event
      else sourceSite right (1 :: site) (start + left.eventCount) event
  | .roll body, site, start, event => sourceSite body (2 :: site) start event

/-- Includes every original roll, not merely nullable rolls or currently
    selected route arms. An outer retained positive roll also permits reuse. -/
def OutsideAllRolls (source : Source) (site : Address) (start event : Nat) : Prop :=
  ∀ roll ∈ sourceRolls source site start, contains roll event = false

theorem the_existing_any_roll_test_supplies_the_full_nonrepeat_condition
    (source : Source) (event : Nat)
    (checked : (sourceRolls source [] 0).any (fun roll => contains roll event) = false) :
    OutsideAllRolls source [] 0 event := by
  intro roll present
  cases inside : contains roll event with
  | false => rfl
  | true =>
      have repeated : (sourceRolls source [] 0).any (fun item => contains item event) = true :=
        List.any_eq_true.mpr ⟨roll, present, inside⟩
      rw [repeated] at checked
      contradiction

theorem an_original_message_has_its_exact_source_bounds
    (source : Source) (start event : Nat) (message : Message)
    (present : (event, message) ∈ source.messageEntries start) :
    start ≤ event ∧ event < start + source.eventCount := by
  induction source generalizing start with
  | send original =>
      have same := congrArg Prod.fst (List.mem_singleton.mp present)
      dsimp only at same
      subst event
      simp [Source.eventCount]
  | seq left right ihl ihr | par left right ihl ihr | route resolver left right ihl ihr =>
      rcases List.mem_append.mp present with first | second
      · have bounded := ihl start first
        simp only [Source.eventCount]
        exact ⟨bounded.1, Nat.lt_of_lt_of_le bounded.2
          (Nat.add_le_add_left (Nat.le_add_right left.eventCount right.eventCount) start)⟩
      · have bounded := ihr (start + left.eventCount) second
        simp only [Source.eventCount]
        refine ⟨Nat.le_trans (Nat.le_add_right start left.eventCount) bounded.1, ?_⟩
        simpa only [Nat.add_assoc] using bounded.2
  | roll body ih => exact ih start present

theorem a_derived_occurrence_has_its_original_source_bounds
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (choices : Choices) (occurrence : Occurrence)
    (present : occurrence ∈ (tree.erase choices).occurrences) :
    start ≤ occurrence.origin ∧ occurrence.origin < start + source.eventCount :=
  an_original_message_has_its_exact_source_bounds source start occurrence.origin occurrence.message
    (derived_selected_messages_have_exact_original_origins derived choices occurrence present)

theorem a_nonrepeating_original_event_keeps_the_exact_full_instance
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (choices : Choices) (occurrence : Occurrence)
    (present : occurrence ∈ (tree.erase choices).occurrences)
    (outside : OutsideAllRolls source site start occurrence.origin) :
    occurrence.identity = ⟨sourceSite source site start occurrence.origin, context⟩ := by
  induction derived with
  | send message site context start =>
      have same := List.mem_singleton.mp present
      subst occurrence
      rfl
  | @seq left right site context start first second a b ihl ihr
  | @par left right site context start first second a b ihl ihr =>
      rcases List.mem_append.mp present with inLeft | inRight
      · have bounded := a_derived_occurrence_has_its_original_source_bounds a choices occurrence inLeft
        have inner : OutsideAllRolls left (0 :: site) start occurrence.origin :=
          fun roll member => outside roll (List.mem_append_left _ member)
        simpa only [sourceSite, if_pos bounded.2] using ihl inLeft inner
      · have bounded := a_derived_occurrence_has_its_original_source_bounds b choices occurrence inRight
        have after : ¬ occurrence.origin < start + left.eventCount :=
          Nat.not_lt_of_ge bounded.1
        have inner : OutsideAllRolls right (1 :: site) (start + left.eventCount) occurrence.origin :=
          fun roll member => outside roll (List.mem_append_right _ member)
        simpa only [sourceSite, if_neg after] using ihr inRight inner
  | @route resolver left right site context start first second a b ihl ihr =>
      cases chosen : choices ⟨site, context⟩ with
      | left =>
          simp only [Padded.erase, chosen] at present
          have bounded := a_derived_occurrence_has_its_original_source_bounds a choices occurrence present
          have inner : OutsideAllRolls left (0 :: site) start occurrence.origin :=
            fun roll member => outside roll (List.mem_append_left _ member)
          simpa only [sourceSite, if_pos bounded.2] using ihl present inner
      | right =>
          simp only [Padded.erase, chosen] at present
          have bounded := a_derived_occurrence_has_its_original_source_bounds b choices occurrence present
          have after : ¬ occurrence.origin < start + left.eventCount :=
            Nat.not_lt_of_ge bounded.1
          have inner : OutsideAllRolls right (1 :: site) (start + left.eventCount) occurrence.origin :=
            fun roll member => outside roll (List.mem_append_right _ member)
          simpa only [sourceSite, if_neg after] using ihr present inner
  | zero allowed => simp [Padded.erase, Expansion.occurrences] at present
  | @once body site context start expanded inner ih =>
      have bounded := a_derived_occurrence_has_its_original_source_bounds inner choices occurrence present
      have excluded := outside ⟨site, body, start⟩ List.mem_cons_self
      have included : contains ⟨site, body, start⟩ occurrence.origin = true :=
        decide_eq_true bounded
      rw [included] at excluded
      contradiction
  | @more body site context start earlier next prior inner ihl ihr =>
      have bounded := a_derived_occurrence_has_its_original_source_bounds
        (Derives.more prior inner) choices occurrence present
      have excluded := outside ⟨site, body, start⟩ List.mem_cons_self
      have included : contains ⟨site, body, start⟩ occurrence.origin = true :=
        decide_eq_true bounded
      rw [included] at excluded
      contradiction

theorem the_same_nonrepeating_origin_has_the_same_instance_in_any_derivation
    {nullable : Address → Bool} {original : Source} {choices firstChoices : Choices}
    {tree firstTree : Padded}
    (derived : Derives nullable original [] [] 0 tree)
    (firstDerived : Derives nullable original [] [] 0 firstTree)
    (first second : Occurrence)
    (one : first ∈ (firstTree.erase firstChoices).occurrences)
    (two : second ∈ (tree.erase choices).occurrences)
    (sameOrigin : first.origin = second.origin)
    (outside : OutsideAllRolls original [] 0 first.origin) :
    first.identity = second.identity ∧ first.identity.enclosing = [] := by
  have firstAt := a_nonrepeating_original_event_keeps_the_exact_full_instance
    firstDerived firstChoices first one outside
  have secondOutside : OutsideAllRolls original [] 0 second.origin := sameOrigin ▸ outside
  have secondAt := a_nonrepeating_original_event_keeps_the_exact_full_instance
    derived choices second two secondOutside
  exact ⟨by rw [firstAt, secondAt, sameOrigin], by rw [firstAt]⟩

private theorem same_key_in_a_nodup_map_is_the_same_member
    {α β : Type} (rows : List α) (key : α → β)
    (unique : (rows.map key).Nodup) (first second : α)
    (one : first ∈ rows) (two : second ∈ rows) (same : key first = key second) :
    first = second := by
  induction rows with
  | nil => simp at one
  | cons head tail ih =>
      have nodup := List.nodup_cons.mp unique
      rcases List.mem_cons.mp one with rfl | firstAt
      · rcases List.mem_cons.mp two with rfl | secondAt
        · rfl
        · exact False.elim (nodup.1 (List.mem_map.mpr ⟨second, secondAt, same.symm⟩))
      · rcases List.mem_cons.mp two with rfl | secondAt
        · exact False.elim (nodup.1 (List.mem_map.mpr ⟨first, firstAt, same⟩))
        · exact ih nodup.2 firstAt secondAt

theorem a_certified_nonrepeating_origin_has_one_selected_layout_position
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree)
    (first second : Nat × Occurrence)
    (one : first ∈ selectedRows choices tree 0)
    (two : second ∈ selectedRows choices tree 0)
    (sameOrigin : first.2.origin = second.2.origin)
    (outside : OutsideAllRolls original [] 0 first.2.origin) :
    first = second := by
  have oneSemantic : first.2 ∈ (tree.erase choices).occurrences := by
    rw [← selected_rows_are_exactly_semantic_erasure choices tree 0]
    exact List.mem_map.mpr ⟨first, one, rfl⟩
  have twoSemantic : second.2 ∈ (tree.erase choices).occurrences := by
    rw [← selected_rows_are_exactly_semantic_erasure choices tree 0]
    exact List.mem_map.mpr ⟨second, two, rfl⟩
  have identities := the_same_nonrepeating_origin_has_the_same_instance_in_any_derivation
    indexed.certificate.derivesOriginal indexed.certificate.derivesOriginal
    first.2 second.2 oneSemantic twoSemantic sameOrigin outside
  have unique : ((selectedRows choices tree 0).map (fun row => row.2.identity)).Nodup := by
    have original := indexed.certificate.unique
    rw [Expansion.identities, ← selected_rows_are_exactly_semantic_erasure choices tree 0,
      List.map_map] at original
    exact original
  exact same_key_in_a_nodup_map_is_the_same_member _ (fun row => row.2.identity)
    unique first second one two identities.1

theorem weaving_does_not_duplicate_a_nonrepeating_original_occurrence
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (first second : Nat × Occurrence)
    (one : first ∈ selectedRows choices newTree 0)
    (two : second ∈ selectedRows choices newTree 0)
    (sameOrigin : first.2.origin = second.2.origin)
    (outside : OutsideAllRolls original [] 0 first.2.origin) :
    first = second := by
  have oldOne := every_new_row_has_the_same_old_value image.rowsChecked one
  have oldTwo := every_new_row_has_the_same_old_value image.rowsChecked two
  have sameOld := a_certified_nonrepeating_origin_has_one_selected_layout_position
    image.indexed _ _ oldOne oldTwo sameOrigin outside
  have firstBound := selected_rows_stay_in_positive_layout choices newTree 0 first one
  have secondBound := selected_rows_stay_in_positive_layout choices newTree 0 second two
  have oneRound := checked_slot_map_has_no_unaccounted_new_position image.mapChecked
    (show first.1 < newTree.layout.eventCount by simpa using firstBound.2)
  have twoRound := checked_slot_map_has_no_unaccounted_new_position image.mapChecked
    (show second.1 < newTree.layout.eventCount by simpa using secondBound.2)
  have sameEvent : first.1 = second.1 := by
    have atOld := congrArg Prod.fst sameOld
    have mapped := congrArg image.mapping.apply atOld
    simpa only [oneRound.2, twoRound.2] using mapped
  have sameOccurrence := congrArg Prod.snd sameOld
  exact Prod.ext sameEvent sameOccurrence

/- Mandatory replay clauses, factored without any source-order relaxation.
   A SEND_POLL is absent from this list: it is a query, not an acceptance.
   Capture provenance and all normalized Binding checks remain upstream. -/
abbrev ReplayPoint := Nat × Phase

def boundaryReady (history : List ReplayPoint) (point : ReplayPoint) : Bool :=
  !history.contains point &&
    match point.2 with
    | .accepted | .committed .local => true
    | .committed .send | .committed .receive => history.contains (point.1, .accepted)

theorem a_sender_publication_requires_its_same_occurrence_acceptance
    (history : List ReplayPoint) (event : Nat)
    (ready : boundaryReady history (event, .committed .send) = true) :
    (event, Phase.accepted) ∈ history :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ready).2

theorem a_receiver_commit_requires_its_same_occurrence_acceptance
    (history : List ReplayPoint) (event : Nat)
    (ready : boundaryReady history (event, .committed .receive) = true) :
    (event, Phase.accepted) ∈ history :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ready).2

theorem an_observed_boundary_never_becomes_fresh_in_a_suffix
    (history between : List ReplayPoint) (point : ReplayPoint) (seen : point ∈ history) :
    boundaryReady (history ++ between) point = false := by
  have present : (history ++ between).contains point = true :=
    List.contains_iff_mem.mpr (List.mem_append_left _ seen)
  simp only [boundaryReady, present, Bool.not_true, Bool.false_and]

theorem a_woven_nonrepeating_event_cannot_be_accepted_again
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (first second : Nat × Occurrence)
    (one : first ∈ selectedRows choices newTree 0)
    (two : second ∈ selectedRows choices newTree 0)
    (sameOrigin : first.2.origin = second.2.origin)
    (outside : OutsideAllRolls original [] 0 first.2.origin)
    (history between : List ReplayPoint)
    (accepted : (first.1, Phase.accepted) ∈ history) :
    boundaryReady (history ++ between) (second.1, Phase.accepted) = false := by
  have same := weaving_does_not_duplicate_a_nonrepeating_original_occurrence
    image first second one two sameOrigin outside
  subst second
  exact an_observed_boundary_never_becomes_fresh_in_a_suffix history between _ accepted

theorem a_published_nonrepeating_event_cannot_supply_a_future_fresh_acceptance
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (first second : Nat × Occurrence)
    (one : first ∈ selectedRows choices newTree 0)
    (two : second ∈ selectedRows choices newTree 0)
    (sameOrigin : first.2.origin = second.2.origin)
    (outside : OutsideAllRolls original [] 0 first.2.origin)
    (history between : List ReplayPoint)
    (sendReady : boundaryReady history (first.1, .committed .send) = true) :
    boundaryReady (history ++ between) (second.1, Phase.accepted) = false :=
  a_woven_nonrepeating_event_cannot_be_accepted_again image first second one two
    sameOrigin outside history between
    (a_sender_publication_requires_its_same_occurrence_acceptance history first.1 sendReady)

#print axioms the_existing_any_roll_test_supplies_the_full_nonrepeat_condition
#print axioms an_original_message_has_its_exact_source_bounds
#print axioms a_derived_occurrence_has_its_original_source_bounds
#print axioms a_nonrepeating_original_event_keeps_the_exact_full_instance
#print axioms the_same_nonrepeating_origin_has_the_same_instance_in_any_derivation
#print axioms a_certified_nonrepeating_origin_has_one_selected_layout_position
#print axioms weaving_does_not_duplicate_a_nonrepeating_original_occurrence
#print axioms a_sender_publication_requires_its_same_occurrence_acceptance
#print axioms a_receiver_commit_requires_its_same_occurrence_acceptance
#print axioms an_observed_boundary_never_becomes_fresh_in_a_suffix
#print axioms a_woven_nonrepeating_event_cannot_be_accepted_again
#print axioms a_published_nonrepeating_event_cannot_supply_a_future_fresh_acceptance
end Hibana.NullableOccurrenceOnce
