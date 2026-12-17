import Hibana.NullableExpansionWeaveMany
import Hibana.NullableOccurrenceOnce

set_option autoImplicit false

/-!
Source/capture-derived candidate priority for a temporary resolver refusal.
The candidate is not a runtime cursor or an admission certificate. The
unchanged complete checker must still validate each original source cut,
Binding, issuance, route context and actual observation.

The finite factor below separates only one existing ordinary wire head from
the intervening body prefix. It does not place a hypothetical complete loan
cycle before later actual work. It preserves all full occurrence values and
adds no ordering constraint; the only removed edges are from the intervening
prefix to that head. Such an edge still needs an actual original nullable cut
in CheckedMany. No change is made to the conservative prospective-graft rule.
-/
namespace Hibana.NullableResolverProposal
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave NullableExpansionWeaveMany

def serial (before through : Padded) (head : Occurrence) (after : Padded) : Padded :=
  .seq before (.seq through (.seq (.atom head) after))

def separated (before through : Padded) (head : Occurrence) (after : Padded) : Padded :=
  .seq before (.seq (.par (.atom head) through) after)

theorem head_separation_keeps_every_positive_layout_slot
    (before through after : Padded) (head : Occurrence) :
    (serial before through head after).layout.eventCount =
      (separated before through head after).layout.eventCount := by
  simp only [serial, separated, Padded.layout, Source.eventCount]
  omega

theorem head_separation_keeps_all_selected_occurrences_with_full_context
    (choices : Choices) (before through after : Padded) (head : Occurrence) :
    ((serial before through head after).erase choices).occurrences.Perm
      ((separated before through head after).erase choices).occurrences := by
  simpa only [serial, separated, Padded.erase, Expansion.occurrences,
    List.singleton_append, List.append_assoc] using
    (List.Perm.append_left (before.erase choices).occurrences
      (List.perm_middle :
        ((through.erase choices).occurrences ++ head :: (after.erase choices).occurrences).Perm
          (head :: ((through.erase choices).occurrences ++ (after.erase choices).occurrences))))

theorem head_separation_keeps_every_original_route_selection
    (choices : Choices) (before through after : Padded) (head : Occurrence) :
    (serial before through head after).selections choices =
      (separated before through head after).selections choices := by
  simp [serial, separated, Padded.selections]

private theorem layout_values_ignore_position (tree : Padded) (start : Nat) :
    (layoutRows tree start).map Prod.snd = (layoutRows tree 0).map Prod.snd := by
  induction tree generalizing start with
  | dormant => simp [layoutRows, List.map_map]
  | atom => simp [layoutRows]
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp only [layoutRows, List.map_append]
      rw [ihl start, ihr (start + left.layout.eventCount), ihr (0 + left.layout.eventCount)]
  | route invocation resolver left right ihl ihr =>
      simp only [layoutRows, List.map_append]
      rw [ihl start, ihr (start + left.layout.eventCount), ihr (0 + left.layout.eventCount)]
  | visit invocation ordinal body ih => exact ih start

theorem head_separation_keeps_all_dormant_and_unselected_layout_tokens
    (before through after : Padded) (head : Occurrence) :
    ((layoutRows (serial before through head after) 0).map Prod.snd).Perm
      ((layoutRows (separated before through head after) 0).map Prod.snd) := by
  simp only [serial, separated, layoutRows, List.map_append, List.map_cons, List.map_nil]
  simp only [layout_values_ignore_position]
  simpa only [List.singleton_append, List.append_assoc] using
    (List.Perm.append_left ((layoutRows before 0).map Prod.snd)
      (List.perm_middle :
        (((layoutRows through 0).map Prod.snd) ++ .operation head ::
          ((layoutRows after 0).map Prod.snd)).Perm
        (.operation head :: (((layoutRows through 0).map Prod.snd) ++
          ((layoutRows after 0).map Prod.snd)))))

private theorem local_identities (through after : Expansion) (head : Occurrence)
    (identity : Instance) :
    identity ∈ (Expansion.seq through (.seq (.atom head) after)).identities ↔
      identity ∈ (Expansion.seq (.par (.atom head) through) after).identities := by
  simp [Expansion.identities, Expansion.occurrences, List.mem_append, or_left_comm]

private theorem local_order_exact (through after : Expansion) (head : Occurrence)
    (first second : Instance) :
    (Expansion.seq through (.seq (.atom head) after)).Before first second ↔
      (Expansion.seq (.par (.atom head) through) after).Before first second ∨
        (first ∈ through.identities ∧ second = head.identity) := by
  have old :
      (Expansion.seq through (.seq (.atom head) after)).Before first second ↔
        through.Before first second ∨ after.Before first second ∨
          (first = head.identity ∧ second ∈ after.identities) ∨
          (first ∈ through.identities ∧ (second = head.identity ∨ second ∈ after.identities)) := by
    simp [Expansion.Before, Expansion.identities, Expansion.occurrences, or_assoc]
  have fresh :
      (Expansion.seq (.par (.atom head) through) after).Before first second ↔
        through.Before first second ∨ after.Before first second ∨
          ((first = head.identity ∨ first ∈ through.identities) ∧ second ∈ after.identities) := by
    simp [Expansion.Before, Expansion.identities, Expansion.occurrences]
  rw [old, fresh]
  constructor
  · intro previous
    rcases previous with insideThrough | insideAfter | fromHead | across
    · exact Or.inl (Or.inl insideThrough)
    · exact Or.inl (Or.inr (Or.inl insideAfter))
    · exact Or.inl (Or.inr (Or.inr ⟨Or.inl fromHead.1, fromHead.2⟩))
    · rcases across.2 with toHead | toAfter
      · exact Or.inr ⟨across.1, toHead⟩
      · exact Or.inl (Or.inr (Or.inr ⟨Or.inr across.1, toAfter⟩))
  · intro candidate
    rcases candidate with kept | removed
    · rcases kept with insideThrough | insideAfter | across
      · exact Or.inl insideThrough
      · exact Or.inr (Or.inl insideAfter)
      · rcases across.1 with fromHead | fromThrough
        · exact Or.inr (Or.inr (Or.inl ⟨fromHead, across.2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨fromThrough, Or.inr across.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨removed.1, Or.inl removed.2⟩))

theorem only_the_intervening_prefix_to_head_edges_are_removed
    (choices : Choices) (before through after : Padded) (head : Occurrence)
    (first second : Instance) :
    ((serial before through head after).erase choices).Before first second ↔
      ((separated before through head after).erase choices).Before first second ∨
        (first ∈ (through.erase choices).identities ∧ second = head.identity) := by
  let old := Expansion.seq (through.erase choices) (.seq (.atom head) (after.erase choices))
  let fresh := Expansion.seq (.par (.atom head) (through.erase choices)) (after.erase choices)
  have members := local_identities (through.erase choices) (after.erase choices) head second
  have order := local_order_exact (through.erase choices) (after.erase choices) head first second
  change ((before.erase choices).Before first second ∨ old.Before first second ∨
      (first ∈ (before.erase choices).identities ∧ second ∈ old.identities)) ↔
    ((before.erase choices).Before first second ∨ fresh.Before first second ∨
      (first ∈ (before.erase choices).identities ∧ second ∈ fresh.identities)) ∨
      (first ∈ (through.erase choices).identities ∧ second = head.identity)
  constructor
  · intro previous
    rcases previous with inside | middle | across
    · exact Or.inl (Or.inl inside)
    · rcases order.mp middle with kept | removed
      · exact Or.inl (Or.inr (Or.inl kept))
      · exact Or.inr removed
    · exact Or.inl (Or.inr (Or.inr ⟨across.1, members.mp across.2⟩))
  · intro candidate
    rcases candidate with kept | removed
    · rcases kept with inside | middle | across
      · exact Or.inl inside
      · exact Or.inr (Or.inl (order.mpr (Or.inl middle)))
      · exact Or.inr (Or.inr ⟨across.1, members.mpr across.2⟩)
    · exact Or.inr (Or.inl (order.mpr (Or.inr removed)))

theorem head_separation_does_not_add_a_dependency_to_the_actual_continuing_word
    (choices : Choices) (before through after : Padded) (head : Occurrence)
    (first second : Instance)
    (edge : ((separated before through head after).erase choices).Before first second) :
    ((serial before through head after).erase choices).Before first second :=
  (only_the_intervening_prefix_to_head_edges_are_removed
    choices before through after head first second).mpr (Or.inl edge)

theorem every_separation_discharge_still_requires_the_original_nullable_invocation
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (checked : CheckedMany nullable original choices oldTree newTree)
    {first second : Nat × Occurrence}
    (one : first ∈ selectedRows choices oldTree 0)
    (two : second ∈ selectedRows choices oldTree 0)
    (oldEdge : oldTree.layout.before first.1 second.1 = true)
    (missing : newTree.layout.before (checked.image.mapping.apply first.1)
      (checked.image.mapping.apply second.1) = false) :
    ∃ cut ∈ checked.cuts,
      cut.roll ∈ sourceRolls original [] 0 ∧ nullable cut.roll.site = true ∧
      cut.key ∈ selectedVisitKeys choices oldTree ∧ cut.discharges first.2 second.2 = true :=
  every_omitted_edge_has_an_actual_original_nullable_invocation
    checked.cuts checked.edgesChecked one two oldEdge missing

theorem an_extra_count_candidate_is_still_the_exact_original_roll_source
    {nullable : Address → Bool} {body : Source} {site : Address}
    {context : List Stamp} {start : Nat} {earlier next : Padded}
    (prior : Derives nullable (.roll body) site context start earlier)
    (fresh : Derives nullable body (2 :: site)
      (⟨site, earlier.nextVisit ⟨site, context⟩⟩ :: context) start next) :
    Derives nullable (.roll body) site context start
      (.more earlier (.visit ⟨site, context⟩ (earlier.nextVisit ⟨site, context⟩) next)) :=
  .more prior fresh

theorem an_extra_count_candidate_keeps_all_previous_full_occurrences
    (choices : Choices) (scope : Instance) (earlier next : Padded) :
    ((Padded.more earlier (.visit scope (earlier.nextVisit scope) next)).erase choices).occurrences =
      (earlier.erase choices).occurrences ++ (next.erase choices).occurrences := rfl

theorem redundant_empty_more_remains_excluded
    (choices : Choices) (scope : Instance) (earlier next : Padded)
    (empty : (next.erase choices).occurrences = []) :
    ¬ (Padded.more earlier (.visit scope (earlier.nextVisit scope) next)).Canonical choices := by
  simp [Padded.Canonical, Padded.erase, empty]

theorem checked_proposal_preserves_every_actual_capture_and_binding
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (checked : CheckedMany nullable original choices oldTree newTree)
    (point : NullableExpansionGraft.CapturePoint) (binding : Binding)
    (selected : (point.event, point.occurrence) ∈ selectedRows choices oldTree 0)
    (bound : (point.event, binding) ∈ checked.image.indexed.bindings) :
    ((moveCapture checked.image.mapping point).event, point.occurrence) ∈
        selectedRows choices newTree 0 ∧
      ((moveCapture checked.image.mapping point).event, binding) ∈ checked.image.bindings ∧
      (moveCapture checked.image.mapping point).producer = point.producer ∧
      (moveCapture checked.image.mapping point).ordinal = point.ordinal ∧
      (moveCapture checked.image.mapping point).phase = point.phase ∧
      (moveCapture checked.image.mapping point).occurrence = point.occurrence :=
  multiple_cuts_do_not_drop_a_partial_body_capture checked point binding selected bound

theorem checked_proposal_still_uses_the_original_unique_issuance
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (checked : CheckedMany nullable original choices oldTree newTree) :
    checked.image.normalization.issuance =
      checked.image.indexed.certificate.originalNormalization.issuance :=
  multiple_cuts_preserve_the_original_resource_issuance checked

/-- Finite source/capture proposal keys, not workflow state or a completeness
claim. One actual refusal can try each original selected head. Every key is
still checked against its original scope, actor, branch and full invocation. -/
def proposalKeys (records slots : Nat) : List (Nat × Nat) :=
  anchorCandidates records slots

theorem every_bounded_refusal_and_head_pair_is_available
    (records slots record slot : Nat) (recordBound : record < records) (slotBound : slot < slots) :
    (record, slot) ∈ proposalKeys records slots :=
  every_bounded_source_scope_and_slot_is_enumerated records slots record slot recordBound slotBound

theorem the_additional_proposal_catalogue_is_bounded_by_actual_input
    (records slots : Nat) : (proposalKeys records slots).length = records * slots :=
  the_source_locator_catalogue_has_a_source_derived_finite_bound records slots

/-- Postorder storage uses three words for each of the original full binary
nodes. It is linear in actual expanded slots, not derivation capacity squared.
All arithmetic and caller bounds must be checked before Rust slicing. -/
def copiedNodeWords (slots : Nat) : Nat := 3 * (2 * slots - 1)

theorem copied_nodes_need_at_most_six_words_per_actual_slot (slots : Nat) :
    copiedNodeWords slots ≤ 6 * slots := by
  unfold copiedNodeWords
  omega

end Hibana.NullableResolverProposal
