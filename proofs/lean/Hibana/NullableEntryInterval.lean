import Hibana.NullableZeroCut
import Hibana.NullableExpansionBinding

set_option autoImplicit false

namespace Hibana.NullableEntryInterval
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullableExpansionBinding

/- The actual request head, loan and return belong to one selected direct
continuation visit. Its existing accepted/committed head supplies the
pre-transfer exclusion. This is immutable source metadata plus current real
progress, not an added reservation field, message or host mode. -/

def directVisit (key : VisitKey) (occurrence : Occurrence) : Bool :=
  key.contains occurrence && decide (occurrence.identity.enclosing =
    ⟨key.scope.site, key.ordinal⟩ :: key.scope.enclosing)

def occurrenceAt (choices : Choices) (tree : Padded) (event : Nat) : Option Occurrence :=
  ((selectedRows choices tree 0).find? fun row => row.1 == event).map Prod.snd

theorem a_located_occurrence_has_its_exact_selected_slot
    {choices : Choices} {tree : Padded} {event : Nat} {occurrence : Occurrence}
    (found : occurrenceAt choices tree event = some occurrence) :
    (event, occurrence) ∈ selectedRows choices tree 0 := by
  unfold occurrenceAt at found
  cases located : (selectedRows choices tree 0).find? (fun row => row.1 == event) with
  | none => simp [located] at found
  | some row =>
      obtain ⟨slot, actual⟩ := row
      have message : actual = occurrence := by simpa [located] using found
      have index : slot = event := by
        simpa using (List.find?_some (p := fun row : Nat × Occurrence => row.1 == event) located)
      subst slot
      subst actual
      exact List.mem_of_find?_eq_some located

structure Interval where
  visit : VisitKey
  head : Nat
  transfer : ReturnCut
  deriving Repr, DecidableEq

def Interval.headFacts (interval : Interval) (source : Source) (head : Binding) : Prop :=
  interval.head < interval.transfer.departure ∧
  source.before interval.head interval.transfer.departure = true ∧
  head.senderActor = interval.transfer.owner ∧
  head.message.sender ≠ head.message.receiver ∧
  (match head.message.payload with | .wire _ => true | .endpoint _ => false) = true

instance (interval : Interval) (source : Source) (head : Binding) :
    Decidable (interval.headFacts source head) := by
  unfold Interval.headFacts
  infer_instance

def Interval.check (interval : Interval) (choices : Choices) (tree : Padded)
    (bindings : Rows) : Bool :=
  interval.transfer.check tree.layout bindings &&
  match row? bindings interval.head,
      occurrenceAt choices tree interval.head,
      occurrenceAt choices tree interval.transfer.departure,
      occurrenceAt choices tree interval.transfer.returned with
  | some head, some headOccurrence, some loanOccurrence, some returnOccurrence =>
      (decide (interval.headFacts tree.layout head) &&
      (directVisit interval.visit headOccurrence &&
        (directVisit interval.visit loanOccurrence && directVisit interval.visit returnOccurrence))) &&
      (selectedRows choices tree 0).all fun row =>
        if interval.visit.contains row.2 && decide (row.1 ≠ interval.head)
        then tree.layout.before interval.head row.1 else true
  | _, _, _, _ => false

theorem a_checked_interval_keeps_the_actual_same_resource_return
    {interval : Interval} {choices : Choices} {tree : Padded} {bindings : Rows}
    (checked : interval.check choices tree bindings = true) :
    interval.transfer.check tree.layout bindings = true :=
  (Bool.and_eq_true_iff.mp checked).1

theorem a_checked_interval_has_one_actual_owner_head_and_context
    {interval : Interval} {choices : Choices} {tree : Padded} {bindings : Rows}
    (checked : interval.check choices tree bindings = true) :
    ∃ head headOccurrence loanOccurrence returnOccurrence,
      row? bindings interval.head = some head ∧
      occurrenceAt choices tree interval.head = some headOccurrence ∧
      occurrenceAt choices tree interval.transfer.departure = some loanOccurrence ∧
      occurrenceAt choices tree interval.transfer.returned = some returnOccurrence ∧
      interval.headFacts tree.layout head ∧
      directVisit interval.visit headOccurrence = true ∧
      directVisit interval.visit loanOccurrence = true ∧
      directVisit interval.visit returnOccurrence = true := by
  have tail := (Bool.and_eq_true_iff.mp checked).2
  cases headAt : row? bindings interval.head with
  | none => simp [headAt] at tail
  | some head =>
    cases occurrenceHead : occurrenceAt choices tree interval.head with
    | none => simp [headAt, occurrenceHead] at tail
    | some headOccurrence =>
      cases occurrenceLoan : occurrenceAt choices tree interval.transfer.departure with
      | none => simp [headAt, occurrenceHead, occurrenceLoan] at tail
      | some loanOccurrence =>
        cases occurrenceReturn : occurrenceAt choices tree interval.transfer.returned with
        | none => simp [headAt, occurrenceHead, occurrenceLoan, occurrenceReturn] at tail
        | some returnOccurrence =>
          simp only [headAt, occurrenceHead, occurrenceLoan, occurrenceReturn] at tail
          have first := Bool.and_eq_true_iff.mp tail
          have headAndContext := Bool.and_eq_true_iff.mp first.1
          have contexts := Bool.and_eq_true_iff.mp headAndContext.2
          have transferContexts := Bool.and_eq_true_iff.mp contexts.2
          exact ⟨head, headOccurrence, loanOccurrence, returnOccurrence,
            rfl, rfl, rfl, rfl, of_decide_eq_true headAndContext.1,
            contexts.1, transferContexts.1, transferContexts.2⟩

theorem different_continuation_visits_cannot_share_a_direct_occurrence
    {first second : VisitKey} {occurrence : Occurrence}
    (site : first.scope.site = second.scope.site)
    (left : directVisit first occurrence = true)
    (right : directVisit second occurrence = true) : first = second :=
  one_occurrence_has_only_one_visit_at_a_given_source_site first second occurrence site
    (Bool.and_eq_true_iff.mp left).1 (Bool.and_eq_true_iff.mp right).1

theorem a_normalized_interval_is_bound_to_an_actual_source_visit
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (interval : Interval)
    (checked : interval.check choices tree indexed.bindings = true) :
    interval.visit ∈ selectedVisitKeys choices tree ∧
      indexed.bindings.map Prod.snd = indexed.path.bindings.map Prod.snd := by
  obtain ⟨_, head, _, _, _, located, _, _, _, context, _, _⟩ :=
    a_checked_interval_has_one_actual_owner_head_and_context checked
  have present := a_located_occurrence_has_its_exact_selected_slot located
  have domain : visitDomain interval.visit choices tree interval.head :=
    ⟨head, present, (Bool.and_eq_true_iff.mp context).1⟩
  exact ⟨certified_visit_domain_binds_a_real_selected_invocation
    indexed.certificate interval.visit interval.head domain,
    indexed_path_preserves_normalized_physical_actors_and_payloads indexed⟩

/-- The real return is a receive because the actual physical actors differ.
The accepted head is visible both before and after publication. -/
def active (interval : Interval) (word : List Point) : Bool :=
  (replay word).observe (.accepted interval.head) &&
    !(replay word).observe (.committed ⟨interval.transfer.returned, .receive⟩)

inductive BodyCall where
  | freshEntry | outgoingCarrier | independentSuffix
  deriving Repr, DecidableEq

def admitsBody (interval : Interval) (word : List Point) : BodyCall → Bool
  | .freshEntry | .outgoingCarrier => !active interval word
  | .independentSuffix => true

theorem a_real_head_excludes_fresh_or_outgoing_R_use_before_its_return
    {interval : Interval} {word : List Point}
    (head : seen word (.accepted interval.head) = true)
    (notReturned : seen word (.committed ⟨interval.transfer.returned, .receive⟩) = false) :
    active interval word = true ∧
    admitsBody interval word .freshEntry = false ∧
    admitsBody interval word .outgoingCarrier = false ∧
    admitsBody interval word .independentSuffix = true := by
  have headVisible := replay_covers_every_actual_observation head
  have returnVisible := replay_committed_rows_are_exact word
    ⟨interval.transfer.returned, .receive⟩
  simp [active, admitsBody, headVisible, returnVisible, notReturned]

theorem the_same_actual_return_releases_the_entry_interval
    {interval : Interval} {word : List Point}
    (returned : seen word (.committed ⟨interval.transfer.returned, .receive⟩) = true) :
    active interval word = false ∧ admitsBody interval word .freshEntry = true ∧
      admitsBody interval word .outgoingCarrier = true := by
  have returnVisible := replay_committed_rows_are_exact word
    ⟨interval.transfer.returned, .receive⟩
  simp [active, admitsBody, returnVisible, returned]

theorem a_checked_interval_return_restores_the_same_affine_value
    {interval : Interval} {choices : Choices} {tree : Padded} {bindings : Rows}
    (checked : interval.check choices tree bindings = true) :
    receiveTransfer bindings interval.transfer.resource interval.transfer.returned
      (.inFlight interval.transfer.returned interval.transfer.borrower interval.transfer.owner) =
        some (.held interval.transfer.owner) :=
  (a_checked_excursion_moves_and_restores_the_actual_value
    (a_checked_interval_keeps_the_actual_same_resource_return checked)).2.2.2

/- At the actual head admission the zero/drained cut already accounts for
every prior incoming acceptance. During the resulting interval fresh B
entries and R-carried sends are refused; independent50 suffix work remains
admissible. The actual loan later reads the ordinary affine/lease checks. -/
theorem the_head_cut_drains_prior_inputs_and_excludes_new_R_calls
    {source : Source} {bindings : Rows} {body : Body} {owner : Nat}
    {resource : EndpointKey} {witnesses : List (Nat × Witness)} {before : List Point}
    {interval : Interval}
    (history : History source bindings body before)
    (cut : zeroOrDrained source bindings body owner resource witnesses
      (replay before).observe = true)
    (notReturned : seen (.accepted interval.head :: before)
      (.committed ⟨interval.transfer.returned, .receive⟩) = false) :
    (∀ row ∈ bindings, originalBodyDomain body row.1 = true →
      row.2.message.receiver = resource → seen before (.accepted row.1) = true →
      seen before (receivePoint row) = true) ∧
    admitsBody interval (.accepted interval.head :: before) .freshEntry = false ∧
    admitsBody interval (.accepted interval.head :: before) .outgoingCarrier = false ∧
    admitsBody interval (.accepted interval.head :: before) .independentSuffix = true := by
  refine ⟨?_, ?_⟩
  · intro row present inside addressed accepted
    exact an_accepted_input_at_the_checked_cut_has_its_actual_receipt history cut
      present inside addressed accepted
  · have exclusion := a_real_head_excludes_fresh_or_outgoing_R_use_before_its_return
      (by simp [seen] : seen (.accepted interval.head :: before) (.accepted interval.head) = true)
      notReturned
    exact exclusion.2

end Hibana.NullableEntryInterval
