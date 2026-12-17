import PendingRestorationLoan
import NestedSourceRestoration
import CataloguedPhysicalCalls
import RestorationResumption

/-! Final source/transport cuts for the all-raw restoration certificate.
The FIFO and phase-count helpers below are copied from canonical16
SourceHandoffWord. Actual per-channel accepted/received records, pending public
operation slots and physical transfer observations remain explicit, ordinary
implementation-correspondence boundaries. No predicate assuming safe reentry,
R custody from G custody, or an invented shared visit appears as an input.
-/

namespace Hibana.RestorationTransportCuts
open EndpointDelegation EndpointTransfer
open RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open RetainedCallHistory RetainedHandoffCounts
open PartialRetainedGroup PendingRestorationLoan NestedSourceWord NestedHandoffCounts
open RawRestorationCatalogue CataloguedPhysicalCalls RestorationCustodyBalance

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem excluding_one_direction_keeps_every_other_channel
    (entries : List SourceAcceptance) (excluded channel : TransportChannel) :
    sourceChannelEntries (entries.filter (fun entry => !decide (entry.channel = excluded))) channel =
      if channel = excluded then [] else sourceChannelEntries entries channel := by
  by_cases same : channel = excluded
  · subst channel
    simp only [sourceChannelEntries, List.filter_filter, Bool.and_not_self, ite_true]
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      simpa only [List.filter_cons, Bool.false_eq_true, if_false] using ih
  · simp only [sourceChannelEntries, List.filter_filter, if_neg same]
    apply List.filter_congr
    intro entry _
    by_cases atChannel : entry.channel = channel <;> simp_all

private theorem fifo_prefixes_bound_every_receipt_predicate
    (receipts entries : List SourceAcceptance)
    (prefixes : ∀ channel, List.Sublist (sourceChannelEntries receipts channel) (sourceChannelEntries entries channel))
    (predicate : SourceAcceptance → Bool) :
    receipts.countP predicate ≤ entries.countP predicate := by
  cases receipts with
  | nil => simp
  | cons head rest =>
    let belongs : SourceAcceptance → Bool := fun entry => decide (entry.channel = head.channel)
    have within : (sourceChannelEntries (head :: rest) head.channel).countP predicate ≤
        (sourceChannelEntries entries head.channel).countP predicate := (prefixes head.channel).countP_le
    have outsidePrefixes : ∀ channel,
        List.Sublist (sourceChannelEntries ((head :: rest).filter (fun entry => !belongs entry)) channel)
          (sourceChannelEntries (entries.filter (fun entry => !belongs entry)) channel) := by
      intro channel
      change List.Sublist (sourceChannelEntries ((head :: rest).filter (fun entry => !decide (entry.channel = head.channel))) channel) _
      rw [excluding_one_direction_keeps_every_other_channel,
        excluding_one_direction_keeps_every_other_channel]
      split
      · exact .refl _
      · exact prefixes channel
    have outside := fifo_prefixes_bound_every_receipt_predicate
      ((head :: rest).filter (fun entry => !belongs entry))
      (entries.filter (fun entry => !belongs entry)) outsidePrefixes predicate
    have before := List.countP_eq_countP_filter_add (head :: rest) predicate belongs
    have after := List.countP_eq_countP_filter_add entries predicate belongs
    change ((head :: rest).filter belongs).countP predicate ≤ (entries.filter belongs).countP predicate at within
    omega
termination_by receipts.length
decreasing_by
  simp only [List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  have bound := List.length_filter_le (fun entry : SourceAcceptance => !decide (entry.channel = head.channel)) rest
  simp_all only [List.length_cons]
  omega

private theorem ordered_source_phases_have_their_exact_prefix_difference
    {rows word : List Nat} {leftIndex rightIndex left right : Nat}
    (distinct : rows.Nodup) (ordered : sourceFrameWord rows word)
    (leftAt : rows[leftIndex]? = some left) (rightAt : rows[rightIndex]? = some right)
    (before : leftIndex < rightIndex) :
    ∀ count, count ≤ word.length →
      (word.take count).count left = (word.take count).count right +
        if leftIndex < count % rows.length ∧ count % rows.length ≤ rightIndex then 1 else 0 := by
  have leftBound := (List.getElem?_eq_some_iff.mp leftAt).1
  have rightBound := (List.getElem?_eq_some_iff.mp rightAt).1
  have positive : 0 < rows.length := by omega
  have two : 1 < rows.length := by omega
  intro count
  induction count with
  | zero => intro bound; simp
  | succ count ih =>
    intro bound
    have within : count < word.length := by omega
    have prior := ih (by omega)
    have nextAt := ordered count word[count] (List.getElem?_eq_some_iff.mpr ⟨within, rfl⟩)
    have positionBound := Nat.mod_lt count positive
    have leftNext : word[count] = left ↔ count % rows.length = leftIndex := by
      constructor
      · intro same
        have atLeft : rows[count % rows.length]? = some left := by simpa only [same] using nextAt
        apply (List.getElem?_inj positionBound distinct).mp
        exact atLeft.trans leftAt.symm
      · intro same
        exact Option.some.inj ((by simpa only [same] using nextAt : rows[leftIndex]? = some word[count]).symm.trans leftAt)
    have rightNext : word[count] = right ↔ count % rows.length = rightIndex := by
      constructor
      · intro same
        have atRight : rows[count % rows.length]? = some right := by simpa only [same] using nextAt
        apply (List.getElem?_inj positionBound distinct).mp
        exact atRight.trans rightAt.symm
      · intro same
        exact Option.some.inj ((by simpa only [same] using nextAt : rows[rightIndex]? = some word[count]).symm.trans rightAt)
    have nextPosition :
        (count + 1) % rows.length =
          if count % rows.length + 1 = rows.length then 0 else count % rows.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt two]
      by_cases wraps : count % rows.length + 1 = rows.length
      · simp only [wraps, Nat.mod_self, if_true]
      · have below : count % rows.length + 1 < rows.length := by omega
        simp only [Nat.mod_eq_of_lt below, if_neg wraps]
    rw [List.take_succ_eq_append_getElem within]
    have leftIncrement : ([word[count]] : List Nat).count left =
        if count % rows.length = leftIndex then 1 else 0 := by
      simp only [List.count_singleton, beq_iff_eq, leftNext]
    have rightIncrement : ([word[count]] : List Nat).count right =
        if count % rows.length = rightIndex then 1 else 0 := by
      simp only [List.count_singleton, beq_iff_eq, rightNext]
    simp only [List.count_append, leftIncrement, rightIncrement]
    rw [nextPosition]
    clear leftNext rightNext
    by_cases wrap : count % rows.length + 1 = rows.length
    all_goals
      simp only [wrap, if_true, if_false]
      by_cases atLeft : count % rows.length = leftIndex <;>
        by_cases atRight : count % rows.length = rightIndex <;>
        by_cases oldLeft : leftIndex < count % rows.length <;>
        by_cases oldRight : count % rows.length ≤ rightIndex <;>
        by_cases newLeft : leftIndex < count % rows.length + 1 <;>
        by_cases newRight : count % rows.length + 1 ≤ rightIndex
      all_goals simp_all only [if_true, if_false, Nat.not_lt_zero, false_and, true_and, and_true,
        Nat.le_refl, Nat.lt_irrefl, not_true_eq_false, not_false_eq_true, Nat.add_zero]
      all_goals first | exact False.elim (by omega) | omega

/-- Exact completed source cycles have no unmatched committed loan. -/
theorem a_completed_pair_word_has_equal_loan_and_return_counts
    {loan returned : Nat} {word : List Nat}
    (different : loan ≠ returned)
    (ordered : sourceFrameWord [loan, returned] word)
    (complete : word.length % 2 = 0) : word.count loan = word.count returned := by
  have exactCounts := ordered_source_phases_have_their_exact_prefix_difference
    (by simp [different]) ordered (leftIndex := 0) (rightIndex := 1)
    (left := loan) (right := returned) rfl rfl (by decide) word.length (Nat.le_refl _)
  simpa only [List.take_length, List.length_cons, List.length_nil, complete,
    Nat.lt_irrefl, false_and, if_false, Nat.add_zero] using exactCounts

/-- This is derived from the actual checked departure and current prefix;
there is no balanced-count premise. Partial prefixes cannot disappear. -/
theorem an_admitted_departure_closes_every_committed_Dose_pair
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session loan returned departure : Nat} {first last : ActorProgressObservation}
    {records : List ActorCommitRecord} {sample : SourceSendAdmission}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (ordered : departureAfterReturn group returned departure = true)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (imageAt : sample.image = image) (isDeparture : sample.event = departure)
    (origin : PreparedBase image choreo last sample.base)
    (checked : sample.check choreo session = true) :
    (commitRows records).count loan = (commitRows records).count returned := by
  obtain ⟨wordOrdered, cycles, position, initialSegment, known, balance⟩ :=
    an_actual_nested_history_has_its_exact_source_word_and_prefix covers history initial
  have lengthAt : group.rows.length = 2 := by simp [rows]
  have notPending : position ≠ 1 := by
    intro same
    subst position
    exact a_known_pending_return_excludes_the_checked_source_departure rows covers ordered
      initialSegment (known (by decide) (by simp [rows])) imageAt isDeparture origin checked
  have bounds := initialSegment.1
  have boundary : position = 0 ∨ position = 2 := by omega
  have complete : (groupWord group.rows records).length % 2 = 0 := by
    rw [lengthAt] at balance
    rcases boundary with empty | full <;> omega
  have different : loan ≠ returned := by simpa [rows] using group.distinct
  have equation := a_completed_pair_word_has_equal_loan_and_return_counts different
    (by simpa only [rows] using wordOrdered) complete
  have loanCount := an_ordered_group_counts_all_its_own_real_commits records (by simp [rows] : loan ∈ group.rows)
  have returnCount := an_ordered_group_counts_all_its_own_real_commits records (by simp [rows] : returned ∈ group.rows)
  simpa only [loanCount, returnCount] using equation

/-- reserve_transfer_out starts with every slot idle and changes the payload's
primary slot to SendPayload. The owned payload keeps the exclusive R value;
these are observations of that existing lease, not an added runtime flag. -/
def payloadLeaseSlots (slots : List PublicOperationPhase) : Bool :=
  slots.all fun phase => decide (phase = .idle ∨ phase = .sendPayload)

theorem a_held_payload_slot_cannot_begin_an_R_carrier_send :
    (transitionPublicOperation .sendPayload .beginSend).lease = .rejected ∧
      (transitionPublicOperation .sendPayload .beginBranchSend).lease = .rejected := by
  exact ⟨rfl, rfl⟩

/-- A retained original loan call owns a real Send or BranchSend slot of R.
Both the pre-reservation all-idle cut and the prepared payload cut exclude it.
The latter allows the real SendPayload phase at R transport acceptance. -/
theorem actual_R_payload_slots_exclude_unpublished_Dose_acceptances
    {pending : List SourceAcceptance} {loan : Nat} {slots : List PublicOperationPhase}
    (leased : ∀ entry ∈ pending, entry.sample.event = loan →
      ∃ phase ∈ slots, phase = .send ∨ phase = .branchSend)
    (prepared : payloadLeaseSlots slots = true) :
    (acceptedRows pending).count loan = 0 := by
  apply List.count_eq_zero.mpr
  intro member
  obtain ⟨entry, inPending, same⟩ := List.mem_map.mp member
  obtain ⟨phase, present, busy⟩ := leased entry inPending same
  have payload := of_decide_eq_true (List.all_eq_true.mp prepared phase present)
  rcases busy with rfl | rfl <;> simp at payload

theorem an_actual_departure_has_received_all_preceding_Dose_acceptances
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session loan returned departure : Nat} {first last : ActorProgressObservation}
    {records calls entries published pending} {sample : SourceSendAdmission}
    {slots : List PublicOperationPhase}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (ordered : departureAfterReturn group returned departure = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (identity : image.sourceRowIdentityCheck = true)
    (sending : image.sourceRowSide? loan = some .send)
    (imageAt : sample.image = image) (isDeparture : sample.event = departure)
    (origin : PreparedBase image choreo last sample.base)
    (checked : sample.check choreo session = true)
    (leased : ∀ entry ∈ pending, entry.sample.event = loan →
      ∃ phase ∈ slots, phase = .send ∨ phase = .branchSend)
    (prepared : payloadLeaseSlots slots = true) :
    (acceptedRows entries).count loan = (commitRows records).count returned := by
  have noPending := actual_R_payload_slots_exclude_unpublished_Dose_acceptances leased prepared
  have source := an_admitted_departure_closes_every_committed_Dose_pair rows covers ordered
    (the_call_chronology_has_its_actual_retained_source_history history) initial
    imageAt isDeparture origin checked
  have accepted := actual_acceptances_are_exactly_publications_and_pending_calls (event := loan) history identity
  have published := every_send_row_commit_is_a_matched_actual_publication history sending
  rw [accepted, noPending, Nat.add_zero, ← published]
  exact source

/-- Direct extraction of the actual logical sender view check before I/O. -/
theorem a_checked_source_send_requires_its_actual_sending_view
    {sample : SourceSendAdmission} {choreo : Choreo} {session : Nat}
    {data : DecodedActorOrder} {path : NormalizedPath} {row : DecodedActorRow}
    (decoded : sample.image.decodeActorOrder? choreo = some data)
    (pathAt : data.normalized.paths[sample.pathIndex]? = some path)
    (rowAt : data.rows[sample.event]? = some row)
    (checked : sample.check choreo session = true) :
    sample.base.viewIssued row.view = true := by
  unfold SourceSendAdmission.check at checked
  have rest := (Bool.and_eq_true_iff.mp checked).2
  cases entryAt : path.bindings.find? (fun entry => entry.1 == row.actionId.event) with
  | none => simp [decoded, pathAt, rowAt, entryAt] at rest
  | some entry =>
      simp only [decoded, pathAt, rowAt, entryAt, Bool.and_eq_true, and_assoc] at rest
      have issued := rest.2.2.2.2.2.2.1
      exact (Bool.and_eq_true_iff.mp issued).1

theorem actual_retained_preparation_preserves_every_view_issuance
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before base : ActorProgressObservation} (view : Nat)
    (origin : PreparedBase image choreo before base) :
    base.viewIssued view = before.viewIssued view := by
  cases origin with
  | current => rfl
  | fresh prepared =>
      obtain ⟨_, _, _, _, _, baseAt, _⟩ :=
        a_prepared_retained_reset_has_its_exact_source_checks (group := group) prepared
      rw [baseAt]
      rfl

theorem an_absent_R_view_cannot_accept_its_carried_Dose_loan
    {sample : SourceSendAdmission} {choreo : Choreo} {session receiver : Nat}
    {data : DecodedActorOrder} {path : NormalizedPath} {row : DecodedActorRow}
    (decoded : sample.image.decodeActorOrder? choreo = some data)
    (pathAt : data.normalized.paths[sample.pathIndex]? = some path)
    (rowAt : data.rows[sample.event]? = some row)
    (carrier : row.view = receiver)
    (absent : sample.base.viewIssued receiver = false)
    (checked : sample.check choreo session = true) : False := by
  have issued := a_checked_source_send_requires_its_actual_sending_view decoded pathAt rowAt checked
  rw [carrier, absent] at issued
  cases issued

/-- The records here are matched by the existing authentic source receive
pair and actual physical FIFO cursor. They are not another protocol word. -/
structure FifoCut where
  entries : List SourceAcceptance
  receipts : List SourceAcceptance
  delivered : TransportChannel → Nat
  prefixes : ∀ channel, sourceChannelEntries receipts channel =
    (sourceChannelEntries entries channel).take (delivered channel)

def sourceCount (entries : List SourceAcceptance) (event : Nat) : Nat :=
  (entries.map SourceAcceptance.event).count event

theorem actual_matching_FIFO_cuts_bound_every_source_receipt (cut : FifoCut) (event : Nat) :
    sourceCount cut.receipts event ≤ sourceCount cut.entries event := by
  have bound := fifo_prefixes_bound_every_receipt_predicate cut.receipts cut.entries
    (fun channel => by rw [cut.prefixes channel]; exact List.take_sublist _ _)
    (fun entry => entry.event == event)
  simpa only [sourceCount, List.count_eq_countP, List.countP_map] using bound

/-- This records a source-checked later attempted loan through an absent R.
Finite all-raw classification supplies row.view = R; actual R absence supplies
the observed zero header. It is not a premise saying that the loan is safe. -/
structure AbsentCarrierAttempt (entry : SourceAcceptance) (choreo : Choreo) (session receiver : Nat) where
  data : DecodedActorOrder
  path : NormalizedPath
  row : DecodedActorRow
  decoded : entry.sample.image.decodeActorOrder? choreo = some data
  pathAt : data.normalized.paths[entry.sample.pathIndex]? = some path
  rowAt : data.rows[entry.sample.event]? = some row
  carrier : row.view = receiver
  absent : entry.sample.base.viewIssued receiver = false
  checked : entry.sample.check choreo session = true

theorem a_R_absence_interval_adds_no_carried_Dose_acceptance
    {later : List SourceAcceptance} {event receiver session : Nat} {choreo : Choreo}
    (attempts : ∀ entry ∈ later, entry.event = event →
      Nonempty (AbsentCarrierAttempt entry choreo session receiver)) :
    sourceCount later event = 0 := by
  apply List.count_eq_zero.mpr
  intro member
  obtain ⟨entry, inLater, same⟩ := List.mem_map.mp member
  obtain ⟨attempt⟩ := attempts entry inLater same
  exact an_absent_R_view_cannot_accept_its_carried_Dose_loan
    attempt.decoded attempt.pathAt attempt.rowAt attempt.carrier attempt.absent attempt.checked

/-- Pointwise immutable source identity, rather than a coincidence of total
numbers, supplies the projection equalities used by the cuts below. -/
theorem pointwise_source_identity_supplies_the_actual_count_projection
    {items : List α} {left right : α → Bool}
    (same : ∀ item ∈ items, left item = right item) :
    items.countP left = items.countP right := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.countP_cons, same head List.mem_cons_self,
        ih (fun item member => same item (List.mem_cons_of_mem head member))]

/-- One completely observed Dose interval. The owner chronology ends at an
actual R departure. The later accepted entries are observed while that exact
R header remains absent at O. Frame projections use the immutable global
source event and authentic SourceReceivePair/FIFO records, including accepted
calls whose original sender Future has not yet published. The four projection
equalities are obtained pointwise from that correspondence and raw02, not from
a claim about whether G or R is currently usable. -/
structure DoseInterval (choreo : Choreo) (session : Nat)
    (actualRecords : List ActorCommitRecord) (actualEntries : List SourceAcceptance) where
  receivedG : Nat
  returnedG : Nat
  ownerImage : RustDescriptorImage
  group : SourceOrderGroup ownerImage choreo
  loan : Nat
  returned : Nat
  departure : Nat
  receiver : Nat
  first : ActorProgressObservation
  last : ActorProgressObservation
  records : List ActorCommitRecord
  calls : List SourceCallBoundary
  entries : List SourceAcceptance
  published : List (SourceAcceptance × ActorCommitRecord)
  pending : List SourceAcceptance
  slots : List PublicOperationPhase
  sample : SourceSendAdmission
  rows : group.rows = [loan, returned]
  covers : retainedChoicesCovered group = true
  ordered : departureAfterReturn group returned departure = true
  history : Calls ownerImage choreo session first last records calls entries published pending
  initial : ∀ event ∈ group.rows, first.doneState.done event = false
  identity : ownerImage.sourceRowIdentityCheck = true
  sending : ownerImage.sourceRowSide? loan = some .send
  imageAt : sample.image = ownerImage
  isDeparture : sample.event = departure
  origin : PreparedBase ownerImage choreo last sample.base
  checked : sample.check choreo session = true
  leased : ∀ entry ∈ pending, entry.sample.event = loan →
    ∃ phase ∈ slots, phase = .send ∨ phase = .branchSend
  prepared : payloadLeaseSlots slots = true
  atDeparture : FifoCut
  now : FifoCut
  later : List SourceAcceptance
  loanEffect : Nat
  returnEffect : Nat
  laterEntries : now.entries = atDeparture.entries ++ later
  absentAttempts : ∀ entry ∈ later, entry.event = loanEffect →
    Nonempty (AbsentCarrierAttempt entry choreo session receiver)
  loanProjection : sourceCount atDeparture.entries loanEffect = (acceptedRows entries).count loan
  returnProjection : sourceCount atDeparture.receipts returnEffect = (commitRows records).count returned
  incomingProjection : sourceCount now.receipts loanEffect = (commitRows actualRecords).count receivedG
  outgoingProjection : sourceCount now.entries returnEffect = (acceptedRows actualEntries).count returnedG

/-- A Dose-derived G value cannot become an outstanding restoration while R
is absent at its exact sending owner. All balances below are derived from the
actual source acceptance, current return, all-slot check and FIFO prefixes. -/
theorem a_Dose_interval_has_no_outstanding_G_restoration
    {choreo : Choreo} {session : Nat} {records : List ActorCommitRecord}
    {entries : List SourceAcceptance} (cut : DoseInterval choreo session records entries) :
    (commitRows records).count cut.receivedG ≤ (acceptedRows entries).count cut.returnedG := by
  have closed := an_actual_departure_has_received_all_preceding_Dose_acceptances
    cut.rows cut.covers cut.ordered cut.history cut.initial cut.identity cut.sending
    cut.imageAt cut.isDeparture cut.origin cut.checked cut.leased cut.prepared
  have noNew := a_R_absence_interval_adds_no_carried_Dose_acceptance cut.absentAttempts
  have received := actual_matching_FIFO_cuts_bound_every_source_receipt cut.now cut.loanEffect
  have returned := actual_matching_FIFO_cuts_bound_every_source_receipt cut.atDeparture cut.returnEffect
  have incoming := cut.incomingProjection
  have outgoing := cut.outgoingProjection
  have loanNow : sourceCount cut.now.entries cut.loanEffect = sourceCount cut.atDeparture.entries cut.loanEffect := by
    simp only [sourceCount, cut.laterEntries, List.map_append, List.count_append]
    change sourceCount cut.atDeparture.entries cut.loanEffect + sourceCount cut.later cut.loanEffect = _
    rw [noNew, Nat.add_zero]
    rfl
  have returnsGrow : sourceCount cut.atDeparture.entries cut.returnEffect ≤
      sourceCount cut.now.entries cut.returnEffect := by
    simp only [sourceCount, cut.laterEntries, List.map_append, List.count_append]
    omega
  rw [incoming, loanNow, cut.loanProjection] at received
  rw [cut.returnProjection] at returned
  rw [outgoing] at returnsGrow
  omega

structure NestedExcursion (image : RustDescriptorImage) (choreo : Choreo) where
  group : SourceOrderGroup image choreo
  receivedR : Nat
  receivedG : Nat
  returnedG : Nat
  returnedR : Nat
  rows : group.rows = [receivedR, receivedG, returnedG, returnedR]
  covers : retainedChoicesCovered group = true
  sendingG : image.sourceRowSide? returnedG = some .send
  sendingR : image.sourceRowSide? returnedR = some .send

def nestedBalances (groups : List (NestedExcursion image choreo))
    (records : List ActorCommitRecord) (entries : List SourceAcceptance) : List (Nat × Nat) :=
  groups.map fun group => ((commitRows records).count group.receivedR,
    (acceptedRows entries).count group.returnedR)

theorem an_outstanding_nested_G_group_has_real_R_custody_or_retirement
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {data : DecodedActorOrder} {actor : Nat} {key : EndpointKey}
    {groups : List (NestedExcursion image choreo)} {current : NestedExcursion image choreo}
    {atActor : View → Bool}
    {first last : ActorProgressObservation} {physicalFirst physicalLast : Observation View Frame}
    {records calls entries published pending retired}
    (partition : partitionCheck data actor key
      (groups.map (·.receivedR)) (groups.map (·.returnedR)) = true)
    (history : Coupled image choreo session atActor (groups.map (·.receivedR)) (groups.map (·.returnedR))
      first last physicalFirst physicalLast records calls entries published pending retired)
    (distinct : image.sourceRowIdentityCheck = true)
    (initial : ∀ group ∈ groups, ∀ event ∈ group.group.rows, first.doneState.done event = false)
    (member : current ∈ groups)
    (outstanding : (acceptedRows entries).count current.returnedG <
      (commitRows records).count current.receivedG) :
    0 < held atActor physicalLast ∨ 0 < retired := by
  have actualCalls := the_same_physical_chronology_erases_to_its_actual_source_calls history
  have unique := a_complete_partition_has_no_duplicate_boundary_rows partition
  have actual := actual_physical_counts_are_the_complete_catalogue_sum history unique.1 unique.2
  have measured : MeasuredExecution atActor physicalFirst physicalLast
      ((nestedBalances groups records entries).map Prod.fst).sum
      ((nestedBalances groups records entries).map Prod.snd).sum retired := by
    simpa only [nestedBalances, List.map_map, Function.comp_def] using actual
  have ordered : ∀ pair ∈ nestedBalances groups records entries, pair.2 ≤ pair.1 := by
    intro pair present
    obtain ⟨group, groupMember, rfl⟩ := List.mem_map.mp present
    exact an_actual_nested_four_row_excursion_has_nonnegative_R_balance group.covers actualCalls
      (initial group groupMember) distinct group.rows group.sendingR
  have strict := an_outstanding_actual_nested_G_receipt_has_an_outstanding_actual_R_receipt
    current.covers actualCalls (initial current member) distinct current.rows
    current.sendingG current.sendingR outstanding
  have present : ((commitRows records).count current.receivedR,
      (acceptedRows entries).count current.returnedR) ∈ nestedBalances groups records entries :=
    List.mem_map.mpr ⟨current, member, rfl⟩
  exact an_unreturned_real_receipt_has_local_custody_or_actual_retirement measured
    (a_complete_restoration_catalogue_combines_nonnegative_excursions ordered present strict)

private theorem pointwise_sum_bound (items : List α) (left right : α → Nat)
    (bound : ∀ item ∈ items, left item ≤ right item) :
    (items.map left).sum ≤ (items.map right).sum := by
  induction items with
  | nil => simp
  | cons head tail ih =>
      have first := bound head List.mem_cons_self
      have rest := ih (fun item member => bound item (List.mem_cons_of_mem head member))
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The whole all-raw catalogue, not a selected first restoration, supplies
the disjunction. Initial G custody at A is explicitly excluded; every physical
G receipt and acceptance is counted by the same actual local chronology.
Counterexamples with an omitted unrelated incoming G cannot satisfy partition.
-/
theorem every_live_catalogued_G_during_R_absence_has_R_custody_or_retirement
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {data : DecodedActorOrder} {actor : Nat} {resource carrier : EndpointKey}
    {first last : ActorProgressObservation} {records calls entries published pending}
    {groups : List (NestedExcursion image choreo)}
    (doses : List (DoseInterval choreo session records entries))
    {atG : ViewG → Bool} {atR : ViewR → Bool}
    {gFirst gLast : Observation ViewG FrameG} {rFirst rLast : Observation ViewR FrameR}
    {gRetired rRetired : Nat}
    (gPartition : partitionCheck data actor carrier
      (doses.map (·.receivedG) ++ groups.map (·.receivedG))
      (doses.map (·.returnedG) ++ groups.map (·.returnedG)) = true)
    (rPartition : partitionCheck data actor resource
      (groups.map (·.receivedR)) (groups.map (·.returnedR)) = true)
    (gHistory : Coupled image choreo session atG
      (doses.map (·.receivedG) ++ groups.map (·.receivedG))
      (doses.map (·.returnedG) ++ groups.map (·.returnedG))
      first last gFirst gLast records calls entries published pending gRetired)
    (rHistory : Coupled image choreo session atR
      (groups.map (·.receivedR)) (groups.map (·.returnedR))
      first last rFirst rLast records calls entries published pending rRetired)
    (distinct : image.sourceRowIdentityCheck = true)
    (initial : ∀ group ∈ groups, ∀ event ∈ group.group.rows, first.doneState.done event = false)
    (initialG : held atG gFirst = 0) (liveG : 0 < held atG gLast) :
    0 < held atR rLast ∨ 0 < rRetired := by
  have unique := a_complete_partition_has_no_duplicate_boundary_rows gPartition
  have gMeasured := actual_physical_counts_are_the_complete_catalogue_sum gHistory unique.1 unique.2
  have balance := an_arbitrary_transfer_history_preserves_local_custody_balance gMeasured
  simp only [initialG, Nat.zero_add, List.map_append, List.map_map, Function.comp_def, List.sum_append] at balance
  have doseBound := pointwise_sum_bound doses
    (fun dose => (commitRows records).count dose.receivedG)
    (fun dose => (acceptedRows entries).count dose.returnedG)
    (fun dose _ => a_Dose_interval_has_no_outstanding_G_restoration dose)
  classical
  by_cases found : ∃ group ∈ groups,
      (acceptedRows entries).count group.returnedG < (commitRows records).count group.receivedG
  · obtain ⟨group, member, outstanding⟩ := found
    exact an_outstanding_nested_G_group_has_real_R_custody_or_retirement
      rPartition rHistory distinct initial member outstanding
  · have allClosed : ∀ group ∈ groups,
        (commitRows records).count group.receivedG ≤ (acceptedRows entries).count group.returnedG := by
      intro group member
      have notPositive : ¬ (acceptedRows entries).count group.returnedG <
          (commitRows records).count group.receivedG := fun positive => found ⟨group, member, positive⟩
      omega
    have groupBound := pointwise_sum_bound groups
      (fun group => (commitRows records).count group.receivedG)
      (fun group => (acceptedRows entries).count group.returnedG) allClosed
    exact False.elim (by omega)

theorem an_outstanding_R_group_has_its_actual_pending_return
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    (group : NestedExcursion image choreo)
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.group.rows, first.doneState.done event = false)
    (identity : image.sourceRowIdentityCheck = true)
    (outstanding : (acceptedRows entries).count group.returnedR <
      (commitRows records).count group.receivedR) :
    group.group.Known last ∧ last.doneState.done group.returnedR = false := by
  obtain ⟨ordered, cycles, position, initialSegment, known, balance⟩ :=
    an_actual_nested_history_has_its_exact_source_word_and_prefix group.covers
      (the_call_chronology_has_its_actual_retained_source_history history) initial
  have exactCounts := ordered_source_phases_have_their_exact_prefix_difference
    group.group.distinct ordered (leftIndex := 0) (rightIndex := 3)
    (left := group.receivedR) (right := group.returnedR)
    (by simp [group.rows]) (by simp [group.rows]) (by decide)
    (groupWord group.group.rows records).length (Nat.le_refl _)
  have receivedCount := an_ordered_group_counts_all_its_own_real_commits records
    (by simp [group.rows] : group.receivedR ∈ group.group.rows)
  have returnedCount := an_ordered_group_counts_all_its_own_real_commits records
    (by simp [group.rows] : group.returnedR ∈ group.group.rows)
  simp only [List.take_length, receivedCount, returnedCount] at exactCounts
  have accepted := actual_acceptances_are_exactly_publications_and_pending_calls
    (event := group.returnedR) history identity
  have published := every_send_row_commit_is_a_matched_actual_publication history group.sendingR
  have returnBound : (commitRows records).count group.returnedR ≤
      (acceptedRows entries).count group.returnedR := by rw [accepted, ← published]; omega
  have lengthAt : group.group.rows.length = 4 := by simp [group.rows]
  have nonzero : (groupWord group.group.rows records).length % group.group.rows.length ≠ 0 := by
    intro zero
    simp only [zero, Nat.lt_irrefl, false_and, if_false, Nat.add_zero] at exactCounts
    omega
  have bounds := initialSegment.1
  have positive : 0 < position := by
    rw [lengthAt] at bounds balance nonzero
    omega
  have unfinished : position < group.group.rows.length := by
    rw [lengthAt] at bounds balance nonzero ⊢
    omega
  refine ⟨known positive unfinished, ?_⟩
  cases done : last.doneState.done group.returnedR with
  | false => rfl
  | true =>
      have atReturn : group.group.rows[3]? = some group.returnedR := by simp [group.rows]
      have impossible := (initialSegment.2 3 group.returnedR atReturn).1 done
      rw [lengthAt] at unfinished
      omega

/-- This finite condition names the real R payload return on every active
source path. The implementation derives it from the full raw EndpointKey,
the send side and the immutable source-message correspondence, not a label.
-/
def returnRequiresView (data : DecodedActorOrder) (returned role : Nat) : Bool :=
  data.normalized.paths.all fun path => (data.activeRows path).all fun row =>
    if row.eventId == returned then
      match path.bindings.find? (fun entry => entry.1 == row.actionId.event) with
      | none => false
      | some entry => sourceActionRequiresView role entry.2 row.actionId.side
    else true

private theorem a_source_complete_view_has_a_compatible_path
    {snapshot : ActorProgressObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {data : DecodedActorOrder} {role : Nat}
    (decoded : image.decodeActorOrder? choreo = some data)
    (complete : sourceViewComplete? snapshot image choreo role = some true) :
    ∃ path ∈ data.normalized.paths,
      observedChoicesAgree (canonicalProgramSource choreo) path snapshot = true := by
  simp only [sourceViewComplete?, decoded] at complete
  split at complete
  · cases selected : data.normalized.paths.filter (fun path =>
        observedChoicesAgree (canonicalProgramSource choreo) path snapshot) with
    | nil => simp [selected] at complete
    | cons head tail =>
        have member : head ∈ data.normalized.paths.filter (fun path =>
            observedChoicesAgree (canonicalProgramSource choreo) path snapshot) := by
          rw [selected]
          exact List.mem_cons_self
        have parts := List.mem_filter.mp member
        exact ⟨head, parts.1, parts.2⟩
  · contradiction

theorem a_known_unfinished_payload_return_prevents_R_source_completion
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {snapshot : ActorProgressObservation} {returned role : Nat}
    (member : returned ∈ group.rows) (known : group.Known snapshot)
    (pending : snapshot.doneState.done returned = false)
    (required : returnRequiresView group.data returned role = true) :
    sourceViewComplete? snapshot image choreo role ≠ some true := by
  intro complete
  obtain ⟨path, pathMember, agrees⟩ :=
    a_source_complete_view_has_a_compatible_path group.decoded complete
  have choices : group.choices.all (fun entry =>
      sourcePathArm? (canonicalProgramSource choreo).markers path entry.1 == some entry.2) = true := by
    apply List.all_eq_true.mpr
    intro entry inside
    exact List.all_eq_true.mp agrees (entry.1, some entry.2)
      (List.mem_of_find?_eq_some (known entry inside))
  obtain ⟨row, rowMember, same⟩ := List.any_eq_true.mp (group.active path pathMember choices returned member)
  have rowSame : row.eventId = returned := beq_iff_eq.mp same
  obtain ⟨data, decoded, checked⟩ := source_completed_view_has_no_pending_action complete
  have dataSame := Option.some.inj (decoded.symm.trans group.decoded)
  subst data
  obtain ⟨entry, step, entryAt, stepAt, done⟩ := checked path pathMember agrees row rowMember
  have requirement := List.all_eq_true.mp (List.all_eq_true.mp required path pathMember) row rowMember
  have needs : sourceActionRequiresView role entry.2 row.actionId.side = true := by
    simpa only [rowSame, beq_self_eq_true, if_true, entryAt] using requirement
  have stepDone := done needs
  have observedDone : snapshot.doneState.done row.eventId = true := by
    simp only [ActorProgressObservation.doneState, ActorProgressObservation.progress,
      List.getElem?_map, stepAt, Option.map_some, Option.getD_some, stepDone]
  rw [rowSame, pending] at observedDone
  cases observedDone

/-- At the first actual local R disposal the physical R count has no earlier
retirement. Its live local value therefore gives an outstanding catalogued
R group. That group's real payload return is pending, so ordinary checked
retirement poisons this actor's existing session before another old send.
-/
theorem the_first_checked_local_R_retirement_disables_publication
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {data : DecodedActorOrder} {actor role : Nat} {key : EndpointKey}
    {first last : ActorProgressObservation} {records calls entries published pending}
    {groups : List (NestedExcursion image choreo)}
    {atActor : View → Bool} {physicalFirst physicalLast : Observation View Frame}
    (partition : partitionCheck data actor key
      (groups.map (·.receivedR)) (groups.map (·.returnedR)) = true)
    (history : Coupled image choreo session atActor
      (groups.map (·.receivedR)) (groups.map (·.returnedR))
      first last physicalFirst physicalLast records calls entries published pending 0)
    (identity : image.sourceRowIdentityCheck = true)
    (initial : ∀ group ∈ groups, ∀ event ∈ group.group.rows, first.doneState.done event = false)
    (required : ∀ group ∈ groups, returnRequiresView group.group.data group.returnedR role = true)
    (initialR : held atActor physicalFirst = 0) (liveR : 0 < held atActor physicalLast)
    (sample : ViewRetirementObservation)
    (sameBefore : sample.before = last) (sameRole : sample.view = role)
    (checked : sample.check image choreo = true) :
    (observedGeneration sample.after.fault).publicationPermitted = false := by
  have unique := a_complete_partition_has_no_duplicate_boundary_rows partition
  have measured := actual_physical_counts_are_the_complete_catalogue_sum history unique.1 unique.2
  have balance := an_arbitrary_transfer_history_preserves_local_custody_balance measured
  simp only [initialR, Nat.zero_add, Nat.add_zero, List.map_map, Function.comp_def] at balance
  have actualCalls := the_same_physical_chronology_erases_to_its_actual_source_calls history
  classical
  have found : ∃ group ∈ groups,
      (acceptedRows entries).count group.returnedR < (commitRows records).count group.receivedR := by
    by_cases present : ∃ group ∈ groups,
        (acceptedRows entries).count group.returnedR < (commitRows records).count group.receivedR
    · exact present
    · have allClosed : ∀ group ∈ groups,
          (commitRows records).count group.receivedR ≤ (acceptedRows entries).count group.returnedR := by
        intro group member
        have notPositive : ¬ (acceptedRows entries).count group.returnedR <
            (commitRows records).count group.receivedR := fun positive => present ⟨group, member, positive⟩
        omega
      have bound := pointwise_sum_bound groups
        (fun group => (commitRows records).count group.receivedR)
        (fun group => (acceptedRows entries).count group.returnedR) allClosed
      exact False.elim (by omega)
  obtain ⟨group, member, outstanding⟩ := found
  have unfinished := an_outstanding_R_group_has_its_actual_pending_return
    group actualCalls (initial group member) identity outstanding
  have notComplete := a_known_unfinished_payload_return_prevents_R_source_completion
    (by simp [group.rows] : group.returnedR ∈ group.group.rows)
    unfinished.1 unfinished.2 (required group member)
  obtain ⟨complete, _, sourceAt, _⟩ := accepted_retirement_has_checked_source_and_headers checked
  have sourceSame : sourceViewComplete? last image choreo role = some complete := by
    simpa only [sameBefore, sameRole] using sourceAt
  cases complete with
  | true => exact False.elim (notComplete sourceSame)
  | false => exact retirement_with_pending_source_disables_publication checked sourceAt

end Hibana.RestorationTransportCuts


