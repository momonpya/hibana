import RetainedHandoffCounts
import RawRestorationCatalogue
import TransferCustodyBalance

/-! One chronological source/physical observation relation. The physical
transitions below are the existing affine EndpointTransfer steps. A local
owned acceptance is measured when the carrier accepts it, not when the
original sender Future subsequently publishes. Source row classification is
supplied by the finite raw catalogue; this module proves the count equality
from individual boundaries rather than postulating a total count equality.

The relation is proof-only. In particular its lists and counters are erased
observations, not a new queue, epoch, owner map, or implementation restriction.
Actual full-key/source/wire correspondence is a separate finite check and
implementation mapping, not implied by constructing an arbitrary relation.
-/

namespace Hibana.CataloguedPhysicalCalls
open EndpointDelegation EndpointTransfer RestorationCustodyBalance
open RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open RetainedCallHistory RetainedHandoffCounts
open RawRestorationCatalogue

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

/-- This source call transfers another full key, or transfers the queried
binding from the observed actor. A private accepted witness is not custody. -/
inductive Acceptance (atActor : View → Bool) :
    Bool → Observation View Frame → Observation View Frame → Prop where
  | other (state) : Acceptance atActor false state state
  | owned (state : Observation View Frame) (left right : List View)
      (value : View) (frame : Frame) (atActorHere : atActor value = true) :
      Acceptance atActor true
        { state with preparing := left ++ value :: right }
        { state with
          preparing := left ++ right
          acceptedFutures := value :: state.acceptedFutures
          inFlight := state.inFlight ++ [frame] }

inductive Receipt (atActor : View → Bool) :
    Bool → Observation View Frame → Observation View Frame → Prop where
  | other (state) : Receipt atActor false state state
  | owned (state : Observation View Frame) (rest : List Frame)
      (frame : Frame) (fresh : View) (atActorHere : atActor fresh = true) :
      Receipt atActor true { state with inFlight := frame :: rest }
        { state with inFlight := rest, usable := fresh :: state.usable }

/-- Physical steps outside a local source receipt/acceptance. Actual disposal
is retained in its own retirement count; it is never treated as a return. -/
inductive Other (atActor : View → Bool) :
    Observation View Frame → Observation View Frame → Nat → Prop where
  | ordinary {action : EndpointTransfer.Action} {before after : Observation View Frame}
      (step : Step action before after) (notReceipt : action ≠ .receive)
      (notAcceptance : action ≠ .accept) :
      Other atActor before after (retirements atActor action before after)
  | remoteAcceptance (state : Observation View Frame) (left right : List View)
      (value : View) (frame : Frame) (remote : atActor value = false) :
      Other atActor { state with preparing := left ++ value :: right }
        { state with
          preparing := left ++ right
          acceptedFutures := value :: state.acceptedFutures
          inFlight := state.inFlight ++ [frame] } 0
  | remoteReceipt (state : Observation View Frame) (rest : List Frame)
      (frame : Frame) (fresh : View) (remote : atActor fresh = false) :
      Other atActor { state with inFlight := frame :: rest }
        { state with inFlight := rest, usable := fresh :: state.usable } 0

theorem a_source_acceptance_has_its_exact_physical_measurements
    {atActor : View → Bool} {selected : Bool} {before after : Observation View Frame}
    (boundary : Acceptance atActor selected before after) :
    ∃ action, Step action before after ∧
      receipts atActor action before after = 0 ∧
      departures atActor action before after = (if selected then 1 else 0) ∧
      retirements atActor action before after = 0 := by
  cases boundary with
  | other => exact ⟨.unchanged, .unchanged _, rfl, rfl, rfl⟩
  | owned state left right value frame atActorHere =>
      refine ⟨.accept, .accept state left right value frame, rfl, ?_, rfl⟩
      simp only [departures, held, List.countP_append, List.countP_cons, atActorHere, if_true]
      omega

theorem a_source_receipt_has_its_exact_physical_measurements
    {atActor : View → Bool} {selected : Bool} {before after : Observation View Frame}
    (boundary : Receipt atActor selected before after) :
    ∃ action, Step action before after ∧
      receipts atActor action before after = (if selected then 1 else 0) ∧
      departures atActor action before after = 0 ∧
      retirements atActor action before after = 0 := by
  cases boundary with
  | other => exact ⟨.unchanged, .unchanged _, rfl, rfl, rfl⟩
  | owned state rest frame fresh atActorHere =>
      refine ⟨.receive, .receive state rest frame fresh, ?_, rfl, rfl⟩
      simp only [receipts, held, List.countP_cons, atActorHere, if_true]
      omega

theorem unrelated_boundaries_count_no_local_handoff
    {atActor : View → Bool} {before after : Observation View Frame} {retired : Nat}
    (boundary : Other atActor before after retired) :
    ∃ action, Step action before after ∧
      receipts atActor action before after = 0 ∧
      departures atActor action before after = 0 ∧
      retirements atActor action before after = retired := by
  cases boundary with
  | @ordinary action before after step notReceipt notAcceptance =>
      refine ⟨action, step, ?_, ?_, rfl⟩
      · cases action <;> simp_all [receipts]
      · cases action <;> simp_all [departures]
  | remoteAcceptance state left right value frame remote =>
      refine ⟨.accept, .accept state left right value frame, rfl, ?_, rfl⟩
      simp only [departures, held, List.countP_append, List.countP_cons, remote, Bool.false_eq_true, if_false,
        Nat.add_zero, Nat.sub_self]
  | remoteReceipt state rest frame fresh remote =>
      refine ⟨.receive, .receive state rest frame fresh, ?_, rfl, rfl⟩
      simp only [receipts, held, List.countP_cons, remote, Bool.false_eq_true, if_false, Nat.add_zero, Nat.sub_self]

def receiptCount (incoming : List Nat) (records : List ActorCommitRecord) : Nat :=
  records.countP fun record => incoming.contains record.step.event

def acceptanceCount (outgoing : List Nat) (entries : List SourceAcceptance) : Nat :=
  entries.countP fun entry => outgoing.contains entry.sample.event

/-- A full local Calls chronology with actual affine transitions interleaved.
The publication's static notReceipt fact follows from the raw partition and
its immutable send side; it does not inspect future execution or a phase. -/
inductive Coupled (image : RustDescriptorImage) (choreo : Choreo) (session : Nat)
    (atActor : View → Bool) (incoming outgoing : List Nat) :
    ActorProgressObservation → ActorProgressObservation →
      Observation View Frame → Observation View Frame → List ActorCommitRecord →
      List SourceCallBoundary → List SourceAcceptance →
      List (SourceAcceptance × ActorCommitRecord) → List SourceAcceptance → Nat → Prop where
  | refl (state physical) :
      Coupled image choreo session atActor incoming outgoing state state physical physical [] [] [] [] [] 0
  | quiet {first middle last : ActorProgressObservation}
      {physicalFirst physicalMiddle physicalLast : Observation View Frame}
      {records calls entries published pending retired lost}
      (history : Coupled image choreo session atActor incoming outgoing
        first middle physicalFirst physicalMiddle records calls entries published pending retired)
      (progress : ∀ event, last.doneState.done event = middle.doneState.done event)
      (choices : last.choices = middle.choices)
      (boundary : Other atActor physicalMiddle physicalLast lost) :
      Coupled image choreo session atActor incoming outgoing
        first last physicalFirst physicalLast records calls entries published pending (retired + lost)
  | accept {first current : ActorProgressObservation}
      {physicalFirst physicalCurrent physicalAfter : Observation View Frame}
      {records calls entries published pending retired} {entry : SourceAcceptance}
      (history : Coupled image choreo session atActor incoming outgoing
        first current physicalFirst physicalCurrent records calls entries published pending retired)
      (imageAt : entry.sample.image = image)
      (checked : entry.sample.check choreo session = true)
      (origin : PreparedBase image choreo current entry.sample.base)
      (fresh : entries.all (fun old => old.callKey != entry.callKey) = true)
      (slotFree : pending.all (fun old => !(old.sample.image.role == entry.sample.image.role &&
        old.sample.event == entry.sample.event)) = true)
      (boundary : Acceptance atActor (outgoing.contains entry.sample.event) physicalCurrent physicalAfter) :
      Coupled image choreo session atActor incoming outgoing
        first current physicalFirst physicalAfter records (calls ++ [.accept entry])
        (entries ++ [entry]) published (pending ++ [entry]) retired
  | publish {first current after : ActorProgressObservation}
      {physicalFirst physicalCurrent physicalAfter : Observation View Frame}
      {records calls entries published left right retired lost}
      {entry : SourceAcceptance} {record : ActorCommitRecord}
      (history : Coupled image choreo session atActor incoming outgoing
        first current physicalFirst physicalCurrent records calls entries published (left ++ entry :: right) retired)
      (paired : retainedSendPublicationCheck entry record choreo session = true)
      (committed : CheckedCommit image choreo session current after record)
      (notReceipt : incoming.contains record.step.event = false)
      (boundary : Other atActor physicalCurrent physicalAfter lost) :
      Coupled image choreo session atActor incoming outgoing
        first after physicalFirst physicalAfter (records ++ [record])
        (calls ++ [.publish entry.callKey record]) entries (published ++ [(entry, record)])
        (left ++ right) (retired + lost)
  | nonsend {first current after : ActorProgressObservation}
      {physicalFirst physicalCurrent physicalAfter : Observation View Frame}
      {records calls entries published pending retired} {record : ActorCommitRecord} {side : Side}
      (history : Coupled image choreo session atActor incoming outgoing
        first current physicalFirst physicalCurrent records calls entries published pending retired)
      (committed : CheckedCommit image choreo session current after record)
      (sideAt : image.sourceRowSide? record.step.event = some side)
      (nonSend : side ≠ .send)
      (boundary : Receipt atActor (incoming.contains record.step.event) physicalCurrent physicalAfter) :
      Coupled image choreo session atActor incoming outgoing
        first after physicalFirst physicalAfter (records ++ [record]) calls entries published pending retired

theorem the_same_physical_chronology_erases_to_its_actual_source_calls
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {atActor : View → Bool} {incoming outgoing : List Nat}
    {first last : ActorProgressObservation} {physicalFirst physicalLast : Observation View Frame}
    {records calls entries published pending retired}
    (history : Coupled image choreo session atActor incoming outgoing
      first last physicalFirst physicalLast records calls entries published pending retired) :
    Calls image choreo session first last records calls entries published pending := by
  induction history with
  | refl => exact .refl _
  | quiet history progress choices boundary ih => exact .quiet ih progress choices
  | accept history imageAt checked origin fresh slotFree boundary ih =>
      exact .accept ih imageAt checked origin fresh slotFree
  | publish history paired committed notReceipt boundary ih => exact .publish ih paired committed
  | nonsend history committed sideAt nonSend boundary ih => exact .nonsend ih committed sideAt nonSend

theorem the_same_chronology_has_exact_physical_receipt_and_acceptance_counts
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {atActor : View → Bool} {incoming outgoing : List Nat}
    {first last : ActorProgressObservation} {physicalFirst physicalLast : Observation View Frame}
    {records calls entries published pending retired}
    (history : Coupled image choreo session atActor incoming outgoing
      first last physicalFirst physicalLast records calls entries published pending retired) :
    MeasuredExecution atActor physicalFirst physicalLast
      (receiptCount incoming records) (acceptanceCount outgoing entries) retired := by
  induction history with
  | refl => exact .refl _
  | quiet history progress choices boundary ih =>
      obtain ⟨action, step, received, accepted, lost⟩ := unrelated_boundaries_count_no_local_handoff boundary
      simpa only [received, accepted, lost, Nat.add_zero] using MeasuredExecution.tail ih step
  | accept history imageAt checked origin fresh slotFree boundary ih =>
      obtain ⟨action, step, received, accepted, lost⟩ :=
        a_source_acceptance_has_its_exact_physical_measurements boundary
      simpa only [acceptanceCount, List.countP_append, List.countP_cons, List.countP_nil,
        received, accepted, lost, Nat.add_zero, Nat.zero_add] using MeasuredExecution.tail ih step
  | publish history paired committed notReceipt boundary ih =>
      obtain ⟨action, step, received, accepted, lost⟩ := unrelated_boundaries_count_no_local_handoff boundary
      simpa only [receiptCount, List.countP_append, List.countP_cons, List.countP_nil,
        notReceipt, if_false, received, accepted, lost, Nat.add_zero] using MeasuredExecution.tail ih step
  | nonsend history committed sideAt nonSend boundary ih =>
      obtain ⟨action, step, received, accepted, lost⟩ :=
        a_source_receipt_has_its_exact_physical_measurements boundary
      simpa only [receiptCount, List.countP_append, List.countP_cons, List.countP_nil,
        received, accepted, lost, Nat.add_zero, Nat.zero_add] using MeasuredExecution.tail ih step

private theorem disjoint_head_count
    (head : Nat) (tail word : List Nat) (absent : head ∉ tail) :
    word.countP (fun event => (head :: tail).contains event) =
      word.count head + word.countP (fun event => tail.contains event) := by
  induction word with
  | nil => simp
  | cons event rest ih =>
      rw [List.countP_cons, List.count_cons, List.countP_cons, ih]
      by_cases same : event = head
      · subst event
        simp [absent] <;> omega
      · by_cases member : event ∈ tail
        · simp [same, member] <;> omega
        · simp [same, member]

theorem distinct_catalogue_rows_partition_every_actual_row_count
    (rows word : List Nat) (distinct : rows.Nodup) :
    word.countP (fun event => rows.contains event) = (rows.map fun event => word.count event).sum := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
      have unique := List.nodup_cons.mp distinct
      rw [disjoint_head_count head tail word unique.1, ih unique.2]
      simp only [List.map_cons, List.sum_cons]

theorem actual_physical_counts_are_the_complete_catalogue_sum
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {atActor : View → Bool} {incoming outgoing : List Nat}
    {first last : ActorProgressObservation} {physicalFirst physicalLast : Observation View Frame}
    {records calls entries published pending retired}
    (history : Coupled image choreo session atActor incoming outgoing
      first last physicalFirst physicalLast records calls entries published pending retired)
    (incomingUnique : incoming.Nodup) (outgoingUnique : outgoing.Nodup) :
    MeasuredExecution atActor physicalFirst physicalLast
      ((incoming.map fun event => (commitRows records).count event).sum)
      ((outgoing.map fun event => (acceptedRows entries).count event).sum) retired := by
  have actual := the_same_chronology_has_exact_physical_receipt_and_acceptance_counts history
  have received := distinct_catalogue_rows_partition_every_actual_row_count incoming (commitRows records) incomingUnique
  have accepted := distinct_catalogue_rows_partition_every_actual_row_count outgoing (acceptedRows entries) outgoingUnique
  simp only [commitRows, List.countP_map, Function.comp_def] at received
  simp only [acceptedRows, List.countP_map, Function.comp_def] at accepted
  simpa only [receiptCount, acceptanceCount, received, accepted] using actual

structure Excursion (image : RustDescriptorImage) (choreo : Choreo) where
  group : SourceOrderGroup image choreo
  receivedR : Nat
  receivedG : Nat
  returnedG : Nat
  returnedR : Nat
  rows : group.rows = [receivedR, receivedG, returnedG, returnedR]
  single : oneContainingScope group
  sendingG : image.sourceRowSide? returnedG = some .send
  sendingR : image.sourceRowSide? returnedR = some .send

def groupBalances (groups : List (Excursion image choreo))
    (records : List ActorCommitRecord) (entries : List SourceAcceptance) : List (Nat × Nat) :=
  groups.map fun group => ((commitRows records).count group.receivedR,
    (acceptedRows entries).count group.returnedR)

/-- This premise is an outstanding actual source receipt of a particular G
group, not a premise about R custody or an assumed safe origin. R custody is
derived from the same source/call chronology and its exact physical steps. -/
theorem an_outstanding_catalogued_G_group_has_real_R_custody_or_retirement
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {data : DecodedActorOrder} {actor : Nat} {key : EndpointKey}
    {groups : List (Excursion image choreo)} {current : Excursion image choreo}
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
      ((groupBalances groups records entries).map Prod.fst).sum
      ((groupBalances groups records entries).map Prod.snd).sum retired := by
    simpa only [groupBalances, List.map_map, Function.comp_def] using actual
  have ordered : ∀ pair ∈ groupBalances groups records entries, pair.2 ≤ pair.1 := by
    intro pair present
    obtain ⟨group, groupMember, rfl⟩ := List.mem_map.mp present
    exact an_actual_four_row_excursion_has_nonnegative_R_balance group.single actualCalls
      (initial group groupMember) distinct group.rows group.sendingR
  have strict := an_outstanding_actual_G_receipt_has_an_outstanding_actual_R_receipt
    current.single actualCalls (initial current member) distinct current.rows
    current.sendingG current.sendingR outstanding
  have present : ((commitRows records).count current.receivedR,
      (acceptedRows entries).count current.returnedR) ∈ groupBalances groups records entries :=
    List.mem_map.mpr ⟨current, member, rfl⟩
  exact an_unreturned_real_receipt_has_local_custody_or_actual_retirement measured
    (a_complete_restoration_catalogue_combines_nonnegative_excursions ordered present strict)

theorem an_unretired_catalogued_G_group_has_a_real_usable_or_preparing_R_view
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {data : DecodedActorOrder} {actor : Nat} {key : EndpointKey}
    {groups : List (Excursion image choreo)} {current : Excursion image choreo}
    {atActor : View → Bool}
    {first last : ActorProgressObservation} {physicalFirst physicalLast : Observation View Frame}
    {records calls entries published pending}
    (partition : partitionCheck data actor key
      (groups.map (·.receivedR)) (groups.map (·.returnedR)) = true)
    (history : Coupled image choreo session atActor (groups.map (·.receivedR)) (groups.map (·.returnedR))
      first last physicalFirst physicalLast records calls entries published pending 0)
    (distinct : image.sourceRowIdentityCheck = true)
    (initial : ∀ group ∈ groups, ∀ event ∈ group.group.rows, first.doneState.done event = false)
    (member : current ∈ groups)
    (outstanding : (acceptedRows entries).count current.returnedG <
      (commitRows records).count current.receivedG) :
    ∃ view, atActor view = true ∧ (view ∈ physicalLast.usable ∨ view ∈ physicalLast.preparing) := by
  have present : 0 < held atActor physicalLast :=
    (an_outstanding_catalogued_G_group_has_real_R_custody_or_retirement
      partition history distinct initial member outstanding).resolve_right (by omega)
  unfold held at present
  by_cases usable : 0 < physicalLast.usable.countP atActor
  · obtain ⟨view, member, selected⟩ := List.countP_pos_iff.mp usable
    exact ⟨view, selected, .inl member⟩
  · have preparing : 0 < physicalLast.preparing.countP atActor := by omega
    obtain ⟨view, member, selected⟩ := List.countP_pos_iff.mp preparing
    exact ⟨view, selected, .inr member⟩

end Hibana.CataloguedPhysicalCalls
