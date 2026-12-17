import Hibana.CompleteGuardReceiptPartition
import Hibana.LocalGuardChoiceReset
import Hibana.ImageGuardReset

namespace Hibana.PositiveEntryChoice
open EndpointDelegation PositiveEntrySelector

/-- Erased knowledge of every exact permanent-conflict witness. This is
derived from the guard's actual commit and preserved by each actual update;
it is neither an assumed no-acquisition suffix nor a runtime state table. -/
def KnownGuardConflicts (image : RustDescriptorImage) (choreo : Choreo)
    (guardEff : Nat) (snapshot : ActorProgressObservation) : Prop :=
  ∀ receipt (conflict : PermanentReceiptConflict image choreo guardEff receipt),
    snapshot.choices.find? (fun row => row.1 == conflict.scope) =
      some (conflict.scope, some conflict.guardArm)

def PartitionBarrier (image : RustDescriptorImage) (choreo : Choreo)
    (guardEff role : Nat) (live : List Nat) (snapshot : ActorProgressObservation) : Prop :=
  observedResourceTag? snapshot role = none ∧
    (∀ receipt ∈ live, snapshot.doneState.done receipt = true) ∧
    KnownGuardConflicts image choreo guardEff snapshot

theorem an_actual_guard_establishes_all_its_exact_conflict_choices
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {guard : ActorCommitObservation} {wire : OwnedWireObservation} {facts : OwnedCommitFacts}
    (checked : guard.ownedCheck image choreo wire session = true)
    (decoded : guard.ownedFacts? image choreo = some facts) :
    KnownGuardConflicts image choreo facts.effIndex guard.after := by
  intro receipt conflict
  exact an_owned_guard_commits_its_real_declared_choice checked decoded
    conflict.guardPathAt conflict.guardMember conflict.bounded conflict.scopeAt

theorem an_actual_source_commit_preserves_all_exact_conflict_choices
    {image : RustDescriptorImage} {choreo : Choreo} {guardEff : Nat}
    {sample : ActorCommitObservation}
    (checked : sample.check image choreo = true)
    (known : KnownGuardConflicts image choreo guardEff sample.before) :
    KnownGuardConflicts image choreo guardEff sample.after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, publication⟩ :=
    accepted_actor_commit_matches_source_progress checked
  obtain ⟨eff, _, published⟩ := Option.bind_eq_some_iff.mp publication
  intro receipt conflict
  exact a_source_publication_preserves_existing_choice published (known receipt conflict)

theorem an_actual_known_conflict_rejects_its_same_raw_owned_row
    {image : RustDescriptorImage} {choreo : Choreo} {guardEff session : Nat}
    {sample : ActorCommitObservation} {wire : OwnedWireObservation} {facts : OwnedCommitFacts}
    (known : KnownGuardConflicts image choreo guardEff sample.before)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (conflict : PermanentReceiptConflict image choreo guardEff sample.event) :
    sample.ownedCheck image choreo wire session = false := by
  have wireAt := decoded_owned_source_facts_bind_wire_columns
    (decoded_owned_commit_retains_its_source_facts decoded)
  have same : facts.effIndex = conflict.receiptEff :=
    Option.some.inj (wireAt.1.symm.trans conflict.receiptAt)
  have pathAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      facts.effIndex = some conflict.receiptPath := by
    simpa only [same] using conflict.receiptPathAt
  cases checked : sample.ownedCheck image choreo wire session with
  | false => rfl
  | true =>
    have publication := a_checked_owned_commit_publishes_its_exact_source_occurrence checked decoded
    have old := a_source_publication_preserves_existing_choice publication (known _ conflict)
    have new := an_actual_owned_guard_teaches_its_existing_local_choice
      checked decoded pathAt conflict.receiptMember (known _ conflict)
    have samePair := Option.some.inj (old.symm.trans new)
    exact False.elim (conflict.opposite (Option.some.inj (congrArg Prod.snd samePair)))

theorem an_actual_owned_commit_preserves_the_partition_barrier
    {image : RustDescriptorImage} {choreo : Choreo} {session guardEff role : Nat}
    {raw live : List Nat} {sample : ActorCommitObservation}
    {wire : OwnedWireObservation} {facts : OwnedCommitFacts}
    (complete : ∀ event ∈ allGuardReceiveRows image choreo role, event ∈ raw)
    (partition : ∀ receipt ∈ raw, receipt ∈ live ∨
      Nonempty (PermanentReceiptConflict image choreo guardEff receipt))
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (barrier : PartitionBarrier image choreo guardEff role live sample.before) :
    PartitionBarrier image choreo guardEff role live sample.after := by
  refine ⟨?_, ?_, an_actual_source_commit_preserves_all_exact_conflict_choices
    (Bool.and_eq_true_iff.mp checked).1 barrier.2.2⟩
  · by_cases same : role = facts.resource.role
    · cases sideAt : facts.side with
      | send =>
        obtain ⟨_, _, _, absent⟩ := checked_owned_send_retires_its_exact_observed_tag checked decoded sideAt
        simpa only [same] using absent
      | receive =>
        have member := complete sample.event
          (every_decoded_guard_receive_is_in_the_complete_row_population decoded same.symm sideAt)
        rcases partition sample.event member with liveMember | packed
        · have unfinished := checked_physical_transition_requires_an_unfinished_row
            (a_checked_source_commit_has_its_physical_transition (Bool.and_eq_true_iff.mp checked).1)
          have impossible : true = false := (barrier.2.1 _ liveMember).symm.trans unfinished
          cases impossible
        · obtain ⟨conflict⟩ := packed
          have rejected := an_actual_known_conflict_rejects_its_same_raw_owned_row
            barrier.2.2 decoded conflict (wire := wire) (session := session)
          have impossible : true = false := checked.symm.trans rejected
          cases impossible
      | «local» =>
        have changed := (checked_owned_commit_has_its_exact_resource_header_change checked decoded).2.2
        cases found : observedActorView? sample.before facts.resource.role <;>
          simp [observedViewCommitMatches, found, sideAt] at changed
    · exact (checked_owned_commit_preserves_other_resource_tags checked decoded same).trans barrier.1
  · intro receipt member
    exact checked_physical_transition_preserves_completed_receipts
      (a_checked_source_commit_has_its_physical_transition (Bool.and_eq_true_iff.mp checked).1)
      (barrier.2.1 receipt member)

end Hibana.PositiveEntryChoice
