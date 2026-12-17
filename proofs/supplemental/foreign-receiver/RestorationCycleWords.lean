import Hibana.SourceHandoffWord

/-! Use the existing source-word theorem for the actual four-operation
receiver fragment: receive R, receive G, return G, return R. Its letters count
outbound handoffs at physical acceptance, including an unpublished sender.
The group premises are finite immutable source/image conditions, not a common
visit number or an assumed absence of other returns. A complete all-raw-row
catalogue is still required before adding the balances of different groups.
-/

namespace Hibana.RestorationCycleWords
open EndpointDelegation

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

def callWord (rows : List Nat) (actor : Nat)
    (word : List DistributedCallBoundary) : List Nat :=
  word.filterMap fun boundary =>
    (boundary.sourceLetter? actor).bind fun event =>
      if event ∈ rows then some event else none

private theorem a_source_word_retains_its_actual_initial_segment
    {rows word suffix : List Nat} (ordered : sourceFrameWord rows (word ++ suffix)) :
    sourceFrameWord rows word := by
  intro index event atIndex
  have bound := (List.getElem?_eq_some_iff.mp atIndex).1
  exact ordered index event (by simpa only [List.getElem?_append, bound, if_true] using atIndex)

theorem every_complete_four_row_group_has_nonnegative_R_balance
    {receivedR receivedG returnedG returnedR : Nat} {word : List Nat}
    (distinct : [receivedR, receivedG, returnedG, returnedR].Nodup)
    (ordered : sourceFrameWord [receivedR, receivedG, returnedG, returnedR] word) :
    word.count returnedR ≤ word.count receivedR ∧
      word.count receivedR ≤ word.count returnedR + 1 :=
  ordered_source_word_phase_counts_differ_by_at_most_one distinct ordered
    (leftIndex := 0) (rightIndex := 3) rfl rfl (by decide)

theorem an_actual_new_G_receipt_has_one_unreturned_R_receipt
    {receivedR receivedG returnedG returnedR : Nat} {earlier : List Nat}
    (distinct : [receivedR, receivedG, returnedG, returnedR].Nodup)
    (ordered : sourceFrameWord [receivedR, receivedG, returnedG, returnedR]
      (earlier ++ [receivedG])) :
    (earlier ++ [receivedG]).count receivedR =
      (earlier ++ [receivedG]).count returnedR + 1 := by
  have prior := a_source_word_retains_its_actual_initial_segment ordered
  have receiveOrder := (ordered_source_word_phase_counts_differ_by_at_most_one distinct ordered
    (leftIndex := 0) (rightIndex := 1) rfl rfl (by decide)).1
  have oldReturnOrder := (ordered_source_word_phase_counts_differ_by_at_most_one distinct prior
    (leftIndex := 1) (rightIndex := 3) rfl rfl (by decide)).1
  have cycle := (every_complete_four_row_group_has_nonnegative_R_balance distinct ordered).2
  have differentIn : receivedG ≠ receivedR := by
    intro same
    subst receivedG
    simp at distinct
  have differentOut : receivedG ≠ returnedR := by
    intro same
    subst receivedG
    simp at distinct
  have receiveBound : earlier.count receivedG + 1 ≤ earlier.count receivedR := by
    simpa [differentIn] using receiveOrder
  have cycleBound : earlier.count receivedR ≤ earlier.count returnedR + 1 := by
    simpa [differentIn, differentOut] using cycle
  have exactBalance : earlier.count receivedR = earlier.count returnedR + 1 := by omega
  simpa [differentIn, differentOut] using exactBalance

theorem an_actual_R_return_acceptance_closes_its_group_excursion
    {receivedR receivedG returnedG returnedR : Nat} {earlier : List Nat}
    (distinct : [receivedR, receivedG, returnedG, returnedR].Nodup)
    (ordered : sourceFrameWord [receivedR, receivedG, returnedG, returnedR]
      (earlier ++ [returnedR])) :
    (earlier ++ [returnedR]).count receivedR =
      (earlier ++ [returnedR]).count returnedR := by
  have prior := a_source_word_retains_its_actual_initial_segment ordered
  have oldBalance := (every_complete_four_row_group_has_nonnegative_R_balance distinct prior).2
  have newBalance := (every_complete_four_row_group_has_nonnegative_R_balance distinct ordered).1
  have different : returnedR ≠ receivedR := by
    intro same
    subst returnedR
    simp at distinct
  have newBound : earlier.count returnedR + 1 ≤ earlier.count receivedR := by
    simpa [different] using newBalance
  have exactBalance : earlier.count receivedR = earlier.count returnedR + 1 := by omega
  simpa [different] using exactBalance

theorem every_R_return_is_after_its_actual_G_receipt
    {receivedR receivedG returnedG returnedR : Nat} {word : List Nat}
    (distinct : [receivedR, receivedG, returnedG, returnedR].Nodup)
    (ordered : sourceFrameWord [receivedR, receivedG, returnedG, returnedR] word) :
    word.count returnedR ≤ word.count receivedG :=
  (ordered_source_word_phase_counts_differ_by_at_most_one distinct ordered
    (leftIndex := 1) (rightIndex := 3) rfl rfl (by decide)).1

theorem the_real_acceptance_inclusive_group_has_its_R_balance
    {images : Nat → RustDescriptorImage} {choreo : Choreo} {session actor : Nat}
    {group : SourceOrderGroup (images actor) choreo}
    {first last : DistributedSourceCut} {word : List DistributedCallBoundary}
    {entries pending : List SourceAcceptance} {published : List (SourceAcceptance × ActorCommitRecord)}
    {receivedR receivedG returnedG returnedR : Nat}
    (execution : DistributedCallExecution images choreo session first last word entries published pending)
    (initial : ∀ event ∈ group.rows, (first.actors actor).1.doneState.done event = false)
    (identity : (images actor).sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR]) :
    (callWord group.rows actor word).count returnedR ≤
      (callWord group.rows actor word).count receivedR := by
  have ordered := a_distributed_call_execution_has_its_acceptance_inclusive_source_group_word
    execution initial identity
  change sourceFrameWord group.rows (callWord group.rows actor word) at ordered
  have distinct := group.distinct
  rw [rows] at ordered distinct
  simpa only [rows] using
    (every_complete_four_row_group_has_nonnegative_R_balance distinct ordered).1

theorem the_new_G_receipt_counts_real_R_receipts_and_return_acceptances
    {images : Nat → RustDescriptorImage} {choreo : Choreo} {session actor : Nat}
    {group : SourceOrderGroup (images actor) choreo}
    {first last : DistributedSourceCut} {word : List DistributedCallBoundary}
    {entries pending : List SourceAcceptance} {published : List (SourceAcceptance × ActorCommitRecord)}
    {receivedR receivedG returnedG returnedR : Nat} {earlier : List Nat}
    (execution : DistributedCallExecution images choreo session first last word entries published pending)
    (initial : ∀ event ∈ group.rows, (first.actors actor).1.doneState.done event = false)
    (identity : (images actor).sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (receiving : (images actor).sourceRowSide? receivedR = some .receive)
    (sending : (images actor).sourceRowSide? returnedR = some .send)
    (current : callWord group.rows actor word = earlier ++ [receivedG]) :
    (committedFrameClassWord group.rows actor
      (word.filterMap DistributedCallBoundary.record?)).count receivedR =
      ((actorAcceptedSends entries actor).map fun entry => entry.sample.event).count returnedR + 1 := by
  have ordered := a_distributed_call_execution_has_its_acceptance_inclusive_source_group_word
    execution initial identity
  change sourceFrameWord group.rows (callWord group.rows actor word) at ordered
  have distinct := group.distinct
  rw [current, rows] at ordered
  rw [rows] at distinct
  have balance := an_actual_new_G_receipt_has_one_unreturned_R_receipt distinct ordered
  have counted := a_distributed_call_source_group_counts_its_actual_sends_and_receives
    (actor := actor) (group := group) execution
  change (∀ event ∈ group.rows, (images actor).sourceRowSide? event = some .send →
      (callWord group.rows actor word).count event =
        ((actorAcceptedSends entries actor).map fun entry => entry.sample.event).count event) ∧
    (∀ event ∈ group.rows, (images actor).sourceRowSide? event = some .receive →
      (callWord group.rows actor word).count event =
        (committedFrameClassWord group.rows actor
          (word.filterMap DistributedCallBoundary.record?)).count event) at counted
  have receiveCount := counted.2 receivedR (by simp [rows]) receiving
  have sendCount := counted.1 returnedR (by simp [rows]) sending
  rw [current] at receiveCount sendCount
  rw [← receiveCount, ← sendCount]
  exact balance

end Hibana.RestorationCycleWords
