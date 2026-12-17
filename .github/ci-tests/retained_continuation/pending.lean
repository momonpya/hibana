import RetainedContinuationInputs

namespace RetainedContinuation
open Hibana Hibana.EndpointDelegation Hibana.RetainedCurrentPredecessor
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem actual_current_prerequisite_is_pending_after_the_new_receive :
    actualPrecedes after 11 45 = true ∧
    after.doneState.done 8 = true ∧ after.doneState.done 11 = false ∧
    measuredMGuard = (6, 39, 45) ∧
    ([7, 8, 39, 40, 41, 42, 43, 44] : List Nat).all after.doneState.done = true :=
  by decide +kernel

theorem the_current_pending_scan_rejects_the_actual_early_send :
    pendingSourceScan (List.range 45) (actualCut after 45) after.doneState = false := by
  obtain ⟨precedes, _, pending, _⟩ := actual_current_prerequisite_is_pending_after_the_new_receive
  apply a_missing_current_predecessor_blocks_the_scan
    (List.range 45) (actualCut after 45) after.doneState
    (fun event member => (List.mem_filter.mp member).1) 11
    (List.mem_filter.mpr ⟨by decide, precedes⟩) pending

#print axioms actual_current_prerequisite_is_pending_after_the_new_receive
#print axioms the_current_pending_scan_rejects_the_actual_early_send
end RetainedContinuation
