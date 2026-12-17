import RetainedContinuationInputs

namespace RetainedContinuation
open Hibana Hibana.EndpointDelegation Hibana.RetainedCurrentPredecessor
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def inactiveRows : List Nat := [23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

theorem actual_unset_rows_after_the_real_resource_return :
    (List.range 45).filter (fun event => !currentReady.doneState.done event) = inactiveRows :=
  by decide +kernel

theorem actual_selected_source_excludes_every_remaining_unset_row :
    inactiveRows.all (fun event => !actualPrecedes currentReady event 45) = true :=
  by decide +kernel

theorem the_current_pending_scan_accepts_the_actual_completed_prefix :
    pendingSourceScan (List.range 45) (actualCut currentReady 45) currentReady.doneState = true := by
  unfold pendingSourceScan
  rw [actual_unset_rows_after_the_real_resource_return]
  apply List.all_eq_true.mpr
  intro event member
  have excluded := List.all_eq_true.mp actual_selected_source_excludes_every_remaining_unset_row
    event member
  have absent : event ∉ actualCut currentReady 45 := by
    intro included
    have precedes := (List.mem_filter.mp included).2
    simp only [precedes, Bool.not_true, Bool.false_eq_true] at excluded
  have notContained : (actualCut currentReady 45).contains event = false := by simpa using absent
  simp only [notContained, Bool.not_false]

#print axioms actual_unset_rows_after_the_real_resource_return
#print axioms actual_selected_source_excludes_every_remaining_unset_row
#print axioms the_current_pending_scan_accepts_the_actual_completed_prefix
end RetainedContinuation
