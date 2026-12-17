import RetainedContinuationPending
import RetainedContinuationReady

namespace RetainedContinuation
open Hibana Hibana.EndpointDelegation Hibana.RetainedCurrentPredecessor
set_option maxRecDepth 100000

theorem actual_repaired_cursor_matches_the_current_scan_at_both_cuts :
    actualBeforeCursor[45]? = some false ∧ actualAfterCursor[45]? = some false ∧
    actualReadyCursor[45]? = some true ∧
    pendingSourceScan (List.range 45) (actualCut after 45) after.doneState = false ∧
    pendingSourceScan (List.range 45) (actualCut currentReady 45) currentReady.doneState = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    the_current_pending_scan_rejects_the_actual_early_send,
    the_current_pending_scan_accepts_the_actual_completed_prefix⟩

#print axioms actual_repaired_cursor_matches_the_current_scan_at_both_cuts
end RetainedContinuation
