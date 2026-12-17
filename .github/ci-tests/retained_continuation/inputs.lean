/- This module is appended to actual Endpoint source/image/snapshot exports.
   Its proofs validate the immutable identities used by both live cuts. -/
namespace RetainedContinuation
open Hibana Hibana.EndpointDelegation Hibana.RetainedCurrentPredecessor
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def source : Source := protocol.ownershipSource?.get (by decide +kernel)
def columns : DecodedProgramColumns := image.decodeProgramColumns?.get (by decide +kernel)

def actualActor? (observed : ActorProgressObservation)
    (step : ActorStepObservation) : Option Nat := do
  let (sender, receiver) ← columns.actorBindings[step.effIndex]?
  columns.selectedActor? observed.doneState.selected
    (if step.side == .receive then receiver else sender)

def actualPrecedes (observed : ActorProgressObservation) (prior target : Nat) : Bool := Id.run do
  let some beforeRow := observed.steps[prior]? | return false
  let some afterRow := observed.steps[target]? | return false
  let some beforePath := image.eventRoutePath? prior | return false
  let some afterPath := image.eventRoutePath? target | return false
  if image.eventEffIndex? prior != some beforeRow.effIndex ||
      image.eventEffIndex? target != some afterRow.effIndex then return false
  if !routePathAllows beforePath observed.doneState.selected (fun _ => none) ||
      !routePathAllows afterPath observed.doneState.selected (fun _ => none) then return false
  if actualActor? observed beforeRow != some observed.actor ||
      actualActor? observed afterRow != some observed.actor then return false
  return if beforeRow.effIndex == afterRow.effIndex then
    beforeRow.side == .send && afterRow.side == .receive
  else source.before beforeRow.effIndex afterRow.effIndex

def actualCut (observed : ActorProgressObservation) (target : Nat) : List Nat :=
  (List.range target).filter fun prior => actualPrecedes observed prior target

theorem actual_source_and_rows_identify_the_current_prerequisite :
    source.before 9 23 = true ∧ source.before 23 26 = true ∧
    source.before 9 26 = true ∧
    image.eventEffIndex? 11 = some 9 ∧ image.eventView? 11 = some 3 ∧
    image.eventFlags? 11 = some 2 ∧
    image.eventEffIndex? 45 = some 26 ∧ image.eventView? 45 = some 4 ∧
    image.eventFlags? 45 = some 2 := by decide +kernel

theorem actual_source_actors_and_route_choices_allow_the_prerequisite :
    columns.actorBindings[9]? = some (1, 1) ∧
    columns.actorBindings[26]? = some (1, 1) ∧
    image.eventRoutePath? 11 = some [(1, 0)] ∧
    image.eventRoutePath? 45 = some [(6, 0)] ∧
    after.doneState.selected 1 = some .left ∧
    after.doneState.selected 6 = some .left ∧ after.actor = 1 := by decide +kernel

#print axioms actual_source_and_rows_identify_the_current_prerequisite
#print axioms actual_source_actors_and_route_choices_allow_the_prerequisite
end RetainedContinuation
