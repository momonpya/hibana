import Std

/-!
Construction-only pruning of an unseeded reentry dependency event.

An actor reference is a finite choice expression. `mayUse` follows choices
already known in a partial path and takes the union of both unknown arms.
The Rust implementation represents the demand by four `u64` words and these
expressions by an acyclic indexed `ActorChoice` graph; neither representation
is additional protocol state. This model proves the semantic pruning rule,
not a general Rust/Lean compiler refinement.
-/

namespace Hibana.ReentryDemandPruning

inductive ActorExpr where
  | actor (value : Nat)
  | choice (scope : Nat) (left right : ActorExpr)
  deriving Repr

abbrev PartialPath := Nat → Option Bool
abbrev CompletePath := Nat → Bool
abbrev Demand := Nat → Bool

def Refines (knownPath : PartialPath) (complete : CompletePath) : Prop :=
  ∀ scope arm, knownPath scope = some arm → complete scope = arm

def evaluate : ActorExpr → CompletePath → Nat
  | .actor value, _ => value
  | .choice scope left right, path =>
      if path scope then evaluate right path else evaluate left path

def mayUse : ActorExpr → PartialPath → Demand → Bool
  | .actor value, _, incoming => incoming value
  | .choice scope left right, path, incoming =>
      match path scope with
      | some false => mayUse left path incoming
      | some true => mayUse right path incoming
      | none => mayUse left path incoming || mayUse right path incoming

/-- The partial-path membership test covers every compatible completion,
including nested choices and repeated uses of a choice variable. -/
theorem possible_use_covers_every_completion (expression : ActorExpr)
    (knownPath : PartialPath) (complete : CompletePath) (incoming : Demand)
    (refines : Refines knownPath complete)
    (used : incoming (evaluate expression complete) = true) :
    mayUse expression knownPath incoming = true := by
  induction expression with
  | actor value => exact used
  | choice scope left right leftIH rightIH =>
      cases known : knownPath scope with
      | none =>
          cases chosen : complete scope with
          | false =>
              have usedLeft : incoming (evaluate left complete) = true := by
                simpa [evaluate, chosen] using used
              simp [mayUse, known, leftIH usedLeft]
          | true =>
              have usedRight : incoming (evaluate right complete) = true := by
                simpa [evaluate, chosen] using used
              simp [mayUse, known, rightIH usedRight]
      | some arm =>
          have chosen := refines scope arm known
          cases arm with
          | false =>
              have usedLeft : incoming (evaluate left complete) = true := by
                simpa [evaluate, chosen] using used
              simpa [mayUse, known] using leftIH usedLeft
          | true =>
              have usedRight : incoming (evaluate right complete) = true := by
                simpa [evaluate, chosen] using used
              simpa [mayUse, known] using rightIH usedRight

theorem impossible_use_stays_absent_under_refinement (expression : ActorExpr)
    (knownPath : PartialPath) (complete : CompletePath) (incoming : Demand)
    (refines : Refines knownPath complete)
    (absent : mayUse expression knownPath incoming = false) :
    incoming (evaluate expression complete) = false := by
  cases used : incoming (evaluate expression complete) with
  | false => rfl
  | true =>
      have possible := possible_use_covers_every_completion
        expression knownPath complete incoming refines used
      simp [absent] at possible

structure State where
  sendNeeded : Bool
  receiveNeeded : Bool
  incoming : Demand

/-- The dependency-event transfer: a required receive requires its send;
both actor-local predecessor demands are then propagated backwards. -/
def step (sender receiver : Nat) (state : State) : State :=
  let receive := state.receiveNeeded || state.incoming receiver
  let send := state.sendNeeded || state.incoming sender || receive
  { sendNeeded := send
    receiveNeeded := receive
    incoming := fun actor => state.incoming actor ||
      (receive && decide (actor = receiver)) || (send && decide (actor = sender)) }

theorem unseeded_event_without_endpoint_demand_is_identity
    (sender receiver : Nat) (state : State)
    (noSend : state.sendNeeded = false) (noReceive : state.receiveNeeded = false)
    (senderAbsent : state.incoming sender = false)
    (receiverAbsent : state.incoming receiver = false) :
    step sender receiver state = state := by
  cases state
  simp_all [step]

/-- The guard uses only negative knowledge: no seed and no possible demanded
endpoint. Every selected-path result is unchanged when this event is skipped. -/
theorem irrelevant_event_is_identity_for_every_refinement
    (sender receiver : ActorExpr) (knownPath : PartialPath) (complete : CompletePath)
    (state : State) (refines : Refines knownPath complete)
    (noSend : state.sendNeeded = false) (noReceive : state.receiveNeeded = false)
    (senderAbsent : mayUse sender knownPath state.incoming = false)
    (receiverAbsent : mayUse receiver knownPath state.incoming = false) :
    step (evaluate sender complete) (evaluate receiver complete) state = state := by
  apply unseeded_event_without_endpoint_demand_is_identity _ _ state noSend noReceive
  · exact impossible_use_stays_absent_under_refinement
      sender knownPath complete state.incoming refines senderAbsent
  · exact impossible_use_stays_absent_under_refinement
      receiver knownPath complete state.incoming refines receiverAbsent

def prunedStep (sender receiver : ActorExpr) (knownPath : PartialPath)
    (complete : CompletePath) (state : State) : State :=
  if state.sendNeeded = false ∧ state.receiveNeeded = false ∧
      mayUse sender knownPath state.incoming = false ∧
      mayUse receiver knownPath state.incoming = false then state
  else step (evaluate sender complete) (evaluate receiver complete) state

theorem pruning_preserves_every_completed_dependency_event
    (sender receiver : ActorExpr) (knownPath : PartialPath) (complete : CompletePath)
    (state : State) (refines : Refines knownPath complete) :
    prunedStep sender receiver knownPath complete state =
      step (evaluate sender complete) (evaluate receiver complete) state := by
  unfold prunedStep
  split
  · rename_i guard
    exact (irrelevant_event_is_identity_for_every_refinement
      sender receiver knownPath complete state refines
      guard.1 guard.2.1 guard.2.2.1 guard.2.2.2).symm
  · rfl

/-- Replacing one event by an extensionally equal transfer preserves the
whole backward fold, including all following permission-check inputs. -/
theorem equal_event_transfers_preserve_the_backward_fold
    (events : List (ActorExpr × ActorExpr)) (knownPath : PartialPath)
    (complete : CompletePath) (initial : State) (refines : Refines knownPath complete) :
    events.foldl (fun state pair => prunedStep pair.1 pair.2 knownPath complete state) initial =
      events.foldl (fun state pair => step
        (evaluate pair.1 complete) (evaluate pair.2 complete) state) initial := by
  induction events generalizing initial with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.foldl_cons,
        pruning_preserves_every_completed_dependency_event pair.1 pair.2
          knownPath complete initial refines]
      exact ih _

#print axioms possible_use_covers_every_completion
#print axioms impossible_use_stays_absent_under_refinement
#print axioms unseeded_event_without_endpoint_demand_is_identity
#print axioms irrelevant_event_is_identity_for_every_refinement
#print axioms pruning_preserves_every_completed_dependency_event
#print axioms equal_event_transfers_preserve_the_backward_fold

end Hibana.ReentryDemandPruning
