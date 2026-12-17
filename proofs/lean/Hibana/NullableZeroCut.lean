import Hibana.NullableEntryCut
import Hibana.NullableTransferCut

set_option autoImplicit false

namespace Hibana.NullableZeroCut
open EndpointDelegation NullableEntryCut NullableTransferCut

/- A finite original-body catalogue. It is intentionally NOT the empty
selected word of a dormant EPF node: that would make the absence test vacuous.
The final constructor applies this check to every normalized original path.
Only actual body-internal source edges enter `ready`; no nullable body-to-
continuation edge is assumed to have completed. -/

def points (body : Body) : List Point :=
  (List.range body.stop).flatMap fun event =>
    [.accepted event, .committed ⟨event, .send⟩,
      .committed ⟨event, .receive⟩, .committed ⟨event, .local⟩]

theorem every_body_point_is_in_the_finite_catalogue
    {body : Body} {bindings : Rows} {point : Point}
    (inside : body.contains bindings point = true) : point ∈ points body := by
  have bounds : body.first ≤ point.event ∧ point.event < body.stop :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp inside).1
  apply List.mem_flatMap.mpr
  refine ⟨point.event, List.mem_range.mpr bounds.2, ?_⟩
  cases point with
  | accepted event => simp [Point.event]
  | committed action => cases action with
    | mk event side => cases side <;> simp [Point.event]

def seen (word : List Point) (point : Point) : Bool := decide (point ∈ word)

def ready (source : Source) (bindings : Rows) (body : Body)
    (word : List Point) (next : Point) : Bool :=
  body.contains bindings next && (points body).all fun before =>
    if body.contains bindings before && depends source bindings before next
    then seen word before else true

inductive History (source : Source) (bindings : Rows) (body : Body) : List Point → Prop where
  | empty : History source bindings body []
  | step {word : List Point} {next : Point} : History source bindings body word →
      ready source bindings body word next = true → History source bindings body (next :: word)

theorem checked_body_history_has_internal_source_closure
    {source : Source} {bindings : Rows} {body : Body} {word : List Point}
    (history : History source bindings body word) :
    BodyClosed source bindings body (seen word) := by
  induction history with
  | empty =>
      intro before after _ _ _ present
      simp [seen] at present
  | @step word next history checked ih =>
      intro before after beforeInside afterInside edge present
      have membership : after = next ∨ after ∈ word := by simpa [seen] using present
      rcases membership with rfl | old
      · have all := (Bool.and_eq_true_iff.mp checked).2
        have beforeReady := List.all_eq_true.mp all before
          (every_body_point_is_in_the_finite_catalogue beforeInside)
        have oldSeen : seen word before = true := by simpa [beforeInside, edge] using beforeReady
        have oldMember : before ∈ word := of_decide_eq_true oldSeen
        exact decide_eq_true (List.mem_cons_of_mem _ oldMember)
      · have oldSeen := ih before after beforeInside afterInside edge (decide_eq_true old)
        exact decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true oldSeen))

def quietCheck (bindings : Rows) (body : Body) (owner : Nat)
    (visible : Point → Bool) : Bool :=
  (points body).all fun point =>
    if body.contains bindings point && decide (actor? bindings point = some owner)
    then !visible point else true

theorem finite_quiet_check_covers_every_owner_point
    {bindings : Rows} {body : Body} {owner : Nat} {visible : Point → Bool}
    (checked : quietCheck bindings body owner visible = true) :
    LocallyQuiet body bindings owner visible := by
  intro point inside ownerAt
  have test := List.all_eq_true.mp checked point
    (every_body_point_is_in_the_finite_catalogue inside)
  simpa [inside, ownerAt] using test

def originalBodyDomain (body : Body) (event : Nat) : Bool :=
  decide (body.first ≤ event ∧ event < body.stop)

def witnessFor (witnesses : List (Nat × Witness)) (event : Nat) : Option Witness :=
  (witnesses.find? fun row => row.1 == event).map Prod.snd

def completeOriginCheck (source : Source) (bindings : Rows) (body : Body)
    (owner : Nat) (resource : EndpointKey) (witnesses : List (Nat × Witness)) : Bool :=
  (incoming bindings (originalBodyDomain body) resource).all fun row =>
    match witnessFor witnesses row.1 with
    | none => false
    | some witness => witness.check source bindings body owner (.accepted row.1)

theorem every_original_incoming_has_a_checked_owner_path
    {source : Source} {bindings : Rows} {body : Body} {owner : Nat}
    {resource : EndpointKey} {witnesses : List (Nat × Witness)}
    (checked : completeOriginCheck source bindings body owner resource witnesses = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (addressed : row.2.message.receiver = resource) :
    ∃ witness, witnessFor witnesses row.1 = some witness ∧
      witness.check source bindings body owner (.accepted row.1) = true := by
  have selected := incoming_catalogue_is_complete.mpr ⟨present, inside, addressed⟩
  have test := List.all_eq_true.mp checked row selected
  cases found : witnessFor witnesses row.1 with
  | none => simp [found] at test
  | some witness => exact ⟨witness, rfl, by simpa [found] using test⟩

/-- `covers` is ordinary observation correspondence, not an assumption of
safe zero. The following replay theorem constructs it from accepted and
published transitions and the actual pending-acceptance observation. -/
theorem a_checked_zero_cut_excludes_every_original_incoming_acceptance
    {source : Source} {bindings : Rows} {body : Body} {owner : Nat}
    {resource : EndpointKey} {witnesses : List (Nat × Witness)}
    {word : List Point} {visible : Point → Bool}
    (history : History source bindings body word)
    (checked : completeOriginCheck source bindings body owner resource witnesses = true)
    (quiet : quietCheck bindings body owner visible = true)
    (covers : ∀ point, body.contains bindings point = true →
      actor? bindings point = some owner → seen word point = true → visible point = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (addressed : row.2.message.receiver = resource) :
    seen word (.accepted row.1) = false := by
  obtain ⟨witness, _, path⟩ := every_original_incoming_has_a_checked_owner_path
    checked present inside addressed
  have localQuiet := finite_quiet_check_covers_every_owner_point quiet
  cases accepted : seen word (.accepted row.1) with
  | false => rfl
  | true =>
      obtain ⟨_, seedActor, seedInside, seedSeen⟩ :=
        a_checked_owner_path_exposes_actual_owner_activity path
          (checked_body_history_has_internal_source_closure history) accepted
      have visibleSeed := covers witness.seed seedInside seedActor seedSeen
      have absent := localQuiet witness.seed seedInside seedActor
      simp [visibleSeed] at absent

/- A proof-only replay of existing committed rows and pending accepted calls.
No new runtime progress flag is introduced. Acceptance adds a pending call;
publishing its send moves that evidence to the existing committed send bit.
The real kernel's PollingTransport/Accepted states conservatively cover the
pending list; a transport Pending result supplies no accepted frame. -/
structure Snapshot where
  committed : ActionId → Bool
  pending : Nat → Bool

def Snapshot.empty : Snapshot := ⟨fun _ => false, fun _ => false⟩

def Snapshot.observe (snapshot : Snapshot) : Point → Bool
  | .accepted event => snapshot.pending event || snapshot.committed ⟨event, .send⟩
  | .committed action => snapshot.committed action

def Snapshot.record (snapshot : Snapshot) : Point → Snapshot
  | .accepted event => ⟨snapshot.committed,
      fun candidate => decide (candidate = event) || snapshot.pending candidate⟩
  | .committed action =>
      ⟨fun candidate => decide (candidate = action) || snapshot.committed candidate,
        fun event => if action = ⟨event, .send⟩ then false else snapshot.pending event⟩

def replay : List Point → Snapshot
  | [] => .empty
  | next :: prior => (replay prior).record next

theorem a_recorded_acceptance_or_commit_is_visible (snapshot : Snapshot) (point : Point) :
    (snapshot.record point).observe point = true := by
  cases point with
  | accepted => simp [Snapshot.record, Snapshot.observe]
  | committed => simp [Snapshot.record, Snapshot.observe]

theorem publication_does_not_hide_a_previous_acceptance
    {snapshot : Snapshot} {next prior : Point}
    (visible : snapshot.observe prior = true) :
    (snapshot.record next).observe prior = true := by
  cases next with
  | accepted event =>
      cases prior with
      | accepted earlier =>
          simp only [Snapshot.record, Snapshot.observe] at *
          cases same : decide (earlier = event) <;> simp_all
      | committed action => exact visible
  | committed action =>
      cases prior with
      | accepted event =>
          by_cases publishes : action = ⟨event, .send⟩
          · simp [Snapshot.record, Snapshot.observe, publishes]
          · have different : (⟨event, .send⟩ : ActionId) ≠ action := Ne.symm publishes
            simpa [Snapshot.record, Snapshot.observe, publishes, different] using visible
      | committed earlier =>
          simp only [Snapshot.record, Snapshot.observe]
          have old : snapshot.committed earlier = true := visible
          simp [old]

theorem replay_covers_every_actual_observation {word : List Point} {point : Point}
    (present : seen word point = true) : (replay word).observe point = true := by
  induction word with
  | nil => simp [seen] at present
  | cons next prior ih =>
      have member : point = next ∨ point ∈ prior := by simpa [seen] using present
      rcases member with rfl | old
      · exact a_recorded_acceptance_or_commit_is_visible (replay prior) _
      · exact publication_does_not_hide_a_previous_acceptance (ih (decide_eq_true old))

theorem replay_committed_rows_are_exact (word : List Point) (action : ActionId) :
    (replay word).observe (.committed action) = seen word (.committed action) := by
  induction word with
  | nil => rfl
  | cons next prior ih =>
      cases next with
      | accepted event => simpa [replay, Snapshot.record, Snapshot.observe, seen] using ih
      | committed next =>
          simp only [replay, Snapshot.record, Snapshot.observe]
          change (decide (action = next) || (replay prior).observe (.committed action)) = _
          rw [ih]
          simp [seen]

theorem actual_committed_and_pending_state_closes_the_zero_cut
    {source : Source} {bindings : Rows} {body : Body} {owner : Nat}
    {resource : EndpointKey} {witnesses : List (Nat × Witness)} {word : List Point}
    (history : History source bindings body word)
    (checked : completeOriginCheck source bindings body owner resource witnesses = true)
    (quiet : quietCheck bindings body owner (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (addressed : row.2.message.receiver = resource) :
    seen word (.accepted row.1) = false :=
  a_checked_zero_cut_excludes_every_original_incoming_acceptance history checked quiet
    (fun _ _ _ observed => replay_covers_every_actual_observation observed)
    present inside addressed

theorem a_pending_acceptance_cannot_be_hidden_by_clear_committed_rows :
    let snapshot := replay [.accepted 2]
    snapshot.committed ⟨2, .send⟩ = false ∧ snapshot.observe (.accepted 2) = true := by
  decide

theorem publication_moves_acceptance_to_the_real_committed_row :
    let snapshot := replay [.committed ⟨2, .send⟩, .accepted 2]
    snapshot.pending 2 = false ∧ snapshot.committed ⟨2, .send⟩ = true ∧
      snapshot.observe (.accepted 2) = true := by
  decide

def zeroOrDrained (source : Source) (bindings : Rows) (body : Body)
    (owner : Nat) (resource : EndpointKey) (witnesses : List (Nat × Witness))
    (visible : Point → Bool) : Bool :=
  inputsReceived bindings (originalBodyDomain body) resource visible ||
    (completeOriginCheck source bindings body owner resource witnesses &&
      quietCheck bindings body owner visible)

/-- The runtime cut leaves no accepted selected body input stranded by an
actual resource departure. This includes acceptance before publication and
does not require an invented initial completion or prior body visit. -/
theorem an_accepted_input_at_the_checked_cut_has_its_actual_receipt
    {source : Source} {bindings : Rows} {body : Body} {owner : Nat}
    {resource : EndpointKey} {witnesses : List (Nat × Witness)} {word : List Point}
    (history : History source bindings body word)
    (checked : zeroOrDrained source bindings body owner resource witnesses
      (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (addressed : row.2.message.receiver = resource)
    (accepted : seen word (.accepted row.1) = true) :
    seen word (receivePoint row) = true := by
  rcases Bool.or_eq_true_iff.mp checked with drained | zero
  · have actual := every_selected_incoming_has_its_actual_receipt drained present inside addressed
    simpa only [receivePoint, replay_committed_rows_are_exact] using actual
  · have both := Bool.and_eq_true_iff.mp zero
    have absent := actual_committed_and_pending_state_closes_the_zero_cut
      history both.1 both.2 present inside addressed
    simp [accepted] at absent

theorem every_false_owner_origin_catalogue_is_rejected
    (witnesses : List (Nat × Witness)) :
    completeOriginCheck foreignSource foreignBindings foreignBody 2 ⟨0, 1⟩ witnesses = false := by
  cases checked : completeOriginCheck foreignSource foreignBindings foreignBody 2 ⟨0, 1⟩ witnesses with
  | false => rfl
  | true =>
      let first := foreignBindings[1]
      obtain ⟨witness, _, path⟩ := every_original_incoming_has_a_checked_owner_path
        checked (row := first) (by decide) (by decide) (by decide)
      have refused := the_distributed_hidden_first_send_has_no_owner2_certificate witness
      change witness.check foreignSource foreignBindings foreignBody 2 (.accepted 1) = true at path
      simp [path] at refused

theorem profile_zero_uses_the_actual_owner_path_without_a_visit :
    completeOriginCheck profileBootSource profileBootBindings profileBody 67 ⟨0, 45⟩
      [(2, profileOwnerWitness)] = true ∧
    quietCheck profileBootBindings profileBody 67 (replay []).observe = true ∧
    zeroOrDrained profileBootSource profileBootBindings profileBody 67 ⟨0, 45⟩
      [(2, profileOwnerWitness)] (replay []).observe = true := by
  decide

end Hibana.NullableZeroCut
