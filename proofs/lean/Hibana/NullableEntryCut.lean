import Hibana.SourceResourceOrder

/-!
An isolated, constructive prerequisite for nullable first-entry/retirement.
This is NOT a nullable runtime implementation or a complete overlap theorem.

The checker reads the existing Source/Binding/action?/precedes definitions.
It checks a path of accepted/committed source dependencies within a body.
Only internal body closure is assumed: no B-before-C sequence edge is assumed
for a nullable continuation. Local bitmap emptiness alone is deliberately not
a certificate: an accepted send may not be published yet.

Instance tags reject unequal supplied contexts, but this module does not yet
bind a tag to a checked expanded invocation. The expansion-to-body adapter is
an explicit remaining premise before any compiler/runtime correspondence.
-/
namespace Hibana.NullableEntryCut
open EndpointDelegation

structure Instance where
  site : List Nat
  enclosing : List (List Nat × Nat)
  deriving Repr, DecidableEq

/-- These two points match ActorSourceProgress's transport/publication split. -/
inductive Point where
  | accepted (event : Nat)
  | committed (action : ActionId)
  deriving Repr, DecidableEq

def Point.event : Point → Nat
  | .accepted event => event
  | .committed action => action.event

def actor? (bindings : List (Nat × Binding)) : Point → Option Nat
  | .accepted event => (action? bindings ⟨event, .send⟩).map (·.actor)
  | .committed action => (action? bindings action).map (·.actor)

/-- The source supplies every edge; a witness cannot invent a message edge. -/
def depends (source : Source) (bindings : List (Nat × Binding)) : Point → Point → Bool
  | .accepted event, .committed target =>
      decide (event = target.event ∧ (target.side = .send ∨ target.side = .receive))
  | .committed before, .accepted event => precedes source bindings before ⟨event, .send⟩
  | .committed before, .committed target =>
      decide (target.side ≠ .send) && precedes source bindings before target
  | .accepted _, .accepted _ => false

structure Body where
  identity : Instance
  first : Nat
  stop : Nat
  deriving Repr, DecidableEq

def Body.contains (body : Body) (bindings : List (Nat × Binding)) (point : Point) : Bool :=
  decide (body.first ≤ point.event ∧ point.event < body.stop) && (actor? bindings point).isSome

def pathCheck (source : Source) (bindings : List (Nat × Binding)) (body : Body)
    (target : Point) : Point → List Point → Bool
  | current, [] => body.contains bindings current && decide (current = target)
  | current, next :: rest => (body.contains bindings current &&
      depends source bindings current next) && pathCheck source bindings body target next rest

structure Witness where
  identity : Instance
  seed : Point
  rest : List Point
  deriving Repr, DecidableEq

def Witness.check (witness : Witness) (source : Source) (bindings : List (Nat × Binding))
    (body : Body) (owner : Nat) (target : Point) : Bool :=
  (decide (witness.identity = body.identity) &&
    decide (actor? bindings witness.seed = some owner)) &&
    pathCheck source bindings body target witness.seed witness.rest

/-- Only body-internal edges must be closed. In particular this does not
assume a mandatory body-to-continuation prefix which nullability removes. -/
def BodyClosed (source : Source) (bindings : List (Nat × Binding))
    (body : Body) (observed : Point → Bool) : Prop :=
  ∀ before after, body.contains bindings before = true →
    body.contains bindings after = true → depends source bindings before after = true →
    observed after = true → observed before = true

theorem checked_path_starts_inside_body
    {source : Source} {bindings : List (Nat × Binding)} {body : Body}
    {target current : Point} {rest : List Point}
    (checked : pathCheck source bindings body target current rest = true) :
    body.contains bindings current = true := by
  cases rest with
  | nil => exact (Bool.and_eq_true_iff.mp checked).1
  | cons next rest => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

theorem checked_path_preserves_observation
    {source : Source} {bindings : List (Nat × Binding)} {body : Body}
    {target current : Point} {rest : List Point} {observed : Point → Bool}
    (closed : BodyClosed source bindings body observed)
    (checked : pathCheck source bindings body target current rest = true)
    (present : observed target = true) : observed current = true := by
  induction rest generalizing current with
  | nil =>
      have equal : current = target := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
      simpa only [equal] using present
  | cons next rest ih =>
      have fields := Bool.and_eq_true_iff.mp checked
      have earlier := Bool.and_eq_true_iff.mp fields.1
      exact closed current next earlier.1 (checked_path_starts_inside_body fields.2)
        earlier.2 (ih fields.2)

theorem a_checked_owner_path_exposes_actual_owner_activity
    {source : Source} {bindings : List (Nat × Binding)} {body : Body}
    {owner : Nat} {target : Point} {witness : Witness} {observed : Point → Bool}
    (checked : witness.check source bindings body owner target = true)
    (closed : BodyClosed source bindings body observed) (present : observed target = true) :
    witness.identity = body.identity ∧
    actor? bindings witness.seed = some owner ∧
    body.contains bindings witness.seed = true ∧ observed witness.seed = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have head := Bool.and_eq_true_iff.mp fields.1
  exact ⟨of_decide_eq_true head.1, of_decide_eq_true head.2,
    checked_path_starts_inside_body fields.2,
    checked_path_preserves_observation closed fields.2 present⟩

/-- This includes pending acceptances, not only committed bitmap rows. -/
def LocallyQuiet (body : Body) (bindings : List (Nat × Binding))
    (owner : Nat) (observed : Point → Bool) : Prop :=
  ∀ point, body.contains bindings point = true → actor? bindings point = some owner →
    observed point = false

theorem checked_local_quiet_excludes_the_certified_acceptance
    {source : Source} {bindings : List (Nat × Binding)} {body : Body}
    {owner event : Nat} {witness : Witness} {observed : Point → Bool}
    (checked : witness.check source bindings body owner (.accepted event) = true)
    (closed : BodyClosed source bindings body observed)
    (quiet : LocallyQuiet body bindings owner observed) : observed (.accepted event) = false := by
  cases found : observed (.accepted event) with
  | false => rfl
  | true =>
      obtain ⟨_, actorAt, inside, seen⟩ :=
        a_checked_owner_path_exposes_actual_owner_activity checked closed found
      have absent := quiet witness.seed inside actorAt
      simp [seen] at absent

theorem unequal_supplied_invocation_tags_are_rejected
    {source : Source} {bindings : List (Nat × Binding)} {body : Body}
    {owner : Nat} {target : Point} {witness : Witness}
    (different : witness.identity ≠ body.identity) :
    witness.check source bindings body owner target = false := by
  simp [Witness.check, different]

theorem checked_path_to_a_point_with_no_incoming_edge_is_reflexive
    {source : Source} {bindings : List (Nat × Binding)} {body : Body}
    {target current : Point} {rest : List Point}
    (noIncoming : ∀ point, body.contains bindings point = true →
      depends source bindings point target = false)
    (checked : pathCheck source bindings body target current rest = true) : current = target := by
  induction rest generalizing current with
  | nil => exact of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  | cons next rest ih =>
      have fields := Bool.and_eq_true_iff.mp checked
      have earlier := Bool.and_eq_true_iff.mp fields.1
      have same := ih fields.2
      have impossible := noIncoming current earlier.1
      rw [same] at earlier
      simp [earlier.2] at impossible

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .endpoint (key 1)⟩

/-- Actual shape: bootstrap Loan1 to actor2, work/reply, then Loan1 to actor3. -/
def foreignSource : Source :=
  .seq (.send (loan 0 2 10))
    (.seq (.roll (.seq (.send (wire 0 1 11)) (.send (wire 1 0 12))))
      (.send (loan 2 3 13)))

def foreignBindings : List (Nat × Binding) := [
  (0, ⟨loan 0 2 10, 0, 2⟩),
  (1, ⟨wire 0 1 11, 0, 2⟩),
  (2, ⟨wire 1 0 12, 2, 0⟩),
  (3, ⟨loan 2 3 13, 2, 3⟩)]

def foreignBody : Body := ⟨⟨[1, 0], []⟩, 1, 3⟩

theorem foreign_bindings_come_from_the_original_issuance :
    normalize foreignSource = some {
      issuance := [⟨key 1, 0⟩],
      paths := [⟨[], foreignBindings⟩]
    } := by decide

private theorem foreign_first_acceptance_has_no_incoming_body_edge
    (point : Point) (inside : foreignBody.contains foreignBindings point = true) :
    depends foreignSource foreignBindings point (.accepted 1) = false := by
  have bounds : 1 ≤ point.event ∧ point.event < 3 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp inside).1
  cases point with
  | accepted event => rfl
  | committed action =>
      obtain ⟨event, side⟩ := action
      simp only [Point.event] at bounds
      have casesAt : event = 1 ∨ event = 2 := by omega
      rcases casesAt with rfl | rfl <;> cases side <;> decide

theorem the_distributed_hidden_first_send_has_no_owner2_certificate (witness : Witness) :
    witness.check foreignSource foreignBindings foreignBody 2 (.accepted 1) = false := by
  cases checked : witness.check foreignSource foreignBindings foreignBody 2 (.accepted 1) with
  | false => rfl
  | true =>
      have fields := Bool.and_eq_true_iff.mp checked
      have head := Bool.and_eq_true_iff.mp fields.1
      have same := checked_path_to_a_point_with_no_incoming_edge_is_reflexive
        foreign_first_acceptance_has_no_incoming_body_edge fields.2
      have actorAt : actor? foreignBindings witness.seed = some 2 := of_decide_eq_true head.2
      rw [same] at actorAt
      change some 0 = some 2 at actorAt
      contradiction

def acceptedButUnpublished : Point → Bool
  | .accepted 1 => true
  | _ => false

theorem clear_committed_bits_do_not_exclude_an_accepted_first_send :
    (∀ action, acceptedButUnpublished (.committed action) = false) ∧
      acceptedButUnpublished (.accepted 1) = true := by
  exact ⟨fun _ => rfl, rfl⟩

theorem source_owner0_has_a_real_acceptance_seed :
    (⟨foreignBody.identity, .accepted 1, []⟩ : Witness).check
      foreignSource foreignBindings foreignBody 0 (.accepted 1) = true := by decide

end Hibana.NullableEntryCut
