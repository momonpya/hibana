import Hibana.NullableZeroCut
import Hibana.NullablePredecessors

set_option autoImplicit false

namespace Hibana.NullableHardOrigins
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors

/- The original source order is not enough for an owner-origin path if an
   inner nullable prefix can disappear. This checker requires every parent
   edge to retain the same enclosing nullable source scopes. It is a sufficient
   restriction: a distinct nullable scope may not contain the parent while
   excluding its child. Actual enclosing visit identity is checked separately
   by the already checked selected-row/Binding adapter. -/

def sameNullableContext (source : Source) (nullable : Address → Bool)
    (before after : Nat) : Bool :=
  (sourceRolls source [] 0).all fun roll =>
    if nullable roll.site && contains roll before then contains roll after else true

theorem a_checked_parent_has_no_nullable_prefix_discharge
    {source : Source} {nullable : Address → Bool} {before after : Nat}
    (checked : sameNullableContext source nullable before after = true) :
    covering source nullable before after = [] := by
  cases filtered : covering source nullable before after with
  | nil => rfl
  | cons roll rest =>
      have member : roll ∈ covering source nullable before after := by
        rw [filtered]
        exact List.mem_cons_self
      obtain ⟨original, minimum, prior, _⟩ := each_discharge_names_an_actual_source_roll member
      have row := List.all_eq_true.mp checked roll original
      have target : contains roll after = true := by simpa [minimum, prior] using row
      exact False.elim (a_scope_never_discharges_its_own_internal_edge target member)

theorem source_before_with_checked_context_is_a_hard_edge
    {source : Source} {nullable : Address → Bool} {before after : Nat}
    (original : originalEdge source before after = true)
    (checked : sameNullableContext source nullable before after = true) :
    hardEdge source nullable before after = true := by
  simp [hardEdge, original, a_checked_parent_has_no_nullable_prefix_discharge checked]

def hardDepends (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (before after : Point) : Bool :=
  depends source bindings before after &&
    (decide (before.event = after.event) ||
      (hardEdge source nullable before.event after.event &&
        sameNullableContext source nullable before.event after.event))

def hardPath (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (target : Point) : Point → List Point → Bool
  | current, [] => body.contains bindings current && decide (current = target)
  | current, next :: rest => (body.contains bindings current &&
      hardDepends source nullable bindings current next) &&
        hardPath source nullable bindings body target next rest

def checkedWitness (witness : Witness) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (owner : Nat) (target : Point) : Bool :=
  (decide (witness.identity = body.identity) &&
    decide (actor? bindings witness.seed = some owner)) &&
    hardPath source nullable bindings body target witness.seed witness.rest

def closed (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (observed : Point → Bool) : Prop :=
  ∀ before after, body.contains bindings before = true →
    body.contains bindings after = true → hardDepends source nullable bindings before after = true →
    observed after = true → observed before = true

def ready (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (word : List Point) (next : Point) : Bool :=
  body.contains bindings next && (points body).all fun before =>
    if body.contains bindings before && hardDepends source nullable bindings before next
    then seen word before else true

inductive History (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) : List Point → Prop where
  | empty : History source nullable bindings body []
  | step {word : List Point} {next : Point} : History source nullable bindings body word →
      ready source nullable bindings body word next = true →
      History source nullable bindings body (next :: word)

theorem admitted_history_preserves_exact_required_body_edges
    {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {word : List Point}
    (history : History source nullable bindings body word) :
    closed source nullable bindings body (seen word) := by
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
        exact decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true oldSeen))
      · have oldSeen := ih before after beforeInside afterInside edge (decide_eq_true old)
        exact decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true oldSeen))

theorem hard_path_starts_inside_the_original_body
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {target current : Point} {rest : List Point}
    (checked : hardPath source nullable bindings body target current rest = true) :
    body.contains bindings current = true := by
  cases rest with
  | nil => exact (Bool.and_eq_true_iff.mp checked).1
  | cons next rest => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

theorem hard_path_preserves_actual_observation
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {target current : Point} {rest : List Point} {observed : Point → Bool}
    (closure : closed source nullable bindings body observed)
    (checked : hardPath source nullable bindings body target current rest = true)
    (present : observed target = true) : observed current = true := by
  induction rest generalizing current with
  | nil =>
      have equal : current = target := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
      simpa only [equal] using present
  | cons next rest ih =>
      have fields := Bool.and_eq_true_iff.mp checked
      have earlier := Bool.and_eq_true_iff.mp fields.1
      exact closure current next earlier.1 (hard_path_starts_inside_the_original_body fields.2)
        earlier.2 (ih fields.2)

def completeOriginCheck (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (resource : EndpointKey) (witnesses : List (Nat × Witness)) : Bool :=
  (incoming bindings (originalBodyDomain body) resource).all fun row =>
    match witnessFor witnesses row.1 with
    | none => false
    | some witness => checkedWitness witness source nullable bindings body owner (.accepted row.1)

theorem original_incoming_catalogue_rejects_a_hidden_accepted_send
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {resource : EndpointKey} {witnesses : List (Nat × Witness)}
    {word : List Point}
    (history : History source nullable bindings body word)
    (catalogue : completeOriginCheck source nullable bindings body owner resource witnesses = true)
    (quiet : quietCheck bindings body owner (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (addressed : row.2.message.receiver = resource) :
    seen word (.accepted row.1) = false := by
  have member := incoming_catalogue_is_complete.mpr ⟨present, inside, addressed⟩
  have test := List.all_eq_true.mp catalogue row member
  cases found : witnessFor witnesses row.1 with
  | none => simp [found] at test
  | some witness =>
      have acceptedPath : checkedWitness witness source nullable bindings body owner
          (.accepted row.1) = true := by simpa [found] using test
      have fields := Bool.and_eq_true_iff.mp acceptedPath
      have head := Bool.and_eq_true_iff.mp fields.1
      have ownerAt : actor? bindings witness.seed = some owner := of_decide_eq_true head.2
      have seedInside := hard_path_starts_inside_the_original_body fields.2
      cases accepted : seen word (.accepted row.1) with
      | false => rfl
      | true =>
          have seenSeed := hard_path_preserves_actual_observation
            (admitted_history_preserves_exact_required_body_edges history) fields.2 accepted
          have visibleSeed := replay_covers_every_actual_observation seenSeed
          have absent := finite_quiet_check_covers_every_owner_point quiet witness.seed seedInside ownerAt
          simp [visibleSeed] at absent

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .endpoint (key 10)⟩

def nestedSource : Source :=
  .seq (.send (loan 0 1 30))
    (.seq (.roll (.seq (.roll (.send (wire 1 2 40))) (.send (wire 2 10 41))))
      (.send (loan 1 0 30)))
def nestedNullable (site : Address) : Bool := site == [0, 1] || site == [0, 2, 0, 1]
def nestedBindings : Rows := [
  (0, ⟨loan 0 1 30, 0, 1⟩), (1, ⟨wire 1 2 40, 1, 2⟩),
  (2, ⟨wire 2 10 41, 2, 1⟩), (3, ⟨loan 1 0 30, 1, 0⟩)]
def nestedBody : Body := ⟨⟨[0, 1], []⟩, 1, 3⟩
def nestedWitness : Witness :=
  ⟨nestedBody.identity, .accepted 1, [.committed ⟨1, .receive⟩, .accepted 2]⟩

theorem an_inner_nullable_seed_cannot_authorize_its_outside_incoming :
    nestedWitness.check nestedSource nestedBindings nestedBody 1 (.accepted 2) = true ∧
    sameNullableContext nestedSource nestedNullable 1 2 = false ∧
    checkedWitness nestedWitness nestedSource nestedNullable nestedBindings nestedBody 1
      (.accepted 2) = false := by decide

theorem the_hidden_remote_acceptance_has_no_visible_owner_activity :
    ready nestedSource nestedNullable nestedBindings nestedBody [] (.accepted 2) = true ∧
    quietCheck nestedBindings nestedBody 1 (replay [.accepted 2]).observe = true := by decide

theorem an_empty_nested_annotation_keeps_the_original_hard_classification
    (source : Source) (before after : Nat) :
    hardEdge source (fun _ => false) before after = originalEdge source before after :=
  (no_nullable_scopes_keeps_positive_source_edges source before after).1

end Hibana.NullableHardOrigins
