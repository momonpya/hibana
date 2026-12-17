import Hibana.SymbolicResourceFlow

set_option autoImplicit false

namespace Hibana.NullableActorRepresentation
open EndpointDelegation

/-!
The immutable ordinary image deliberately omits ownership columns. This is
separate from an owned image whose selected route is not yet known. The source
producer omits the columns exactly when its transfer summary is empty, and the
compact-image constructor rejects every Endpoint payload in that representation.

The semantic theorem below uses the existing ownership elaborator and original
message occurrences. It derives the implicit actors; it does not postulate that
the desired fallback is an exact binding. The query model retains the bounds
check, explicit-column lookup, and sender-before-receiver resolution. Decision
evaluation is an arbitrary stateful function, so preserving it also preserves
its observable callback state and unresolved result. Byte decoding and the
checked backward decision DAG remain the existing sealed-image boundary.
-/

def hasDelegation : Source → Bool
  | .send message => match message.payload with
      | .wire _ => false
      | .endpoint _ => true
  | .seq left right | .par left right | .route _ left right =>
      hasDelegation left || hasDelegation right
  | .roll body => hasDelegation body

private theorem no_delegation_has_no_resources {source : Source}
    (ordinary : hasDelegation source = false) : source.resources = [] := by
  induction source with
  | send message =>
      cases payload : message.payload <;>
        simp [hasDelegation, Source.resources, payload] at ordinary ⊢
  | seq left right leftIH rightIH =>
      have parts : hasDelegation left = false ∧ hasDelegation right = false := by
        simpa [hasDelegation] using ordinary
      simp [Source.resources, leftIH parts.1, rightIH parts.2]
  | par left right leftIH rightIH =>
      have parts : hasDelegation left = false ∧ hasDelegation right = false := by
        simpa [hasDelegation] using ordinary
      simp [Source.resources, leftIH parts.1, rightIH parts.2]
  | route resolver left right leftIH rightIH =>
      have parts : hasDelegation left = false ∧ hasDelegation right = false := by
        simpa [hasDelegation] using ordinary
      simp [Source.resources, leftIH parts.1, rightIH parts.2]
  | roll body ih => exact ih ordinary

private def SymbolicIdentity (binding : SymbolicBinding) : Prop :=
  binding.sender = .actor binding.message.sender.role ∧
    binding.receiver = .actor binding.message.receiver.role

private theorem ordinary_elaboration_bindings
    {source : Source} {resources : List EndpointKey} {owners : OwnerMap}
    {path : List Selection} {start : Nat} {run : Elaboration}
    (ordinary : hasDelegation source = false)
    (initial : ∀ key, owners key = .actor key.role)
    (accepted : elaborate resources owners path source start = some run) :
    ∀ entry ∈ run.bindings, SymbolicIdentity entry.2 := by
  induction source generalizing owners start run with
  | send message =>
      cases payload : message.payload with
      | endpoint key => simp [hasDelegation, payload] at ordinary
      | wire schema =>
          simp only [elaborate] at accepted
          split at accepted
          next invalid => simp at accepted
          next valid =>
            simp only [payload] at accepted
            have same := Option.some.inj accepted
            subst run
            intro entry present
            have sameEntry := List.mem_singleton.mp present
            subst entry
            exact ⟨initial message.sender, initial message.receiver⟩
  | seq left right leftIH rightIH =>
      have parts : hasDelegation left = false ∧ hasDelegation right = false := by
        simpa [hasDelegation] using ordinary
      change (elaborate resources owners path left start).bind _ = some run at accepted
      obtain ⟨first, firstAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨second, secondAt, result⟩ := Option.bind_eq_some_iff.mp tail
      have firstIdentity := leftIH parts.1 initial firstAt
      have continued : ∀ key, first.owners key = .actor key.role := by
        intro key
        have absent : key ∉ left.resources := by
          simp [no_delegation_has_no_resources parts.1]
        exact (elaboration_cannot_change_an_untouched_owner firstAt absent).trans (initial key)
      have secondIdentity := rightIH parts.2 continued secondAt
      have same := Option.some.inj result
      subst run
      intro entry present
      rcases List.mem_append.mp present with firstMember | secondMember
      · exact firstIdentity entry firstMember
      · exact secondIdentity entry secondMember
  | par left right leftIH rightIH =>
      have parts : hasDelegation left = false ∧ hasDelegation right = false := by
        simpa [hasDelegation] using ordinary
      obtain ⟨first, second, firstAt, secondAt, _, rfl⟩ :=
        accepted_parallel_elaboration_has_separated_children accepted
      intro entry present
      rcases List.mem_append.mp present with firstMember | secondMember
      · exact leftIH parts.1 initial firstAt entry firstMember
      · exact rightIH parts.2 initial secondAt entry secondMember
  | route resolver left right leftIH rightIH =>
      have parts : hasDelegation left = false ∧ hasDelegation right = false := by
        simpa [hasDelegation] using ordinary
      simp only [elaborate] at accepted
      split at accepted
      next invalid => simp at accepted
      next valid =>
        obtain ⟨arm, _, selected⟩ := Option.bind_eq_some_iff.mp accepted
        cases arm with
        | left => exact leftIH parts.1 initial selected
        | right => exact rightIH parts.2 initial selected
  | roll body ih =>
      change (elaborate resources owners path body start).bind _ = some run at accepted
      obtain ⟨inner, innerAt, result⟩ := Option.bind_eq_some_iff.mp accepted
      have same := Option.some.inj result
      subst run
      change ∀ entry ∈ inner.bindings, SymbolicIdentity entry.2
      exact ih ordinary initial innerAt

/-- Every actually normalized binding of a source whose ownership producer is
omitted keeps the genuine original occurrence and both logical actor roles.
This uses the existing elaborator, including all source constructors and any
accepted route selection; no actor-identity equality is a premise. -/
theorem no_delegation_normalization_keeps_original_occurrences_and_identity_actors
    {source : Source} {path : List Selection} {start event : Nat}
    {run : Elaboration} {symbolic : SymbolicBinding} {binding : Binding}
    (ordinary : hasDelegation source = false)
    (accepted : elaborate source.resources (initialOwners source.resources)
      path source start = some run)
    (present : (event, symbolic) ∈ run.bindings)
    (issuance : List Issuance)
    (instantiated : instantiateBinding issuance symbolic = some binding) :
    (event, binding.message) ∈ source.messageEntries start ∧
      binding.senderActor = binding.message.sender.role ∧
      binding.receiverActor = binding.message.receiver.role := by
  have empty := no_delegation_has_no_resources ordinary
  have initial : ∀ key, initialOwners source.resources key = .actor key.role := by
    intro key
    simp [initialOwners, empty]
  have identity := ordinary_elaboration_bindings ordinary initial accepted
    (event, symbolic) present
  change symbolic.sender = .actor symbolic.message.sender.role ∧
    symbolic.receiver = .actor symbolic.message.receiver.role at identity
  have original : (event, symbolic.message) ∈ source.messageEntries start := by
    apply (elaboration_retains_exact_source_message_occurrences accepted).subset
    exact List.mem_map.mpr ⟨(event, symbolic), present, rfl⟩
  have same : Binding.mk symbolic.message symbolic.message.sender.role
      symbolic.message.receiver.role = binding := by
    simpa [instantiateBinding, instantiate, identity.1, identity.2] using instantiated
  subst binding
  exact ⟨original, rfl, rfl⟩

abbrev References := Nat × Nat
abbrev Actors := Nat × Nat

structure Image where
  atoms : List Message
  ownership : Option (List References)

private def validRoles (message : Message) : Bool :=
  decide (message.sender.role < 256 ∧ message.receiver.role < 256)

private def noEndpoint (message : Message) : Bool :=
  match message.payload with
  | .wire _ => true
  | .endpoint _ => false

/-- Exactly the relevant clauses of validate_atom_rows/validate_actor_rows,
not a replacement for the complete sealed constructor or its reference checks.
The owned branch remains arbitrary here because its query is unchanged. -/
def ownershipEnvelopeCheck (image : Image) : Bool :=
  image.atoms.all validRoles &&
    match image.ownership with
    | none => image.atoms.all noEndpoint
    | some references => decide (references.length = image.atoms.length)

theorem the_ordinary_constructor_clause_excludes_every_endpoint_payload
    {image : Image} (checked : ownershipEnvelopeCheck image = true)
    (absent : image.ownership = none) {message : Message}
    (present : message ∈ image.atoms) :
    ∃ schema, message.payload = .wire schema := by
  have allRows : image.atoms.all noEndpoint = true := by
    simpa [ownershipEnvelopeCheck, absent] using (Bool.and_eq_true_iff.mp checked).2
  have row := List.all_eq_true.mp allRows message present
  cases payload : message.payload with
  | wire schema => exact ⟨schema, rfl⟩
  | endpoint key => simp [noEndpoint, payload] at row

/-- Bounds precede the representation branch. An explicit but missing row
never acquires an implicit logical mapping. -/
def actorReferences (image : Image) (event : Nat) : Option References :=
  match image.atoms[event]? with
  | none => none
  | some message =>
      match image.ownership with
      | none => some (message.sender.role, message.receiver.role)
      | some references => references[event]?

def originalReferences (image : Image) (event : Nat) : Option References :=
  match image.atoms[event]? with
  | none => none
  | some _ => image.ownership.bind fun references => references[event]?

/-- selected_actor handles each direct u8 reference without a callback.
All checked decision traversal is left as the exact original stateful query. -/
def selectActor {State : Type} (decision : Nat → State → State × Option Nat)
    (reference : Nat) (state : State) : State × Option Nat :=
  if reference < 256 then (state, some reference) else decision reference state

def resolvePair {State : Type} (decision : Nat → State → State × Option Nat)
    (references : References) (state : State) : State × Option Actors :=
  let sender := selectActor decision references.1 state
  match sender.2 with
  | none => (sender.1, none)
  | some senderActor =>
      let receiver := selectActor decision references.2 sender.1
      (receiver.1, receiver.2.map fun receiverActor => (senderActor, receiverActor))

def resolveReferences {State : Type} (decision : Nat → State → State × Option Nat)
    (references : Option References) (state : State) : State × Option Actors :=
  match references with
  | none => (state, none)
  | some pair => resolvePair decision pair state

def query {State : Type} (image : Image) (event : Nat)
    (decision : Nat → State → State × Option Nat) (state : State) : State × Option Actors :=
  resolveReferences decision (actorReferences image event) state

def originalQuery {State : Type} (image : Image) (event : Nat)
    (decision : Nat → State → State × Option Nat) (state : State) : State × Option Actors :=
  resolveReferences decision (originalReferences image event) state

theorem checked_ordinary_queries_return_exact_roles_without_decision_callbacks
    {State : Type} {image : Image} {event : Nat} {message : Message}
    (checked : ownershipEnvelopeCheck image = true)
    (absent : image.ownership = none) (atEvent : image.atoms[event]? = some message)
    (decision : Nat → State → State × Option Nat) (state : State) :
    query image event decision state =
      (state, some (message.sender.role, message.receiver.role)) := by
  have allRoles := (Bool.and_eq_true_iff.mp checked).1
  have roles := of_decide_eq_true
    (List.all_eq_true.mp allRoles message (List.mem_of_getElem? atEvent))
  simp [query, actorReferences, atEvent, absent, resolveReferences, resolvePair,
    selectActor, roles.1, roles.2]

/-- The emitted immutable row names the same actual source occurrence as the
existing normalized binding. Its implicit query therefore returns those real
normalized actors; the desired actor identity is derived, not supplied. -/
theorem an_ordinary_query_returns_the_actual_normalized_binding_without_callbacks
    {State : Type} {source : Source} {path : List Selection} {start event : Nat}
    {run : Elaboration} {symbolic : SymbolicBinding} {binding : Binding} {image : Image}
    (ordinary : hasDelegation source = false)
    (accepted : elaborate source.resources (initialOwners source.resources)
      path source start = some run)
    (present : (event, symbolic) ∈ run.bindings) (issuance : List Issuance)
    (instantiated : instantiateBinding issuance symbolic = some binding)
    (checked : ownershipEnvelopeCheck image = true) (absent : image.ownership = none)
    (sameSourceRow : image.atoms[event]? = some binding.message)
    (decision : Nat → State → State × Option Nat) (state : State) :
    query image event decision state = (state, some (binding.senderActor, binding.receiverActor)) := by
  have normalized := no_delegation_normalization_keeps_original_occurrences_and_identity_actors
    ordinary accepted present issuance instantiated
  have actual := checked_ordinary_queries_return_exact_roles_without_decision_callbacks
    checked absent sameSourceRow decision state
  simpa only [← normalized.2.1, ← normalized.2.2] using actual

theorem every_explicit_ownership_query_keeps_the_original_result_and_callback_state
    {State : Type} (image : Image) (event : Nat) (references : List References)
    (present : image.ownership = some references)
    (decision : Nat → State → State × Option Nat) (state : State) :
    query image event decision state = originalQuery image event decision state := by
  cases atEvent : image.atoms[event]? <;>
    simp [query, originalQuery, actorReferences, originalReferences, atEvent, present]

theorem invalid_source_rows_and_missing_explicit_rows_remain_rejected
    {State : Type} (image : Image) (event : Nat)
    (decision : Nat → State → State × Option Nat) (state : State)
    (missing : image.atoms[event]? = none ∨
      ∃ references, image.ownership = some references ∧ references[event]? = none) :
    query image event decision state = (state, none) := by
  rcases missing with noEvent | ⟨references, present, noBinding⟩
  · simp [query, actorReferences, noEvent, resolveReferences]
  · cases atEvent : image.atoms[event]? <;>
      simp [query, actorReferences, atEvent, present, noBinding, resolveReferences]

theorem an_unresolved_explicit_sender_stops_before_the_receiver
    {State : Type} (image : Image) (event : Nat) (message : Message)
    (references : List References) (pair : References)
    (present : image.ownership = some references)
    (atEvent : image.atoms[event]? = some message) (atBinding : references[event]? = some pair)
    (decision : Nat → State → State × Option Nat) (state next : State)
    (unresolved : selectActor decision pair.1 state = (next, none)) :
    query image event decision state = (next, none) := by
  simp [query, actorReferences, atEvent, present, atBinding, resolveReferences,
    resolvePair, unresolved]

theorem an_unresolved_explicit_receiver_is_never_replaced_by_its_logical_role
    {State : Type} (image : Image) (event : Nat) (message : Message)
    (references : List References) (pair : References)
    (present : image.ownership = some references)
    (atEvent : image.atoms[event]? = some message) (atBinding : references[event]? = some pair)
    (decision : Nat → State → State × Option Nat) (state middle next : State) (sender : Nat)
    (knownSender : selectActor decision pair.1 state = (middle, some sender))
    (unresolved : selectActor decision pair.2 middle = (next, none)) :
    query image event decision state = (next, none) := by
  simp [query, actorReferences, atEvent, present, atBinding, resolveReferences,
    resolvePair, knownSender, unresolved]

end Hibana.NullableActorRepresentation
