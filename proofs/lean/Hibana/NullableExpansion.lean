import Hibana.SourceResourceOrder

set_option autoImplicit false

namespace Hibana.NullableExpansion
open EndpointDelegation

/- This is the finite-expansion boundary. `Source` is imported unchanged.
   Nullability is immutable metadata at a structural roll site. Runtime entry
   authority and late-first graft admissibility are separate obligations. -/

abbrev Address := List Nat

structure Stamp where
  site : Address
  visit : Nat
  deriving Repr, DecidableEq

structure Instance where
  site : Address
  enclosing : List Stamp
  deriving Repr, DecidableEq

structure Occurrence where
  identity : Instance
  origin : Nat
  message : Message
  deriving Repr, DecidableEq

/-- A genuinely empty semantic subtree has no message position. Its source
    invocation remains named even when several empty subtrees share a cut. -/
inductive Expansion where
  | empty (invocation : Instance)
  | atom (occurrence : Occurrence)
  | seq (left right : Expansion)
  | par (left right : Expansion)
  deriving Repr, DecidableEq

def Expansion.occurrences : Expansion → List Occurrence
  | .empty _ => []
  | .atom occurrence => [occurrence]
  | .seq left right | .par left right => left.occurrences ++ right.occurrences

def Expansion.origins (tree : Expansion) : List Nat :=
  tree.occurrences.map Occurrence.origin

def Expansion.identities (tree : Expansion) : List Instance :=
  tree.occurrences.map Occurrence.identity

def Expansion.eventCount (tree : Expansion) : Nat := tree.occurrences.length

def Expansion.transfers (tree : Expansion) : List EndpointKey :=
  tree.occurrences.filterMap fun occurrence => match occurrence.message.payload with
    | .wire _ => none
    | .endpoint resource => some resource

/-- Order is attached to surviving identities, never to an empty padding
    slot. Parallel operands add no cross-operand edge. -/
def Expansion.Before : Expansion → Instance → Instance → Prop
  | .empty _, _, _ | .atom _, _, _ => False
  | .seq left right, first, second =>
      left.Before first second ∨ right.Before first second ∨
        (first ∈ left.identities ∧ second ∈ right.identities)
  | .par left right, first, second =>
      left.Before first second ∨ right.Before first second

def combineSeq : Option Source → Option Source → Option Source
  | none, right => right
  | left, none => left
  | some left, some right => some (.seq left right)

def combinePar : Option Source → Option Source → Option Source
  | none, right => right
  | left, none => left
  | some left, some right => some (.par left right)

/-- Choices are selected by their structural invocation before this tree is
    checked. Empty operands are actual identities for seq/par, not sends. -/
def Expansion.source? : Expansion → Option Source
  | .empty _ => none
  | .atom occurrence => some (.send occurrence.message)
  | .seq left right => combineSeq left.source? right.source?
  | .par left right => combinePar left.source? right.source?

/-- The layout has positive source slots even at a dormant scope. They are
    immutable audit layout, not selected occurrences, visits or observations. -/
inductive Padded where
  | dormant (invocation : Instance) (origin : Nat) (body : Source)
  | atom (occurrence : Occurrence)
  | seq (left right : Padded)
  | par (left right : Padded)
  | route (invocation : Instance) (resolver : Option Nat) (left right : Padded)
  | visit (invocation : Instance) (ordinal : Nat) (body : Padded)
  | more (earlier next : Padded)
  deriving Repr, DecidableEq

abbrev Choices := Instance → RouteArm

def Padded.layout : Padded → Source
  | .dormant _ _ body => body
  | .atom occurrence => .send occurrence.message
  | .seq left right => .seq left.layout right.layout
  | .more left right => .seq left.layout right.layout
  | .par left right => .par left.layout right.layout
  | .route _ resolver left right => .route resolver left.layout right.layout
  | .visit _ _ body => body.layout

def Padded.erase (choices : Choices) : Padded → Expansion
  | .dormant invocation _ _ => .empty invocation
  | .atom occurrence => .atom occurrence
  | .seq left right => .seq (left.erase choices) (right.erase choices)
  | .more left right => .seq (left.erase choices) (right.erase choices)
  | .par left right => .par (left.erase choices) (right.erase choices)
  | .route invocation _ left right => match choices invocation with
      | .left => left.erase choices
      | .right => right.erase choices
  | .visit _ _ body => body.erase choices

/-- Selecting a padded source skips a dormant subtree before looking at any
    of its route choices, messages or ownership equations. -/
def Padded.selectedSource? (choices : Choices) : Padded → Option Source
  | .dormant _ _ _ => none
  | .atom occurrence => some (.send occurrence.message)
  | .seq left right => combineSeq (left.selectedSource? choices) (right.selectedSource? choices)
  | .more left right => combineSeq (left.selectedSource? choices) (right.selectedSource? choices)
  | .par left right => combinePar (left.selectedSource? choices) (right.selectedSource? choices)
  | .route invocation _ left right => match choices invocation with
      | .left => left.selectedSource? choices
      | .right => right.selectedSource? choices
  | .visit _ _ body => body.selectedSource? choices

def Padded.selections (choices : Choices) : Padded → List (Instance × RouteArm)
  | .dormant _ _ _ | .atom _ => []
  | .seq left right | .par left right | .more left right =>
      left.selections choices ++ right.selections choices
  | .route invocation _ left right =>
      (invocation, choices invocation) :: (match choices invocation with
        | .left => left.selections choices
        | .right => right.selections choices)
  | .visit _ _ body => body.selections choices

def Padded.nextVisit (scope : Instance) : Padded → Nat
  | .dormant _ _ _ | .atom _ => 0
  | .seq left right | .par left right | .route _ _ left right | .more left right =>
      max (left.nextVisit scope) (right.nextVisit scope)
  | .visit invocation ordinal body =>
      max (if invocation = scope then ordinal + 1 else 0) (body.nextVisit scope)

/-- Every extra `More` must select a real source message, including when its
    body contains nested nullable scopes. A first min-one visit whose nested
    bodies select empty is representable, but supplies no active visit credit.
    The explicit `more` constructor distinguishes it from redundant copies. -/
def Padded.Canonical (choices : Choices) : Padded → Prop
  | .dormant _ _ _ | .atom _ => True
  | .seq left right | .par left right | .route _ _ left right =>
      left.Canonical choices ∧ right.Canonical choices
  | .visit _ _ body => body.Canonical choices
  | .more earlier next => earlier.Canonical choices ∧ next.Canonical choices ∧
      (next.erase choices).occurrences ≠ []

def Padded.activeVisits (choices : Choices) : Padded → List (Instance × Nat)
  | .dormant _ _ _ | .atom _ => []
  | .seq left right | .par left right | .more left right =>
      left.activeVisits choices ++ right.activeVisits choices
  | .route invocation _ left right => match choices invocation with
      | .left => left.activeVisits choices
      | .right => right.activeVisits choices
  | .visit invocation ordinal body =>
      if (body.erase choices).occurrences = [] then []
      else (invocation, ordinal) :: body.activeVisits choices

theorem canonical_empty_selects_no_visit (choices : Choices) (tree : Padded)
    (canonical : tree.Canonical choices)
    (empty : (tree.erase choices).occurrences = []) :
    tree.activeVisits choices = [] := by
  induction tree with
  | dormant => rfl
  | atom occurrence => simp [Padded.erase, Expansion.occurrences] at empty
  | seq left right ihl ihr | par left right ihl ihr =>
      have both := List.append_eq_nil_iff.mp empty
      simp [Padded.activeVisits, ihl canonical.1 both.1, ihr canonical.2 both.2]
  | route invocation resolver left right ihl ihr =>
      cases selected : choices invocation with
      | left =>
          simp only [Padded.erase, selected] at empty
          simp [Padded.activeVisits, selected, ihl canonical.1 empty]
      | right =>
          simp only [Padded.erase, selected] at empty
          simp [Padded.activeVisits, selected, ihr canonical.2 empty]
  | visit invocation ordinal body ih =>
      change (body.erase choices).occurrences = [] at empty
      simp [Padded.activeVisits, empty]
  | more earlier next ihl ihr =>
      have both := List.append_eq_nil_iff.mp empty
      exact False.elim (canonical.2.2 both.2)

theorem canonical_more_cannot_add_a_zero_only_visit
    (choices : Choices) (earlier body : Padded) (scope : Instance) (ordinal : Nat)
    (canonical : (Padded.more earlier (.visit scope ordinal body)).Canonical choices) :
    (body.erase choices).occurrences ≠ [] := canonical.2.2

/-- These derivations are tied to the one original positive source and its
    structural address. Repeated bodies retain the same original ordinal and
    receive distinct enclosing visit stamps. Zero is allowed only at an
    explicitly nullable original roll. This relation alone is not admission. -/
inductive Derives (nullable : Address → Bool) :
    Source → Address → List Stamp → Nat → Padded → Prop where
  | send (message : Message) (site : Address) (context : List Stamp) (start : Nat) :
      Derives nullable (.send message) site context start
        (.atom ⟨⟨site, context⟩, start, message⟩)
  | seq {left right : Source} {site : Address} {context : List Stamp} {start : Nat}
      {first second : Padded}
      (a : Derives nullable left (0 :: site) context start first)
      (b : Derives nullable right (1 :: site) context (start + left.eventCount) second) :
      Derives nullable (.seq left right) site context start (.seq first second)
  | par {left right : Source} {site : Address} {context : List Stamp} {start : Nat}
      {first second : Padded}
      (a : Derives nullable left (0 :: site) context start first)
      (b : Derives nullable right (1 :: site) context (start + left.eventCount) second) :
      Derives nullable (.par left right) site context start (.par first second)
  | route {resolver : Option Nat} {left right : Source} {site : Address}
      {context : List Stamp} {start : Nat} {first second : Padded}
      (a : Derives nullable left (0 :: site) context start first)
      (b : Derives nullable right (1 :: site) context (start + left.eventCount) second) :
      Derives nullable (.route resolver left right) site context start
        (.route ⟨site, context⟩ resolver first second)
  | zero {body : Source} {site : Address} {context : List Stamp} {start : Nat}
      (allowed : nullable site = true) :
      Derives nullable (.roll body) site context start (.dormant ⟨site, context⟩ start body)
  | once {body : Source} {site : Address} {context : List Stamp} {start : Nat} {expanded : Padded}
      (inner : Derives nullable body (2 :: site) (⟨site, 0⟩ :: context) start expanded) :
      Derives nullable (.roll body) site context start (.visit ⟨site, context⟩ 0 expanded)
  | more {body : Source} {site : Address} {context : List Stamp} {start : Nat}
      {earlier next : Padded}
      (prior : Derives nullable (.roll body) site context start earlier)
      (inner : Derives nullable body (2 :: site)
        (⟨site, earlier.nextVisit ⟨site, context⟩⟩ :: context) start next) :
      Derives nullable (.roll body) site context start
        (.more earlier (.visit ⟨site, context⟩ (earlier.nextVisit ⟨site, context⟩) next))

theorem original_source_is_positive (source : Source) : 0 < source.eventCount := by
  induction source <;> simp_all [Source.eventCount] <;> omega

theorem padded_layout_is_positive (tree : Padded) : 0 < tree.layout.eventCount := by
  exact original_source_is_positive tree.layout

theorem erasure_commutes_with_selected_source (tree : Padded) (choices : Choices) :
    (tree.erase choices).source? = tree.selectedSource? choices := by
  induction tree with
  | dormant => rfl
  | atom => rfl
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp_all [Padded.erase, Expansion.source?, Padded.selectedSource?]
  | route invocation resolver left right ihl ihr =>
      cases selected : choices invocation <;>
        simp [Padded.erase, Padded.selectedSource?, selected, ihl, ihr]
  | visit invocation ordinal body ih => exact ih

theorem derived_selected_messages_have_exact_original_origins
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) (choices : Choices) :
    ∀ occurrence ∈ (tree.erase choices).occurrences,
      (occurrence.origin, occurrence.message) ∈ source.messageEntries start := by
  induction derived with
  | send message site context start =>
      intro occurrence present
      simp only [Padded.erase, Expansion.occurrences, List.mem_singleton] at present
      subst occurrence
      simp [Source.messageEntries]
  | seq a b ihl ihr | par a b ihl ihr =>
      intro occurrence present
      simp only [Padded.erase, Expansion.occurrences, List.mem_append] at present
      rcases present with left | right
      · exact List.mem_append_left _ (ihl occurrence left)
      · exact List.mem_append_right _ (ihr occurrence right)
  | route a b ihl ihr =>
      intro occurrence present
      simp only [Padded.erase] at present
      split at present
      · exact List.mem_append_left _ (ihl occurrence present)
      · exact List.mem_append_right _ (ihr occurrence present)
  | zero allowed => simp [Padded.erase, Expansion.occurrences]
  | once inner ih => exact ih
  | more prior inner ihl ihr =>
      intro occurrence present
      simp only [Padded.erase, Expansion.occurrences, List.mem_append] at present
      exact present.elim (ihl occurrence) (ihr occurrence)

theorem zero_has_no_semantic_occurrence (invocation : Instance) :
    (Expansion.empty invocation).occurrences = [] ∧
      (Expansion.empty invocation).origins = [] ∧
      (Expansion.empty invocation).transfers = [] ∧
      (Expansion.empty invocation).eventCount = 0 := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem dormant_layout_does_not_select_its_body (invocation : Instance)
    (start : Nat) (body : Source) (choices : Choices) :
    (Padded.dormant invocation start body).layout.eventCount = body.eventCount ∧
      ((Padded.dormant invocation start body).erase choices).eventCount = 0 ∧
      (Padded.dormant invocation start body).selections choices = [] := by exact ⟨rfl, rfl, rfl⟩

theorem zero_keeps_its_structural_invocation (left right : Instance)
    (different : left ≠ right) :
    Expansion.empty left ≠ Expansion.empty right := by
  intro equal
  exact different (Expansion.empty.inj equal)

theorem different_enclosing_visits_do_not_alias (site outer : Address)
    (context : List Stamp) (first second : Nat) (different : first ≠ second) :
    (⟨site, ⟨outer, first⟩ :: context⟩ : Instance) ≠
      ⟨site, ⟨outer, second⟩ :: context⟩ := by
  intro same
  have stampEqual := congrArg (fun value : Instance => value.enclosing.head?) same
  simp only [List.head?_cons, Option.some.injEq] at stampEqual
  exact different (congrArg Stamp.visit stampEqual)

theorem semantic_empty_seq_identities (invocation : Instance) (tree : Expansion)
    (first second : Instance) :
    (Expansion.seq (.empty invocation) tree).occurrences = tree.occurrences ∧
    (Expansion.seq tree (.empty invocation)).occurrences = tree.occurrences ∧
    (Expansion.seq (.empty invocation) tree).source? = tree.source? ∧
    (Expansion.seq tree (.empty invocation)).source? = tree.source? ∧
    ((Expansion.seq (.empty invocation) tree).Before first second ↔ tree.Before first second) ∧
    ((Expansion.seq tree (.empty invocation)).Before first second ↔ tree.Before first second) := by
  simp [Expansion.occurrences, Expansion.source?, combineSeq, Expansion.Before,
    Expansion.identities]
  cases tree.source? <;> rfl

theorem semantic_empty_par_identities (invocation : Instance) (tree : Expansion)
    (first second : Instance) :
    (Expansion.par (.empty invocation) tree).occurrences = tree.occurrences ∧
    (Expansion.par tree (.empty invocation)).occurrences = tree.occurrences ∧
    (Expansion.par (.empty invocation) tree).source? = tree.source? ∧
    (Expansion.par tree (.empty invocation)).source? = tree.source? ∧
    ((Expansion.par (.empty invocation) tree).Before first second ↔ tree.Before first second) ∧
    ((Expansion.par tree (.empty invocation)).Before first second ↔ tree.Before first second) := by
  simp [Expansion.occurrences, Expansion.source?, combinePar, Expansion.Before]
  cases tree.source? <;> rfl

/- `normalizeExpansion` in the existing positive model initializes from its
   expansion's resources. After true erasure, that inventory can be smaller.
   The extension instead passes the ORIGINAL source inventory to the SAME
   elaborator and checks its equations with the ORIGINAL issuance. -/
def normalizeSelected (original : Source) (issuance : List Issuance)
    (selected : Option Source) : Option Normalization := do
  match selected with
  | none => some { issuance, paths := [⟨[], []⟩] }
  | some source =>
      let run ← elaborate original.resources (initialOwners original.resources) [] source 0
      if !(run.equations.all (equationAccepted issuance)) then none else
      let bindings ← run.bindings.mapM fun (event, symbolic) => do
        let binding ← instantiateBinding issuance symbolic
        some (event, binding)
      some { issuance, paths := [⟨[], bindings⟩] }

def Expansion.normalize (original : Source) (issuance : List Issuance) (tree : Expansion) :=
  normalizeSelected original issuance tree.source?

def Padded.normalize (original : Source) (issuance : List Issuance)
    (choices : Choices) (tree : Padded) :=
  normalizeSelected original issuance (tree.selectedSource? choices)

theorem padding_erasure_preserves_the_actual_ownership_check (original : Source)
    (issuance : List Issuance) (choices : Choices) (tree : Padded) :
    (tree.erase choices).normalize original issuance = tree.normalize original issuance choices := by
  simp [Expansion.normalize, Padded.normalize, erasure_commutes_with_selected_source]

theorem zero_normalizes_to_one_empty_path_with_original_issuance (original : Source)
    (issuance : List Issuance) (invocation : Instance) :
    (Expansion.empty invocation).normalize original issuance =
      some { issuance, paths := [⟨[], []⟩] } := by rfl

theorem normalized_issuance_is_never_reinferred (original : Source)
    (issuance : List Issuance) (selected : Option Source) (result : Normalization)
    (accepted : normalizeSelected original issuance selected = some result) :
    result.issuance = issuance := by
  cases selected with
  | none => cases accepted; rfl
  | some source =>
      unfold normalizeSelected at accepted
      obtain ⟨run, runAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
      split at tail
      · contradiction
      · obtain ⟨bindings, bound, same⟩ := Option.bind_eq_some_iff.mp tail
        cases same
        rfl

/-- A successful nonempty check still ran the existing ownership elaborator
    and accepted every resulting ownership equation under the original
    issuance. Erasure never substitutes a permissive transfer checker. -/
theorem selected_acceptance_retains_all_ownership_equations
    (original source : Source) (issuance : List Issuance) (result : Normalization)
    (accepted : normalizeSelected original issuance (some source) = some result) :
    ∃ run,
      elaborate original.resources (initialOwners original.resources) [] source 0 = some run ∧
      run.equations.all (equationAccepted issuance) = true := by
  unfold normalizeSelected at accepted
  obtain ⟨run, runAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
  cases checked : run.equations.all (equationAccepted issuance) with
  | false => simp [checked] at tail
  | true => exact ⟨run, runAt, checked⟩

theorem foreign_endpoint_transfer_is_rejected
    (original : Source) (issuance : List Issuance) (message : Message) (key : EndpointKey)
    (valid : validMessage message = true)
    (transfer : message.payload = .endpoint key)
    (foreign : equationAccepted issuance
      (initialOwners original.resources key, initialOwners original.resources message.sender) = false) :
    normalizeSelected original issuance (some (.send message)) = none := by
  simp [normalizeSelected, elaborate, valid, transfer, foreign]

/-- In a nonempty selected parallel region the original transfer-versus-use
    exclusion is retained, including use of a resource as an ordinary peer
    or as the payload of another transfer. -/
theorem selected_parallel_retains_transfer_use_exclusion
    (original left right : Source) (issuance : List Issuance) (result : Normalization)
    (accepted : normalizeSelected original issuance (some (.par left right)) = some result) :
    ∃ first second,
      elaborate original.resources (initialOwners original.resources) [] left 0 = some first ∧
      elaborate original.resources (initialOwners original.resources) [] right left.eventCount =
        some second ∧
      ∀ leftEvent leftBinding rightEvent rightBinding key,
        (leftEvent, leftBinding) ∈ first.bindings →
        (rightEvent, rightBinding) ∈ second.bindings →
        leftBinding.message.payload = .endpoint key →
        (rightBinding.message.sender = key ∨ rightBinding.message.receiver = key ∨
          rightBinding.message.payload = .endpoint key) → False := by
  obtain ⟨run, runAt, _⟩ := selected_acceptance_retains_all_ownership_equations
    original (.par left right) issuance result accepted
  obtain ⟨first, second, firstAt, secondAt, separated, _⟩ :=
    Hibana.accepted_parallel_elaboration_has_separated_children runAt
  refine ⟨first, second, firstAt, ?_, ?_⟩
  · simpa using secondAt
  · intro leftEvent leftBinding rightEvent rightBinding key leftAt rightAt transfer use
    exact Hibana.accepted_parallel_elaborations_cannot_alias_transfer_and_use
      separated leftAt rightAt transfer use

theorem erased_transfer_inventory_cannot_change_an_original_issuer
    (original : Source) (issuance : List Issuance) (key : EndpointKey) (actor : Nat)
    (resource : key ∈ original.resources) (issued : issuer? issuance key = some actor) :
    instantiate issuance (initialOwners original.resources key) = some actor := by
  simp [initialOwners, resource, instantiate, issued]

theorem empty_path_has_no_local_or_wire_action (id : ActionId) :
    action? [] id = none := by simp [action?]

def visitCredit (bindings : List (Nat × Binding)) (actor : Nat)
    (committed : ActionId → Bool) : Prop :=
  (∃ id action, action? bindings id = some action ∧ action.actor = actor) ∧
    ∀ id action, action? bindings id = some action → action.actor = actor → committed id = true

theorem zero_never_supplies_completed_visit_credit (actor : Nat)
    (committed : ActionId → Bool) : ¬ visitCredit [] actor committed := by
  rintro ⟨⟨id, action, decoded, _⟩, _⟩
  simp [action?] at decoded

theorem committed_credit_has_an_actual_actor_operation
    (bindings : List (Nat × Binding)) (actor : Nat) (committed : ActionId → Bool)
    (credit : visitCredit bindings actor committed) :
    ∃ id action, action? bindings id = some action ∧ action.actor = actor ∧ committed id = true := by
  obtain ⟨id, action, decoded, actorAt⟩ := credit.1
  exact ⟨id, action, decoded, actorAt, credit.2 id action decoded actorAt⟩

/- Accepted frames and committed actor operations are distinct evidence.
   No constructor below asserts that an uncommitted poll happened. -/
inductive Phase where
  | accepted
  | committed (side : Side)
  deriving Repr, DecidableEq

structure Evidence where
  occurrence : Occurrence
  phase : Phase
  deriving Repr, DecidableEq

def Evidence.supported (tree : Expansion) (evidence : Evidence) : Prop :=
  evidence.occurrence ∈ tree.occurrences ∧
    match evidence.phase with
    | .accepted => evidence.occurrence.message.sender ≠ evidence.occurrence.message.receiver
    | .committed .send | .committed .receive =>
        evidence.occurrence.message.sender ≠ evidence.occurrence.message.receiver
    | .committed .local =>
        evidence.occurrence.message.sender = evidence.occurrence.message.receiver

def preservesEvidence (history : List Evidence) (tree : Expansion) : Prop :=
  ∀ evidence ∈ history, evidence.supported tree

theorem real_partial_visit_cannot_be_replaced_by_zero (invocation : Instance)
    (history : List Evidence) (evidence : Evidence) (observed : evidence ∈ history) :
    ¬ preservesEvidence history (.empty invocation) := by
  intro preserved
  have present := (preserved evidence observed).1
  simp [Expansion.occurrences] at present

theorem erasure_preserves_selected_evidence_exactly (tree : Padded) (choices : Choices)
    (history : List Evidence) :
    (∀ evidence ∈ history, evidence.supported (tree.erase choices)) ↔
      preservesEvidence history (tree.erase choices) := by rfl

/-- A hole may be arbitrarily nested in a selected seq/par context. Its
    siblings retain their own structural occurrence identities. -/
inductive Context where
  | hole
  | seqLeft (inner : Context) (right : Expansion)
  | seqRight (left : Expansion) (inner : Context)
  | parLeft (inner : Context) (right : Expansion)
  | parRight (left : Expansion) (inner : Context)

def Context.plug : Context → Expansion → Expansion
  | .hole, tree => tree
  | .seqLeft inner right, tree => .seq (inner.plug tree) right
  | .seqRight left inner, tree => .seq left (inner.plug tree)
  | .parLeft inner right, tree => .par (inner.plug tree) right
  | .parRight left inner, tree => .par left (inner.plug tree)

def Context.outside : Context → List Instance
  | .hole => []
  | .seqLeft inner right | .parLeft inner right => inner.outside ++ right.identities
  | .seqRight left inner | .parRight left inner => left.identities ++ inner.outside

theorem plugged_zero_retains_only_outside_identities (context : Context) (scope : Instance) :
    (context.plug (.empty scope)).identities = context.outside := by
  induction context <;> simp_all [Context.plug, Context.outside, Expansion.identities,
    Expansion.occurrences, List.map_append]

theorem context_retains_inside_identity (context : Context) (tree : Expansion)
    (identity : Instance) (inside : identity ∈ tree.identities) :
    identity ∈ (context.plug tree).identities := by
  induction context with
  | hole => exact inside
  | seqLeft inner right ih | parLeft inner right ih =>
      simpa only [Context.plug, Expansion.identities, Expansion.occurrences,
        List.map_append] using List.mem_append_left right.identities ih
  | seqRight left inner ih | parRight left inner ih =>
      simpa only [Context.plug, Expansion.identities, Expansion.occurrences,
        List.map_append] using List.mem_append_right left.identities ih

theorem unique_context_cannot_alias_an_inside_identity (context : Context)
    (tree : Expansion) (identity : Instance)
    (unique : (context.plug tree).identities.Nodup)
    (inside : identity ∈ tree.identities) : identity ∉ context.outside := by
  induction context with
  | hole => simp [Context.outside]
  | seqLeft inner right ih | parLeft inner right ih =>
      have separate := List.nodup_append.mp
        (show ((inner.plug tree).identities ++ right.identities).Nodup from by
          simpa only [Context.plug, Expansion.identities, Expansion.occurrences,
            List.map_append] using unique)
      intro outside
      rcases List.mem_append.mp outside with inInner | inRight
      · exact ih separate.1 inInner
      · exact separate.2.2 identity (context_retains_inside_identity inner tree identity inside)
          identity inRight rfl
  | seqRight left inner ih | parRight left inner ih =>
      have separate := List.nodup_append.mp
        (show (left.identities ++ (inner.plug tree).identities).Nodup from by
          simpa only [Context.plug, Expansion.identities, Expansion.occurrences,
            List.map_append] using unique)
      intro outside
      rcases List.mem_append.mp outside with inLeft | inInner
      · exact separate.2.2 identity inLeft identity
          (context_retains_inside_identity inner tree identity inside) rfl
      · exact ih separate.2.1 inInner

/-- This is the partial-visit obligation inside an arbitrary surrounding
    continuation. An accepted-but-unpublished frame is enough; it need not
    have both commits. A sibling with the same original message cannot hide
    its loss because the checked occurrence identities are unique. -/
theorem nested_real_partial_visit_cannot_be_erased
    (context : Context) (body : Expansion) (scope : Instance)
    (history : List Evidence) (evidence : Evidence)
    (unique : (context.plug body).identities.Nodup)
    (observed : evidence ∈ history) (inside : evidence.supported body) :
    ¬ preservesEvidence history (context.plug (.empty scope)) := by
  intro preserved
  have insideIdentity : evidence.occurrence.identity ∈ body.identities :=
    List.mem_map.mpr ⟨evidence.occurrence, inside.1, rfl⟩
  have present := (preserved evidence observed).1
  have outsideIdentity : evidence.occurrence.identity ∈
      (context.plug (.empty scope)).identities :=
    List.mem_map.mpr ⟨evidence.occurrence, present, rfl⟩
  rw [plugged_zero_retains_only_outside_identities] at outsideIdentity
  exact unique_context_cannot_alias_an_inside_identity context body
    evidence.occurrence.identity unique insideIdentity outsideIdentity

/-- Interface consumed by the future EPF implementation. The original
    nonempty source is checked once by its existing all-path normalizer;
    selected expansion checking reuses that exact issuance. Runtime entry
    and complete capture matching remain separate required certificates. -/
structure ExpansionCertificate (nullable : Address → Bool) (original : Source)
    (choices : Choices) (tree : Padded) where
  originalNormalization : Normalization
  originalAccepted : EndpointDelegation.normalize original = some originalNormalization
  derivesOriginal : Derives nullable original [] [] 0 tree
  canonical : tree.Canonical choices
  unique : (tree.erase choices).identities.Nodup
  selectedNormalization : Normalization
  selectedAccepted : tree.normalize original originalNormalization.issuance choices =
    some selectedNormalization

theorem certificate_preserves_original_issuance
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (certificate : ExpansionCertificate nullable original choices tree) :
    certificate.selectedNormalization.issuance = certificate.originalNormalization.issuance :=
  normalized_issuance_is_never_reinferred original certificate.originalNormalization.issuance
    (tree.selectedSource? choices) certificate.selectedNormalization certificate.selectedAccepted

#print axioms derived_selected_messages_have_exact_original_origins
#print axioms padding_erasure_preserves_the_actual_ownership_check
#print axioms normalized_issuance_is_never_reinferred
#print axioms erased_transfer_inventory_cannot_change_an_original_issuer
#print axioms semantic_empty_seq_identities
#print axioms semantic_empty_par_identities
#print axioms zero_never_supplies_completed_visit_credit
#print axioms committed_credit_has_an_actual_actor_operation
#print axioms real_partial_visit_cannot_be_replaced_by_zero
#print axioms canonical_empty_selects_no_visit
#print axioms canonical_more_cannot_add_a_zero_only_visit
#print axioms selected_acceptance_retains_all_ownership_equations
#print axioms foreign_endpoint_transfer_is_rejected
#print axioms selected_parallel_retains_transfer_use_exclusion
#print axioms nested_real_partial_visit_cannot_be_erased
#print axioms certificate_preserves_original_issuance

end Hibana.NullableExpansion
