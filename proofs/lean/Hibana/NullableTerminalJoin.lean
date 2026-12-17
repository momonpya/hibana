import Hibana.NullableTerminalSearch
import Hibana.NullableBranchInterval
import Hibana.SourceResourceContinuation
import Hibana.ReceiptBindings
import Hibana.NullableControlledReceipt
import Hibana.NullableTerminalTarget

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Hibana.NullableTerminalJoin
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors NullableHardOrigins NullableTerminalCut
open NullableTerminalSearch NullableBranchInterval

private local instance : BEq Selection := ⟨fun left right => decide (left = right)⟩
private local instance : ReflBEq Selection where
  rfl := by intro value; exact decide_eq_true rfl
private local instance : LawfulBEq Selection where
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

/- A source-only immediate binary join supplies an ordinary original-head
origin. The two arms are checked independently. No live/final choice, new
head, completion bit, received value or permission is introduced.

The literal row index below is derived from the actual Source and retains
every enclosing full Route identity. The first group of lemmas connects it
to the existing successful ownership normalizer, rather than assuming that
an arbitrary table contains the selected arm's head. -/

structure LiteralRow where
  event : Nat
  message : Message
  requirements : List Selection
  deriving Repr, DecidableEq

def literalRows : Source → Nat → List Selection → List LiteralRow
  | .send message, first, context => [⟨first, message, context⟩]
  | .seq left right, first, context | .par left right, first, context =>
      literalRows left first context ++ literalRows right (first + left.eventCount) context
  | .route _ left right, first, context =>
      let split := first + left.eventCount
      let scope : Scope := ⟨first, split, split + right.eventCount⟩
      literalRows left first (⟨scope, .left⟩ :: context) ++
        literalRows right split (⟨scope, .right⟩ :: context)
  | .roll body, first, context => literalRows body first context

def requirementsSatisfied (path : List Selection) (requirements : List Selection) : Bool :=
  requirements.all fun required => decide (chosen? path required.scope = some required.arm)

private theorem satisfied_cons (path : List Selection) (requirement : Selection)
    (context : List Selection) :
    requirementsSatisfied path (requirement :: context) =
      (decide (chosen? path requirement.scope = some requirement.arm) &&
        requirementsSatisfied path context) := rfl

def LiteralRow.selected (row : LiteralRow) (path : List Selection) : Bool :=
  requirementsSatisfied path row.requirements

def retainedMessages (path : List Selection) (rows : List LiteralRow) : List (Nat × Message) :=
  rows.filterMap fun row => if row.selected path then some (row.event, row.message) else none

def selectedMessages (path : List Selection) : Source → Nat → List (Nat × Message)
  | .send message, first => [(first, message)]
  | .seq left right, first | .par left right, first =>
      selectedMessages path left first ++ selectedMessages path right (first + left.eventCount)
  | .route _ left right, first =>
      let split := first + left.eventCount
      match chosen? path ⟨first, split, split + right.eventCount⟩ with
      | none => []
      | some .left => selectedMessages path left first
      | some .right => selectedMessages path right split
  | .roll body, first => selectedMessages path body first

private theorem retained_append (path : List Selection) (left right : List LiteralRow) :
    retainedMessages path (left ++ right) =
      retainedMessages path left ++ retainedMessages path right := by
  simp [retainedMessages, List.filterMap_append]

private theorem binary_selection {α : Type} (satisfied : Bool) (choice : Option RouteArm)
    (left right : List α) :
    ((if decide (choice = some .left) && satisfied then left else []) ++
      (if decide (choice = some .right) && satisfied then right else [])) =
      (if satisfied then match choice with
       | none => [] | some .left => left | some .right => right else []) := by
  cases satisfied <;> cases choice with
  | none => rfl
  | some side => cases side <;> simp

theorem literal_route_index_keeps_exact_selected_source_messages
    (source : Source) (path : List Selection) (first : Nat) (context : List Selection) :
    retainedMessages path (literalRows source first context) =
      if requirementsSatisfied path context then selectedMessages path source first else [] := by
  induction source generalizing first context with
  | send message =>
      cases satisfied : requirementsSatisfied path context <;>
        simp [literalRows, retainedMessages, LiteralRow.selected, selectedMessages, satisfied]
  | seq left right leftIH rightIH | par left right leftIH rightIH =>
      simp only [literalRows, retained_append, leftIH, rightIH, selectedMessages]
      cases requirementsSatisfied path context <;> simp
  | route resolver left right leftIH rightIH =>
      simp only [literalRows, retained_append, leftIH, rightIH, selectedMessages]
      simp only [satisfied_cons]
      exact binary_selection _ _ _ _
  | roll body ih => simpa only [literalRows, selectedMessages] using ih first context

theorem successful_elaboration_has_exact_selected_messages
    {source : Source} {resources : List EndpointKey} {owners : OwnerMap}
    {path : List Selection} {first : Nat} {run : Elaboration}
    (accepted : elaborate resources owners path source first = some run) :
    run.messageEntries = selectedMessages path source first := by
  induction source generalizing owners first run with
  | send message =>
      simp only [elaborate] at accepted
      split at accepted
      next invalid => simp at accepted
      next valid =>
        cases payload : message.payload with
        | wire schema | endpoint key =>
            simp only [payload] at accepted
            cases Option.some.inj accepted
            rfl
  | seq left right leftIH rightIH =>
      change (elaborate resources owners path left first).bind _ = some run at accepted
      obtain ⟨leftRun, leftAt, remaining⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨rightRun, rightAt, written⟩ := Option.bind_eq_some_iff.mp remaining
      cases Option.some.inj written
      simp only [Elaboration.messageEntries, List.map_append]
      change leftRun.messageEntries ++ rightRun.messageEntries = _
      rw [leftIH leftAt, rightIH rightAt]
      rfl
  | par left right leftIH rightIH =>
      obtain ⟨leftRun, rightRun, leftAt, rightAt, _, rfl⟩ :=
        accepted_parallel_elaboration_has_separated_children accepted
      simp only [Elaboration.messageEntries, List.map_append]
      change leftRun.messageEntries ++ rightRun.messageEntries = _
      rw [leftIH leftAt, rightIH rightAt]
      rfl
  | route resolver left right leftIH rightIH =>
      simp only [elaborate] at accepted
      split at accepted
      next invalid => simp at accepted
      next valid =>
        obtain ⟨side, chosen, selected⟩ := Option.bind_eq_some_iff.mp accepted
        cases side with
        | left => simpa [selectedMessages, chosen] using leftIH selected
        | right => simpa [selectedMessages, chosen] using rightIH selected
  | roll body ih =>
      change (elaborate resources owners path body first).bind _ = some run at accepted
      obtain ⟨inner, innerAt, written⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj written
      simpa only [Elaboration.messageEntries, selectedMessages] using ih innerAt

private theorem instantiation_keeps_all_message_entries
    {issuance : List Issuance} {symbolic : List (Nat × SymbolicBinding)}
    {bindings : Rows}
    (mapped : (symbolic.mapM fun (event, row) => do
      let binding ← instantiateBinding issuance row
      some (event, binding)) = some bindings) :
    bindings.map (fun row => (row.1, row.2.message)) =
      symbolic.map (fun row => (row.1, row.2.message)) := by
  induction symbolic generalizing bindings with
  | nil => simp at mapped; subst bindings; rfl
  | cons head tail ih =>
      cases atHead : instantiateBinding issuance head.2 with
      | none => simp [atHead] at mapped
      | some binding =>
          cases atTail : (tail.mapM fun (event, row) => do
              let bound ← instantiateBinding issuance row
              some (event, bound)) with
          | none =>
              change (tail.mapM fun entry => (instantiateBinding issuance entry.2).bind
                fun bound => some (entry.1, bound)) = none at atTail
              simp [atHead, atTail] at mapped
          | some rest =>
              change (tail.mapM fun entry => (instantiateBinding issuance entry.2).bind
                fun bound => some (entry.1, bound)) = some rest at atTail
              have same : bindings = (head.1, binding) :: rest :=
                (Option.some.inj (by simpa [atHead, atTail] using mapped)).symm
              rw [same]
              have message := (instantiated_binding_retains_message_and_actor_references atHead).1
              simp only [List.map_cons, message, ih atTail]

theorem normalized_bindings_are_exact_literal_selected_rows
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths) :
    path.bindings.map (fun row => (row.1, row.2.message)) =
      retainedMessages path.selections (literalRows source 0 []) := by
  obtain ⟨run, elaborated, _, mapped⟩ :=
    accepted_normalized_path_has_its_exact_issuance_derivation accepted member
  rw [instantiation_keeps_all_message_entries mapped]
  change run.messageEntries = _
  rw [successful_elaboration_has_exact_selected_messages elaborated,
    literal_route_index_keeps_exact_selected_source_messages]
  rfl

theorem a_selected_literal_row_has_a_real_normalized_binding
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    {row : LiteralRow}
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths)
    (original : row ∈ literalRows source 0 []) (selected : row.selected path.selections = true) :
    ∃ binding, (row.event, binding) ∈ path.bindings ∧ binding.message = row.message := by
  have retained : (row.event, row.message) ∈
      retainedMessages path.selections (literalRows source 0 []) := by
    apply List.mem_filterMap.mpr
    exact ⟨row, original, by simp [selected]⟩
  rw [← normalized_bindings_are_exact_literal_selected_rows accepted member] at retained
  obtain ⟨entry, present, same⟩ := List.mem_map.mp retained
  have eventSame : entry.1 = row.event := congrArg Prod.fst same
  have messageSame : entry.2.message = row.message := congrArg Prod.snd same
  rcases entry with ⟨event, binding⟩
  dsimp only at eventSame messageSame
  subst event
  exact ⟨binding, present, messageSame⟩

theorem every_real_normalized_binding_keeps_its_full_selected_literal_context
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    {event : Nat} {binding : Binding}
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths)
    (present : (event, binding) ∈ path.bindings) :
    ∃ row ∈ literalRows source 0 [], row.event = event ∧
      row.message = binding.message ∧ row.selected path.selections = true := by
  have mapped : (event, binding.message) ∈
      path.bindings.map (fun row => (row.1, row.2.message)) :=
    List.mem_map.mpr ⟨(event, binding), present, rfl⟩
  rw [normalized_bindings_are_exact_literal_selected_rows accepted member] at mapped
  obtain ⟨row, original, retained⟩ := List.mem_filterMap.mp mapped
  cases selected : row.selected path.selections with
  | false => simp [selected] at retained
  | true =>
      have same : (row.event, row.message) = (event, binding.message) := by
        simpa [selected] using retained
      exact ⟨row, original, congrArg Prod.fst same, congrArg Prod.snd same, selected⟩

theorem generated_path_selects_every_original_route
    {scopes : List Scope} {path : List Selection} (member : path ∈ paths scopes)
    {scope : Scope} (original : scope ∈ scopes) :
    ∃ side, chosen? path scope = some side := by
  induction scopes generalizing path with
  | nil => simp at original
  | cons first rest ih =>
      simp only [paths, List.mem_append, List.mem_map] at member
      rcases member with ⟨tail, generated, rfl⟩ | ⟨tail, generated, rfl⟩
      all_goals
        by_cases same : first = scope
        · subst scope; simp [chosen?]
        · have inside : scope ∈ rest := (List.mem_cons.mp original).resolve_left (Ne.symm same)
          obtain ⟨side, selected⟩ := ih generated inside
          exact ⟨side, by simpa [chosen?, same] using selected⟩

theorem normalization_retains_its_generated_route_path
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths) :
    path.selections ∈ paths (source.scopes 0) := by
  have separated := accepted_global_retains_static_parallel_separation accepted
  simp only [normalize, separated, Bool.not_true, Bool.false_eq_true, ite_false] at accepted
  change ((paths (source.scopes 0)).mapM fun selections => do
    let run ← elaborate source.resources (initialOwners source.resources) selections source 0
    some (selections, run)).bind _ = some normalized at accepted
  obtain ⟨runs, runsAt, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨issuance, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  cases solved : (runs.flatMap fun run => run.2.equations).all (equationAccepted issuance) with
  | false => simp [solved] at remaining
  | true =>
      simp only [solved, Bool.not_true, Bool.false_eq_true, ite_false] at remaining
      obtain ⟨normalizedPaths, normalizedAt, written⟩ := Option.bind_eq_some_iff.mp remaining
      cases Option.some.inj written
      obtain ⟨entry, present, mapped⟩ := successful_option_mapM_has_input normalizedAt path member
      obtain ⟨bindings, _, result⟩ := Option.bind_eq_some_iff.mp mapped
      have same := Option.some.inj result
      obtain ⟨selections, generated, runAt⟩ := successful_option_mapM_has_input runsAt entry present
      obtain ⟨run, _, result⟩ := Option.bind_eq_some_iff.mp runAt
      have entrySame := Option.some.inj result
      simpa only [← same, ← entrySame] using generated

def routeScope (route : OriginalRoute) : Scope :=
  ⟨route.origin, route.split, route.stop⟩

theorem original_route_index_uses_the_same_complete_scope_identities
    (source : Source) (site : Address) (first : Nat) :
    (sourceRoutes source site first).map routeScope = source.scopes first := by
  induction source generalizing site first with
  | send => rfl
  | seq left right leftIH rightIH | par left right leftIH rightIH =>
      simp [sourceRoutes, Source.scopes, List.map_append, leftIH, rightIH]
  | route resolver left right leftIH rightIH =>
      simp [sourceRoutes, Source.scopes, routeScope, OriginalRoute.split,
        OriginalRoute.stop, List.map_append, leftIH, rightIH]
  | roll body ih => simpa [sourceRoutes, Source.scopes] using ih (2 :: site) first

def realWire (row : LiteralRow) : Bool :=
  wire row.message && decide (row.message.sender ≠ row.message.receiver)

def armBounds (route : OriginalRoute) (side : RouteArm) : Nat × Nat :=
  match side with
  | .left => (route.origin, route.split)
  | .right => (route.split, route.stop)

def rangeRequires (first stop : Nat) (requirement : Selection) : Bool :=
  match requirement.arm with
  | .left => decide (requirement.scope.start ≤ first ∧ stop ≤ requirement.scope.split)
  | .right => decide (requirement.scope.split ≤ first ∧ stop ≤ requirement.scope.stop)

def outsideJoinRequired (route : OriginalRoute) (point head : LiteralRow) : Bool :=
  head.requirements.all fun requirement =>
    decide (requirement.scope = (routeScope route)) || decide (requirement ∈ point.requirements)

structure Join where
  route : OriginalRoute
  roll : StaticRoll
  point : LiteralRow
  leftHead : LiteralRow
  rightHead : LiteralRow
  deriving Repr, DecidableEq

def Join.head (join : Join) (side : RouteArm) : LiteralRow :=
  match side with | .left => join.leftHead | .right => join.rightHead

def ownerAt (actors : Nat → Option (Nat × Nat)) (owner event : Nat) : Bool :=
  (actors event).any fun pair => decide (pair.1 = owner)

def Join.headFacts (join : Join) (source : Source) (nullable : Address → Bool)
    (actors : Nat → Option (Nat × Nat)) (owner : Nat) (side : RouteArm) : Prop :=
  let head := join.head side
  let bounds := armBounds join.route side
  head ∈ literalRows source 0 [] ∧
  bounds.1 ≤ head.event ∧ head.event < bounds.2 ∧
  head.event < source.eventCount ∧
  realWire head = true ∧ ownerAt actors owner head.event = true ∧
  innermostRoll source head.event = some join.roll ∧
  NullableTerminalTarget.sourceHead source join.roll.origin head.event = true ∧
  (⟨(routeScope join.route), side⟩ : Selection) ∈ head.requirements ∧
  head.requirements.all (rangeRequires bounds.1 bounds.2) = true ∧
  outsideJoinRequired join.route join.point head = true ∧
  source.before head.event join.point.event = true ∧
  sameNullableContext source nullable head.event join.point.event = true

def Join.facts (join : Join) (source : Source) (nullable : Address → Bool)
    (actors : Nat → Option (Nat × Nat)) (owner : Nat) : Prop :=
  join.route ∈ sourceRoutes source [] 0 ∧
  join.roll ∈ sourceRolls source [] 0 ∧
  (2 :: join.roll.site).IsSuffix join.route.site ∧
  join.roll.origin ≤ join.route.origin ∧
  join.route.origin < join.route.split ∧ join.route.split < join.route.stop ∧
  join.route.stop ≤ join.point.event ∧
  join.point.event < join.roll.origin + join.roll.body.eventCount ∧
  join.point.event < source.eventCount ∧
  join.point ∈ literalRows source 0 [] ∧
  realWire join.point = true ∧ ownerAt actors owner join.point.event = true ∧
  innermostRoll source join.point.event = some join.roll ∧
  join.headFacts source nullable actors owner .left ∧
  join.headFacts source nullable actors owner .right

instance (join : Join) (source : Source) (nullable : Address → Bool)
    (actors : Nat → Option (Nat × Nat)) (owner : Nat) (side : RouteArm) :
    Decidable (join.headFacts source nullable actors owner side) := by
  unfold Join.headFacts
  infer_instance

instance (join : Join) (source : Source) (nullable : Address → Bool)
    (actors : Nat → Option (Nat × Nat)) (owner : Nat) :
    Decidable (join.facts source nullable actors owner) := by
  unfold Join.facts
  infer_instance

def Join.check (join : Join) (source : Source) (nullable : Address → Bool)
    (actors : Nat → Option (Nat × Nat)) (owner : Nat) : Bool :=
  decide (join.facts source nullable actors owner)

theorem checked_join_retains_both_original_arm_obligations
    {join : Join} {source : Source} {nullable : Address → Bool}
    {actors : Nat → Option (Nat × Nat)} {owner : Nat}
    (checked : join.check source nullable actors owner = true) :
    join.headFacts source nullable actors owner .left ∧
      join.headFacts source nullable actors owner .right := by
  have facts : join.facts source nullable actors owner := of_decide_eq_true checked
  rcases facts with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, left, right⟩
  exact ⟨left, right⟩

theorem neither_current_arm_nor_a_missing_opposite_root_can_replace_both_checks
    {join : Join} {source : Source} {nullable : Address → Bool}
    {actors : Nat → Option (Nat × Nat)} {owner : Nat} {side : RouteArm}
    (missing : ¬ join.headFacts source nullable actors owner side) :
    join.check source nullable actors owner = false := by
  cases result : join.check source nullable actors owner with
  | false => rfl
  | true =>
      have both := checked_join_retains_both_original_arm_obligations result
      cases side with
      | left => exact False.elim (missing both.1)
      | right => exact False.elim (missing both.2)

theorem every_other_head_route_is_required_by_the_owner_point
    {route : OriginalRoute} {point head : LiteralRow}
    (checked : outsideJoinRequired route point head = true)
    {requirement : Selection} (present : requirement ∈ head.requirements)
    (different : requirement.scope ≠ (routeScope route)) : requirement ∈ point.requirements := by
  have item := List.all_eq_true.mp checked requirement present
  simpa [different] using item

theorem the_chosen_arm_supplies_its_actual_mandatory_head
    {join : Join} {source : Source} {nullable : Address → Bool}
    {actors : Nat → Option (Nat × Nat)} {owner : Nat} {side : RouteArm}
    {path : List Selection}
    (headChecked : join.headFacts source nullable actors owner side)
    (pointSelected : join.point.selected path = true)
    (choice : chosen? path (routeScope join.route) = some side) :
    (join.head side).selected path = true := by
  rcases headChecked with
    ⟨_, firstBound, lastBound, _, _, _, _, _, _, mandatory, inherited, _, _⟩
  apply List.all_eq_true.mpr
  intro requirement present
  by_cases same : requirement.scope = (routeScope join.route)
  · have required := List.all_eq_true.mp mandatory requirement present
    have armSame : requirement.arm = side := by
      cases side <;> cases arm : requirement.arm <;>
        simp_all [rangeRequires, armBounds, routeScope]
      all_goals omega
    simp [same, armSame, choice]
  · have retained := every_other_head_route_is_required_by_the_owner_point inherited present same
    exact List.all_eq_true.mp pointSelected requirement retained

theorem every_normalized_path_of_a_join_chooses_one_certified_original_head
    {join : Join} {source : Source} {nullable : Address → Bool}
    {actors : Nat → Option (Nat × Nat)} {owner : Nat}
    {normalized : Normalization} {path : NormalizedPath}
    (checked : join.check source nullable actors owner = true)
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths)
    (pointSelected : join.point.selected path.selections = true) :
    ∃ side binding,
      chosen? path.selections (routeScope join.route) = some side ∧
      (join.head side).selected path.selections = true ∧
      ((join.head side).event, binding) ∈ path.bindings ∧
      binding.message = (join.head side).message := by
  have facts : join.facts source nullable actors owner := of_decide_eq_true checked
  have scope : (routeScope join.route) ∈ source.scopes 0 := by
    rw [← original_route_index_uses_the_same_complete_scope_identities source [] 0]
    exact List.mem_map.mpr ⟨join.route, facts.1, rfl⟩
  obtain ⟨side, choice⟩ := generated_path_selects_every_original_route
    (normalization_retains_its_generated_route_path accepted member) scope
  have both := checked_join_retains_both_original_arm_obligations checked
  have headChecked : join.headFacts source nullable actors owner side := by
    cases side with | left => exact both.1 | right => exact both.2
  have selected := the_chosen_arm_supplies_its_actual_mandatory_head headChecked pointSelected choice
  obtain ⟨binding, present, same⟩ := a_selected_literal_row_has_a_real_normalized_binding
    accepted member headChecked.1 selected
  exact ⟨side, binding, choice, selected, present, same⟩

/- This is the existing original-source actor-query soundness boundary.
The new query asks it for both the head and suffix, without live-choice fallback. -/
def OriginalActorsAgree (normalized : Normalization)
    (actors : Nat → Option (Nat × Nat)) : Prop :=
  ∀ path ∈ normalized.paths, ∀ event binding,
    (event, binding) ∈ path.bindings → ∀ pair, actors event = some pair →
    pair = (binding.senderActor, binding.receiverActor)

def decodedLiteralActors (columns : DecodedProgramColumns)
    (known : Nat → Nat → Option RouteArm) (event : Nat) : Option (Nat × Nat) := do
  let (sender, receiver) ← columns.actorBindings[event]?
  let senderActor ← columns.selectedActor? (known event) sender
  let receiverActor ← columns.selectedActor? (known event) receiver
  some (senderActor, receiverActor)

theorem original_actor_agreement_follows_from_the_existing_decoded_partial_query
    {normalized : Normalization} {columns : DecodedProgramColumns}
    {markers : List DecodedScopeMarker} {known : Nat → Nat → Option RouteArm}
    (matched : ∀ path ∈ normalized.paths, columns.sourcePathMatches markers path = true)
    (literalExtension : ∀ path ∈ normalized.paths, ∀ event binding,
      (event, binding) ∈ path.bindings → ∀ scope arm,
      known event scope = some arm → sourcePathArm? markers path scope = some arm) :
    OriginalActorsAgree normalized (decodedLiteralActors columns known) := by
  intro path member event binding present pair queried
  obtain ⟨sender, receiver, bindingAt, sendAgrees, receiveAgrees⟩ :=
    matching_source_path_binds_partially_known_actors (matched path member)
      (literalExtension path member event binding present) present
  simp only [decodedLiteralActors, bindingAt, Option.bind_eq_bind, Option.bind_some] at queried
  obtain ⟨senderActor, senderAt, remaining⟩ := Option.bind_eq_some_iff.mp queried
  obtain ⟨receiverActor, receiverAt, written⟩ := Option.bind_eq_some_iff.mp remaining
  have same := Option.some.inj written
  rw [← same, sendAgrees senderActor senderAt, receiveAgrees receiverActor receiverAt]

theorem original_owner_query_is_the_actual_selected_sender
    {normalized : Normalization} {actors : Nat → Option (Nat × Nat)}
    {path : NormalizedPath} {event owner : Nat} {binding : Binding}
    (agreement : OriginalActorsAgree normalized actors) (member : path ∈ normalized.paths)
    (present : (event, binding) ∈ path.bindings) (checked : ownerAt actors owner event = true) :
    binding.senderActor = owner := by
  cases found : actors event with
  | none => simp [ownerAt, found] at checked
  | some pair =>
      have same := agreement path member event binding present pair found
      subst pair
      simpa [ownerAt, found] using checked

private theorem normalized_binding_events_are_unique
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths) :
    (path.bindings.map Prod.fst).Nodup := by
  obtain ⟨run, elaborated, _, mapped⟩ :=
    accepted_normalized_path_has_its_exact_issuance_derivation accepted member
  have ordered := accepted_binding_occurrence_enumeration_increases elaborated
  have orderedKeys : (run.bindings.map Prod.fst).Pairwise (fun a b => a < b) := by
    simpa only [List.pairwise_map] using ordered
  have unique : (run.bindings.map Prod.fst).Nodup :=
    orderedKeys.imp (fun before => Nat.ne_of_lt before)
  have same := congrArg (List.map Prod.fst) (instantiation_keeps_all_message_entries mapped)
  simp only [List.map_map, Function.comp_def] at same
  rw [same]
  exact unique

def joinedWitness (body : Body) (head point : Nat) : Witness :=
  ⟨body.identity, .accepted head, [.committed ⟨head, .send⟩, .accepted point]⟩

theorem an_actual_owner_head_and_hard_edge_construct_the_original_witness
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner head point : Nat} {headBinding pointBinding : Binding}
    (headAt : bindings.find? (fun row => row.1 == head) = some (head, headBinding))
    (pointAt : bindings.find? (fun row => row.1 == point) = some (point, pointBinding))
    (headWire : headBinding.message.sender ≠ headBinding.message.receiver)
    (pointWire : pointBinding.message.sender ≠ pointBinding.message.receiver)
    (headOwner : headBinding.senderActor = owner) (pointOwner : pointBinding.senderActor = owner)
    (headInside : body.first ≤ head ∧ head < body.stop)
    (pointInside : body.first ≤ point ∧ point < body.stop)
    (bounded : head < source.eventCount ∧ point < source.eventCount)
    (before : source.before head point = true)
    (context : sameNullableContext source nullable head point = true) :
    checkedWitness (joinedWitness body head point) source nullable bindings body owner
      (.accepted point) = true := by
  have hard := source_before_with_checked_context_is_a_hard_edge
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounded, before⟩) context
  have different : head ≠ point := Nat.ne_of_lt (source_order_strictly_increases_event before)
  have notSame : (head == point) = false := decide_eq_false different
  have headSelf : (headBinding.message.sender == headBinding.message.receiver) = false :=
    decide_eq_false headWire
  have pointSelf : (pointBinding.message.sender == pointBinding.message.receiver) = false :=
    decide_eq_false pointWire
  have headSend : action? bindings ⟨head, .send⟩ =
      some ⟨owner, headBinding.message.sender, .send⟩ := by
    simp only [action?, headAt, Option.bind_eq_bind, Option.bind_some, headSelf, Bool.false_eq_true,
      ↓reduceIte, headOwner]
  have pointSend : action? bindings ⟨point, .send⟩ =
      some ⟨owner, pointBinding.message.sender, .send⟩ := by
    simp only [action?, pointAt, Option.bind_eq_bind, Option.bind_some, pointSelf, Bool.false_eq_true,
      ↓reduceIte, pointOwner]
  have headActor : actor? bindings (.accepted head) = some owner := by
    simp only [actor?, headSend, Option.map_some]
  have headAccepted : body.contains bindings (.accepted head) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true headInside, ?_⟩
    simp only [headActor, Option.isSome_some]
  have headCommitted : body.contains bindings (.committed ⟨head, .send⟩) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true headInside, ?_⟩
    simp only [actor?, headSend, Option.map_some, Option.isSome_some]
  have pointAccepted : body.contains bindings (.accepted point) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true pointInside, ?_⟩
    simp only [actor?, pointSend, Option.map_some, Option.isSome_some]
  have firstEdge : hardDepends source nullable bindings (.accepted head)
      (.committed ⟨head, .send⟩) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨rfl, Or.inl rfl⟩, ?_⟩
    exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
  have actorSame : (owner == owner) = true := decide_eq_true rfl
  have secondEdge : hardDepends source nullable bindings (.committed ⟨head, .send⟩)
      (.accepted point) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp only [depends, precedes, headSend, pointSend, actorSame, notSame,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, before]
    · exact Bool.or_eq_true_iff.mpr
        (Or.inr (Bool.and_eq_true_iff.mpr ⟨hard, context⟩))

  have initial := an_actual_owner_point_initializes_an_origin_witness
    (source := source) (nullable := nullable) headActor headAccepted
  have middle := extend_origin_keeps_the_real_original_owner_seed initial firstEdge headCommitted
  exact extend_origin_keeps_the_real_original_owner_seed middle secondEdge pointAccepted

theorem the_join_witness_keeps_its_real_seed_when_extended_to_sender_or_receiver
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner head point : Nat} {side : Side}
    (checked : checkedWitness (joinedWitness body head point) source nullable bindings body owner
      (.accepted point) = true)
    (ordinarySide : side = .send ∨ side = .receive)
    (inside : body.contains bindings (.committed ⟨point, side⟩) = true) :
    checkedWitness (extendOrigin (joinedWitness body head point) (.committed ⟨point, side⟩))
      source nullable bindings body owner (.committed ⟨point, side⟩) = true := by
  apply extend_origin_keeps_the_real_original_owner_seed checked _ inside
  simp [hardDepends, depends, Point.event, ordinarySide]

theorem an_indexed_body_head_is_in_the_unchanged_complete_head_catalogue
    {source : Source} {scope : StaticRoll} {bindings : Rows} {event : Nat} {binding : Binding}
    (present : (event, binding) ∈ bindings)
    (inside : scope.origin ≤ event ∧ event < scope.origin + scope.body.eventCount)
    (head : NullableTerminalTarget.sourceHead source scope.origin event = true) :
    event ∈ NullableControlledReceipt.originalHeads source scope bindings := by
  apply List.mem_map.mpr
  refine ⟨(event, binding), List.mem_filter.mpr ⟨present, ?_⟩, rfl⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simpa [contains] using inside, ?_⟩
  apply List.all_eq_true.mpr
  intro offset member
  cases ordered : source.before (scope.origin + offset) event with
  | false => rfl
  | true =>
      have earlier := source_order_strictly_increases_event ordered
      have bounded : offset ∈ List.range (event - scope.origin) := List.mem_range.mpr (by omega)
      have absent := List.all_eq_true.mp head offset bounded
      simp [ordered] at absent

theorem a_checked_join_constructs_a_rooted_origin_on_every_actual_normalized_path
    {join : Join} {source : Source} {nullable : Address → Bool}
    {actors : Nat → Option (Nat × Nat)} {owner : Nat}
    {normalized : Normalization} {path : NormalizedPath} {body : Body}
    {catalogueScope : StaticRoll}
    (checked : join.check source nullable actors owner = true)
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths)
    (agreement : OriginalActorsAgree normalized actors)
    (pointSelected : join.point.selected path.selections = true)
    (bodyFirst : body.first = catalogueScope.origin)
    (bodyStop : body.stop = catalogueScope.origin + catalogueScope.body.eventCount)
    (sameFirst : catalogueScope.origin = join.roll.origin)
    (containing : join.roll.origin + join.roll.body.eventCount ≤
      catalogueScope.origin + catalogueScope.body.eventCount) :
    ∃ head,
      head ∈ NullableControlledReceipt.originalHeads source catalogueScope path.bindings ∧
      (headCarrier path.bindings owner head).isSome = true ∧
      checkedWitness (joinedWitness body head join.point.event) source nullable
        path.bindings body owner (.accepted join.point.event) = true := by
  have facts : join.facts source nullable actors owner := of_decide_eq_true checked
  rcases facts with
    ⟨_, _, _, bodyBefore, leftNonempty, rightNonempty, immediately, pointStop,
      pointBounded, pointOriginal, pointWire, pointOwner, _, left, right⟩
  obtain ⟨side, headBinding, _, _, headPresent, headMessage⟩ :=
    every_normalized_path_of_a_join_chooses_one_certified_original_head
      checked accepted member pointSelected
  have headFacts : join.headFacts source nullable actors owner side := by
    cases side with | left => exact left | right => exact right
  rcases headFacts with
    ⟨_, headFirst, headStop, headBounded, headWire, headOwner, _, originalHead,
      _, _, _, before, noEscape⟩
  obtain ⟨pointBinding, pointPresent, pointMessage⟩ :=
    a_selected_literal_row_has_a_real_normalized_binding
      accepted member pointOriginal pointSelected
  have unique := normalized_binding_events_are_unique accepted member
  have headAt := ReceiptFrontier.a_unique_selected_binding_is_its_actual_lookup unique headPresent
  have pointAt := ReceiptFrontier.a_unique_selected_binding_is_its_actual_lookup unique pointPresent
  have actualHeadOwner := original_owner_query_is_the_actual_selected_sender
    agreement member headPresent headOwner
  have actualPointOwner := original_owner_query_is_the_actual_selected_sender
    agreement member pointPresent pointOwner
  have headNonself : headBinding.message.sender ≠ headBinding.message.receiver := by
    rw [headMessage]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp headWire).2
  have pointNonself : pointBinding.message.sender ≠ pointBinding.message.receiver := by
    rw [pointMessage]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp pointWire).2
  have headInside : join.roll.origin ≤ (join.head side).event ∧
      (join.head side).event < join.roll.origin + join.roll.body.eventCount := by
    cases side with
    | left =>
        exact ⟨Nat.le_trans bodyBefore headFirst,
          Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_trans headStop rightNonempty) immediately)
            pointStop⟩
    | right =>
        exact ⟨Nat.le_trans bodyBefore (Nat.le_trans (Nat.le_of_lt leftNonempty) headFirst),
          Nat.lt_trans (Nat.lt_of_lt_of_le headStop immediately) pointStop⟩
  have pointInside : join.roll.origin ≤ join.point.event ∧
      join.point.event < join.roll.origin + join.roll.body.eventCount :=
    ⟨Nat.le_trans bodyBefore (Nat.le_trans (Nat.le_of_lt leftNonempty)
      (Nat.le_trans (Nat.le_of_lt rightNonempty) immediately)), pointStop⟩
  have catalogueHeadInside : catalogueScope.origin ≤ (join.head side).event ∧
      (join.head side).event < catalogueScope.origin + catalogueScope.body.eventCount :=
    ⟨by simpa only [sameFirst] using headInside.1,
      Nat.lt_of_lt_of_le headInside.2 containing⟩
  have cataloguePointInside : catalogueScope.origin ≤ join.point.event ∧
      join.point.event < catalogueScope.origin + catalogueScope.body.eventCount :=
    ⟨by simpa only [sameFirst] using pointInside.1,
      Nat.lt_of_lt_of_le pointInside.2 containing⟩

  refine ⟨(join.head side).event,
    an_indexed_body_head_is_in_the_unchanged_complete_head_catalogue
      headPresent catalogueHeadInside (by simpa only [sameFirst] using originalHead), ?_, ?_⟩
  · have located : row? path.bindings (join.head side).event = some headBinding := by
      simp only [row?, headAt, Option.map_some]
    have carrier : headCarrier path.bindings owner (join.head side).event =
        some headBinding.message.sender := by
      simp only [headCarrier, located, Option.bind_eq_bind, Option.bind_some]
      exact if_pos ⟨actualHeadOwner, headNonself⟩
    rw [carrier]
    rfl
  · apply an_actual_owner_head_and_hard_edge_construct_the_original_witness
      headAt pointAt headNonself pointNonself actualHeadOwner actualPointOwner
      (by simpa only [bodyFirst, bodyStop] using catalogueHeadInside)
      (by simpa only [bodyFirst, bodyStop] using cataloguePointInside)
      ⟨headBounded, pointBounded⟩ before noEscape

theorem the_joined_point_cannot_start_a_fresh_invocation_after_real_head_retirement
    {join : Join} {source : Source} {nullable : Address → Bool}
    {actors : Nat → Option (Nat × Nat)} {owner : Nat}
    {normalized : Normalization} {path : NormalizedPath} {body : Body}
    {catalogueScope : StaticRoll}
    {location : EndpointKey → Location} {word : List Point}
    (checked : join.check source nullable actors owner = true)
    (accepted : normalize source = some normalized) (member : path ∈ normalized.paths)
    (agreement : OriginalActorsAgree normalized actors)
    (pointSelected : join.point.selected path.selections = true)
    (bodyFirst : body.first = catalogueScope.origin)
    (bodyStop : body.stop = catalogueScope.origin + catalogueScope.body.eventCount)
    (sameFirst : catalogueScope.origin = join.roll.origin)
    (containing : join.roll.origin + join.roll.body.eventCount ≤
      catalogueScope.origin + catalogueScope.body.eventCount)
    (history : RetiredHistory source nullable path.bindings body owner
      (NullableControlledReceipt.originalHeads source catalogueScope path.bindings) location word)
    (retired : allHeadsRetired path.bindings owner
      (NullableControlledReceipt.originalHeads source catalogueScope path.bindings) location = true) :
    seen word (.accepted join.point.event) = false := by
  obtain ⟨head, originalHead, _, rooted⟩ :=
    a_checked_join_constructs_a_rooted_origin_on_every_actual_normalized_path
      checked accepted member agreement pointSelected bodyFirst bodyStop sameFirst containing
  have unavailable := an_actually_retired_entry_carrier_cannot_supply_a_fresh_seed
    history retired originalHead
  cases observed : seen word (.accepted join.point.event) with
  | false => rfl
  | true =>
      have actualRoot := hard_path_preserves_actual_observation
        (admitted_history_preserves_exact_required_body_edges
          (retired_history_keeps_the_original_hard_body_order history))
        (Bool.and_eq_true_iff.mp rooted).2 observed
      simp [joinedWitness, unavailable] at actualRoot

/- Candidate discovery has no authority of its own. The runtime enumerates
indexed Route ancestors at each boundary, then skips only the sibling cut of
the fixed point. Every successful candidate still passes the same source
certificate; a malformed or non-decreasing cut terminates. The lists here are
proof-only witnesses for the allocation-free iterator. -/
def search (source : Source) (nullable : Address → Bool)
    (actors : Nat → Option (Nat × Nat)) (owner first point : Nat)
    (candidates : Nat → List Join) (predecessorCut : Nat → Nat → Option Nat) :
    Nat → Nat → Option Join
  | 0, _ => none
  | fuel + 1, boundary =>
      if first < boundary then
        match (candidates boundary).find? (fun join =>
          join.check source nullable actors owner && decide (join.route.stop = boundary)) with
        | some join => some join
        | none => match predecessorCut (boundary - 1) point with
          | none => none
          | some cut => if first ≤ cut ∧ cut < boundary then
              search source nullable actors owner first point candidates predecessorCut fuel cut
            else none
      else none

theorem every_successful_indexed_boundary_search_retains_the_full_source_certificate
    {source : Source} {nullable : Address → Bool} {actors : Nat → Option (Nat × Nat)}
    {owner first point fuel boundary : Nat} {candidates : Nat → List Join}
    {predecessorCut : Nat → Nat → Option Nat} {join : Join}
    (found : search source nullable actors owner first point candidates predecessorCut
      fuel boundary = some join) : join.check source nullable actors owner = true := by
  induction fuel generalizing boundary with
  | zero => simp [search] at found
  | succ fuel ih =>
      by_cases inside : first < boundary
      · simp only [search, inside, ↓reduceIte] at found
        cases selected : (candidates boundary).find? (fun item =>
            item.check source nullable actors owner && decide (item.route.stop = boundary)) with
        | some result =>
            have same : result = join := by simpa [selected] using found
            subst result
            have tested : (join.check source nullable actors owner &&
                decide (join.route.stop = boundary)) = true :=
              List.find?_some (p := fun item : Join =>
                item.check source nullable actors owner && decide (item.route.stop = boundary)) selected
            exact (Bool.and_eq_true_iff.mp tested).1
        | none =>
            simp only [selected] at found
            cases cutAt : predecessorCut (boundary - 1) point with
            | none => simp [cutAt] at found
            | some cut =>
                simp only [cutAt] at found
                by_cases decreases : first ≤ cut ∧ cut < boundary
                · exact ih (by simpa [decreases] using found)
                · simp [decreases] at found
      · simp [search, inside] at found

theorem each_indexed_retry_strictly_decreases_the_remaining_source_bound
    {first boundary cut : Nat} (checked : first ≤ cut ∧ cut < boundary) :
    cut - first < boundary - first := by omega

theorem a_zero_boundary_cannot_underflow_the_previous_source_row
    (source : Source) (nullable : Address → Bool) (actors : Nat → Option (Nat × Nat))
    (owner first point fuel : Nat) (candidates : Nat → List Join)
    (predecessorCut : Nat → Nat → Option Nat) :
    search source nullable actors owner first point candidates predecessorCut fuel 0 = none := by
  cases fuel <;> simp [search]

def validRawJoinBounds (first bodyStop atoms start split stop boundary point : Nat) : Bool :=
  decide (first ≤ start ∧ start < split ∧ split < stop ∧ stop = boundary ∧
    boundary ≤ point ∧ point < bodyStop ∧ bodyStop ≤ atoms)

theorem exit_only_and_empty_raw_routes_do_not_enter_the_new_head_search
    (first bodyStop atoms start split stop boundary point : Nat)
    (invalid : split ≤ start ∨ stop ≤ split) :
    validRawJoinBounds first bodyStop atoms start split stop boundary point = false := by
  apply decide_eq_false
  intro facts
  rcases invalid with invalid | invalid <;> omega

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def message (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩

def exampleGate (leftOwner rightOwner : Nat) : Source :=
  .route (some 7) (.send (message leftOwner 2 40)) (.send (message rightOwner 2 41))
def exampleBody (leftOwner rightOwner : Nat) : Source :=
  .seq (exampleGate leftOwner rightOwner)
    (.route none (.send (message 1 3 42)) (.send (message 1 3 43)))
def exampleSource (leftOwner rightOwner : Nat) : Source :=
  .roll (exampleBody leftOwner rightOwner)
def exampleActors (leftOwner rightOwner event : Nat) : Option (Nat × Nat) :=
  if event = 0 then some (leftOwner, 2)
  else if event = 1 then some (rightOwner, 2) else some (1, 3)
def literalAt (source : Source) (event : Nat) : LiteralRow :=
  ((literalRows source 0 []).find? fun row => row.event == event).getD
    ⟨source.eventCount, message 255 254 0, []⟩
def exampleJoin (leftOwner rightOwner point : Nat) : Join :=
  { route := ⟨[0, 2], 0, some 7, .send (message leftOwner 2 40),
      .send (message rightOwner 2 41)⟩
    roll := ⟨[], exampleBody leftOwner rightOwner, 0⟩
    point := literalAt (exampleSource leftOwner rightOwner) point
    leftHead := literalAt (exampleSource leftOwner rightOwner) 0
    rightHead := literalAt (exampleSource leftOwner rightOwner) 1 }

theorem both_success_and_refusal_continuations_have_both_original_owner_roots :
    (exampleSource 1 1 |> normalize).isSome = true ∧
    (exampleJoin 1 1 2).check (exampleSource 1 1) (fun _ => true) (exampleActors 1 1) 1 = true ∧
    (exampleJoin 1 1 3).check (exampleSource 1 1) (fun _ => true) (exampleActors 1 1) 1 = true := by
  decide

theorem a_real_foreign_opposite_head_is_not_replaced_by_the_current_owner_arm :
    (exampleSource 1 4 |> normalize).isSome = true ∧
    (exampleJoin 1 4 2).check (exampleSource 1 4) (fun _ => true) (exampleActors 1 4) 1 = false ∧
    (exampleJoin 1 4 3).check (exampleSource 1 4) (fun _ => true) (exampleActors 1 4) 1 = false := by
  decide

theorem an_unknown_literal_suffix_actor_never_gets_a_join_origin :
    (exampleJoin 1 1 2).check (exampleSource 1 1) (fun _ => true)
      (fun event => if event < 2 then exampleActors 1 1 event else none) 1 = false := by
  decide

/- Structural reference for the unchanged source-index sibling cut. Seq has
no separating binary row; Route/Par return their left-arm start when their
two arms separate the pair. The actual image follows checked parent links to
that same common binary node. No cut value is needed for witness soundness:
the generic search theorem above checks the complete candidate independently. -/
def siblingCutReference : Source → Nat → Nat → Option Nat
  | .send _, _, _ => none
  | .seq left right, before, after =>
      if before < left.eventCount ∧ after < left.eventCount then
        siblingCutReference left before after
      else if left.eventCount ≤ before ∧ left.eventCount ≤ after then
        (siblingCutReference right (before - left.eventCount) (after - left.eventCount)).map
          (left.eventCount + ·)
      else none
  | .par left right, before, after | .route _ left right, before, after =>
      if before < left.eventCount ∧ after < left.eventCount then
        siblingCutReference left before after
      else if left.eventCount ≤ before ∧ left.eventCount ≤ after then
        (siblingCutReference right (before - left.eventCount) (after - left.eventCount)).map
          (left.eventCount + ·)
      else if before < left.eventCount ∧ left.eventCount ≤ after then some 0 else none
  | .roll body, before, after => siblingCutReference body before after

def sourceSiblingCut (source : Source) (before after : Nat) : Option Nat :=
  if before < after ∧ after < source.eventCount then
    siblingCutReference source before after else some after

theorem the_refusal_cut_is_derived_from_its_actual_source_sibling :
    (exampleSource 1 1).before 2 3 = false ∧
    sourceSiblingCut (exampleSource 1 1) 2 3 = some 2 ∧
    (exampleSource 1 1).before 1 3 = true ∧
    sourceSiblingCut (exampleSource 1 1) 1 3 = none := by decide

theorem skipping_the_opposite_outcome_arm_finds_the_same_preceding_head_join :
    search (exampleSource 1 1) (fun _ => true) (exampleActors 1 1) 1 0 3
      (fun boundary => if boundary = 2 then [exampleJoin 1 1 3] else [])
      (sourceSiblingCut (exampleSource 1 1))
      3 3 = some (exampleJoin 1 1 3) := by decide

def hiddenHeadBody : Source :=
  .seq (.route (some 7)
    (.route (some 8) (.send (message 1 2 40)) (.send (message 4 2 41)))
    (.send (message 1 2 42))) (.send (message 1 3 43))
def hiddenHeadSource : Source := .roll hiddenHeadBody
def hiddenHeadJoin : Join :=
  { route := ⟨[0, 2], 0, some 7,
      .route (some 8) (.send (message 1 2 40)) (.send (message 4 2 41)),
      .send (message 1 2 42)⟩
    roll := ⟨[], hiddenHeadBody, 0⟩
    point := literalAt hiddenHeadSource 3
    leftHead := literalAt hiddenHeadSource 0
    rightHead := literalAt hiddenHeadSource 2 }

theorem a_head_hidden_in_a_smaller_source_choice_is_not_mandatory_for_its_arm :
    (normalize hiddenHeadSource).isSome = true ∧
    hiddenHeadJoin.check hiddenHeadSource (fun _ => true) (fun _ => some (1, 2)) 1 = false := by
  decide

def omissibleHeadBody : Source :=
  .seq (.route (some 7) (.roll (.send (message 1 2 40)))
    (.send (message 1 2 41))) (.send (message 1 3 42))
def omissibleHeadSource : Source := .roll omissibleHeadBody
def omissibleHeadJoin : Join :=
  { route := ⟨[0, 2], 0, some 7, .roll (.send (message 1 2 40)), .send (message 1 2 41)⟩
    roll := ⟨[], omissibleHeadBody, 0⟩
    point := literalAt omissibleHeadSource 2
    leftHead := literalAt omissibleHeadSource 0
    rightHead := literalAt omissibleHeadSource 1 }

theorem a_nested_nullable_head_cannot_supply_a_root_after_its_omissible_prefix :
    sameNullableContext omissibleHeadSource (fun _ => true) 0 2 = false ∧
    omissibleHeadJoin.check omissibleHeadSource (fun _ => true)
      (fun _ => some (1, 2)) 1 = false := by decide

end Hibana.NullableTerminalJoin
