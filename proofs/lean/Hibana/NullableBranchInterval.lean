import Hibana.NullableEntryInterval

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Hibana.NullableBranchInterval
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullableExpansionBinding NullableEntryInterval

/- This is a separate, deliberately restricted certificate for a real source
route arm inside one Roll. It does not weaken Interval.check, nor claim that
an arm head dominates the whole surrounding Roll. The complete original
source is used below; there is no current-choice filter or supplied head list.

The static certificate and the actual normalized-expansion certificate are
separate. The latter binds actual physical actors, occurrences and receipts.
The final reset lemmas use real Roll/Route reset operations and prove that
the two bits are cleared or retained together, including retained children.
-/

structure OriginalRoute where
  site : Address
  origin : Nat
  resolver : Option Nat
  left : Source
  right : Source
  deriving Repr, DecidableEq

def sourceRoutes : Source → Address → Nat → List OriginalRoute
  | .send _, _, _ => []
  | .seq left right, site, first | .par left right, site, first =>
      sourceRoutes left (0 :: site) first ++
        sourceRoutes right (1 :: site) (first + left.eventCount)
  | .route resolver left right, site, first =>
      ⟨site, first, resolver, left, right⟩ ::
        (sourceRoutes left (0 :: site) first ++
          sourceRoutes right (1 :: site) (first + left.eventCount))
  | .roll body, site, first => sourceRoutes body (2 :: site) first

def OriginalRoute.split (route : OriginalRoute) : Nat :=
  route.origin + route.left.eventCount

def OriginalRoute.stop (route : OriginalRoute) : Nat :=
  route.split + route.right.eventCount

def OriginalRoute.armAt (route : OriginalRoute) (event : Nat) : Option RouteArm :=
  if route.origin ≤ event ∧ event < route.split then some .left
  else if route.split ≤ event ∧ event < route.stop then some .right else none

structure OriginalArm where
  route : OriginalRoute
  side : RouteArm
  deriving Repr, DecidableEq

def OriginalArm.first (arm : OriginalArm) : Nat :=
  match arm.side with | .left => arm.route.origin | .right => arm.route.split

def OriginalArm.stop (arm : OriginalArm) : Nat :=
  match arm.side with | .left => arm.route.split | .right => arm.route.stop

def OriginalArm.contains (arm : OriginalArm) (event : Nat) : Bool :=
  decide (arm.first ≤ event ∧ event < arm.stop)

def rollContains (roll : StaticRoll) (event : Nat) : Bool :=
  decide (roll.origin ≤ event ∧ event < roll.origin + roll.body.eventCount)

def innermostRoll (source : Source) (event : Nat) : Option StaticRoll :=
  ((sourceRolls source [] 0).filter fun roll => rollContains roll event).getLast?

/-- Every immutable route requirement of `after` must already occur at
`before`. This is the source-context implication used by the recognizer. -/
def requiredContext (source : Source) (before after : Nat) : Bool :=
  (sourceRoutes source [] 0).all fun route =>
    match route.armAt after with
    | none => true
    | some side => decide (route.armAt before = some side)

def compatible (source : Source) (first second : Nat) : Bool :=
  (sourceRoutes source [] 0).all fun route =>
    match route.armAt first, route.armAt second with
    | some leftArm, some rightArm => decide (leftArm = rightArm)
    | _, _ => true

def sourceHead (source : Source) (arm : OriginalArm) (event : Nat) : Bool :=
  arm.contains event && (List.range source.eventCount).all fun previous =>
    if arm.contains previous && decide (previous < event)
    then !source.before previous event else true

structure ArmInterval where
  arm : OriginalArm
  roll : StaticRoll
  transfer : ReturnCut
  deriving Repr, DecidableEq

/-- The head family is computed over the full original source. Opposite
arms are excluded only by immutable source incompatibility with D. -/
def ArmInterval.heads (certificate : ArmInterval) (source : Source) : List Nat :=
  (List.range source.eventCount).filter fun head =>
    decide (head < certificate.transfer.departure) &&
      sourceHead source certificate.arm head &&
      compatible source head certificate.transfer.departure

def ArmInterval.transfers (certificate : ArmInterval) (source : Source) : List Nat :=
  ((source.messageEntries 0).filter fun row =>
    certificate.arm.contains row.1 &&
      compatible source row.1 certificate.transfer.departure &&
      decide (row.2.payload = .endpoint certificate.transfer.resource)).map Prod.fst

def sourceMessage (source : Source) (event : Nat) : Option Message :=
  ((source.messageEntries 0).find? fun row => row.1 == event).map Prod.snd

def wire (message : Message) : Bool :=
  match message.payload with | .wire _ => true | .endpoint _ => false

def ArmInterval.headFacts (certificate : ArmInterval) (source : Source)
    (actors : Nat → Option (Nat × Nat)) (head : Nat) : Prop :=
  (sourceMessage source head).any (fun message =>
    wire message && decide (message.sender ≠ message.receiver)) = true ∧
  (actors head).any (fun pair => decide (pair.1 = certificate.transfer.owner)) = true ∧
  innermostRoll source head = some certificate.roll ∧
  requiredContext source head certificate.transfer.departure = true ∧
  requiredContext source head certificate.transfer.returned = true ∧
  requiredContext source certificate.transfer.departure head = true ∧
  requiredContext source certificate.transfer.returned head = true ∧
  (∀ event ∈ List.range source.eventCount,
    certificate.arm.contains event = true →
    compatible source event certificate.transfer.departure = true →
    compatible source event head = true → event ≠ head → source.before head event = true)

def ArmInterval.facts (certificate : ArmInterval) (source : Source)
    (actors : Nat → Option (Nat × Nat)) : Prop :=
  certificate.arm.route ∈ sourceRoutes source [] 0 ∧
  certificate.roll ∈ sourceRolls source [] 0 ∧
  (2 :: certificate.roll.site).IsSuffix certificate.arm.route.site ∧
  certificate.roll.origin ≤ certificate.arm.first ∧
  certificate.arm.stop ≤ certificate.roll.origin + certificate.roll.body.eventCount ∧
  certificate.arm.contains certificate.transfer.departure = true ∧
  certificate.arm.contains certificate.transfer.returned = true ∧
  innermostRoll source certificate.transfer.departure = some certificate.roll ∧
  innermostRoll source certificate.transfer.returned = some certificate.roll ∧
  certificate.transfer.owner ≠ certificate.transfer.borrower ∧
  actors certificate.transfer.departure =
    some (certificate.transfer.owner, certificate.transfer.borrower) ∧
  actors certificate.transfer.returned =
    some (certificate.transfer.borrower, certificate.transfer.owner) ∧
  certificate.transfer.departure < certificate.transfer.returned ∧
  source.before certificate.transfer.departure certificate.transfer.returned = true ∧
  requiredContext source certificate.transfer.departure certificate.transfer.returned = true ∧
  certificate.transfers source = [certificate.transfer.departure, certificate.transfer.returned] ∧
  certificate.heads source ≠ [] ∧
  ∀ head ∈ certificate.heads source, certificate.headFacts source actors head

instance (certificate : ArmInterval) (source : Source)
    (actors : Nat → Option (Nat × Nat)) (head : Nat) :
    Decidable (certificate.headFacts source actors head) := by
  unfold ArmInterval.headFacts
  infer_instance

instance (certificate : ArmInterval) (source : Source)
    (actors : Nat → Option (Nat × Nat)) :
    Decidable (certificate.facts source actors) := by
  unfold ArmInterval.facts
  infer_instance

def ArmInterval.check (certificate : ArmInterval) (source : Source)
    (actors : Nat → Option (Nat × Nat)) : Bool := decide (certificate.facts source actors)

theorem checked_source_arm_certificate_has_all_its_original_obligations
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    (checked : certificate.check source actors = true) : certificate.facts source actors :=
  of_decide_eq_true checked

/- The source actor lookup is deliberately an input at this static boundary.
It must be the original normalized source lookup, not an unconstrained owner
table. Actual return/restoration theorems below additionally require the
existing checked IndexedPath and its exact normalized bindings. -/

theorem a_certificate_is_a_genuine_original_route_arm
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    (checked : certificate.facts source actors) :
    certificate.arm.route ∈ sourceRoutes source [] 0 ∧
    certificate.roll ∈ sourceRolls source [] 0 ∧
    (2 :: certificate.roll.site).IsSuffix certificate.arm.route.site ∧
    certificate.roll.origin ≤ certificate.arm.first ∧
    certificate.arm.stop ≤ certificate.roll.origin + certificate.roll.body.eventCount :=
  ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2.1, checked.2.2.2.2.1⟩

theorem a_certificate_has_exactly_two_original_compatible_R_transfers
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    (checked : certificate.facts source actors) :
    certificate.transfers source = [certificate.transfer.departure, certificate.transfer.returned] :=
  checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem every_original_eligible_head_is_checked
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    (checked : certificate.facts source actors) {head : Nat}
    (bounded : head ∈ List.range source.eventCount)
    (earlier : head < certificate.transfer.departure)
    (originalHead : sourceHead source certificate.arm head = true)
    (samePath : compatible source head certificate.transfer.departure = true) :
    certificate.headFacts source actors head := by
  have member : head ∈ certificate.heads source := by
    simp only [ArmInterval.heads, List.mem_filter]
    exact ⟨bounded, by simp [earlier, originalHead, samePath]⟩
  exact checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 head member

theorem mutual_literal_contexts_are_identical_at_each_original_route
    {source : Source} {first second : Nat}
    (forward : requiredContext source first second = true)
    (backward : requiredContext source second first = true)
    {route : OriginalRoute} (present : route ∈ sourceRoutes source [] 0) :
    route.armAt first = route.armAt second := by
  have left := List.all_eq_true.mp forward route present
  have right := List.all_eq_true.mp backward route present
  cases a : route.armAt first <;> cases b : route.armAt second <;>
    simp_all

theorem every_checked_head_and_return_have_the_same_route_reset_domain
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    {head : Nat} (checked : certificate.headFacts source actors head)
    {route : OriginalRoute} (present : route ∈ sourceRoutes source [] 0) :
    route.armAt head = route.armAt certificate.transfer.returned :=
  mutual_literal_contexts_are_identical_at_each_original_route
    checked.2.2.2.2.1 checked.2.2.2.2.2.2.1 present

theorem every_checked_head_dominates_its_compatible_arm_only
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    {head : Nat} (checked : certificate.headFacts source actors head)
    {event : Nat} (bounded : event ∈ List.range source.eventCount)
    (inside : certificate.arm.contains event = true)
    (withDeparture : compatible source event certificate.transfer.departure = true)
    (withHead : compatible source event head = true) (different : event ≠ head) :
    source.before head event = true :=
  checked.2.2.2.2.2.2.2 event bounded inside withDeparture withHead different

structure ActualArmInterval where
  original : ArmInterval
  originalHead : Nat
  interval : Interval
  deriving Repr, DecidableEq

def ActualArmInterval.check (certificate : ActualArmInterval) (source : Source)
    (choices : Choices) (tree : Padded) (bindings : Rows) : Bool :=
  certificate.interval.transfer.check tree.layout bindings &&
  decide (certificate.originalHead ∈ certificate.original.heads source ∧
    certificate.interval.transfer.owner = certificate.original.transfer.owner ∧
    certificate.interval.transfer.borrower = certificate.original.transfer.borrower ∧
    certificate.interval.transfer.resource = certificate.original.transfer.resource ∧
    certificate.interval.visit.scope.site = certificate.original.roll.site) &&
  match row? bindings certificate.interval.head,
      occurrenceAt choices tree certificate.interval.head,
      occurrenceAt choices tree certificate.interval.transfer.departure,
      occurrenceAt choices tree certificate.interval.transfer.returned with
  | some head, some h, some d, some u =>
      decide (certificate.interval.headFacts tree.layout head ∧
        h.origin = certificate.originalHead ∧
        d.origin = certificate.original.transfer.departure ∧
        u.origin = certificate.original.transfer.returned) &&
        (directVisit certificate.interval.visit h &&
          (directVisit certificate.interval.visit d && directVisit certificate.interval.visit u))
  | _, _, _, _ => false

theorem an_actual_arm_certificate_keeps_the_checked_same_resource_return
    {certificate : ActualArmInterval} {source : Source} {choices : Choices}
    {tree : Padded} {bindings : Rows}
    (checked : certificate.check source choices tree bindings = true) :
    certificate.interval.transfer.check tree.layout bindings = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

theorem an_actual_arm_certificate_has_exact_direct_occurrences
    {certificate : ActualArmInterval} {source : Source} {choices : Choices}
    {tree : Padded} {bindings : Rows}
    (checked : certificate.check source choices tree bindings = true) :
    ∃ h d u,
      occurrenceAt choices tree certificate.interval.head = some h ∧
      occurrenceAt choices tree certificate.interval.transfer.departure = some d ∧
      occurrenceAt choices tree certificate.interval.transfer.returned = some u ∧
      h.origin = certificate.originalHead ∧
      d.origin = certificate.original.transfer.departure ∧
      u.origin = certificate.original.transfer.returned ∧
      directVisit certificate.interval.visit h = true ∧
      directVisit certificate.interval.visit d = true ∧
      directVisit certificate.interval.visit u = true := by
  have tail := (Bool.and_eq_true_iff.mp checked).2
  cases headAt : row? bindings certificate.interval.head with
  | none => simp [headAt] at tail
  | some head =>
    cases hAt : occurrenceAt choices tree certificate.interval.head with
    | none => simp [headAt, hAt] at tail
    | some h =>
      cases dAt : occurrenceAt choices tree certificate.interval.transfer.departure with
      | none => simp [headAt, hAt, dAt] at tail
      | some d =>
        cases uAt : occurrenceAt choices tree certificate.interval.transfer.returned with
        | none => simp [headAt, hAt, dAt, uAt] at tail
        | some u =>
          simp only [headAt, hAt, dAt, uAt, Bool.and_eq_true_iff] at tail
          have exactOrigins := of_decide_eq_true tail.1
          exact ⟨h, d, u, rfl, rfl, rfl, exactOrigins.2.1, exactOrigins.2.2.1,
            exactOrigins.2.2.2, tail.2.1, tail.2.2.1, tail.2.2.2⟩

theorem a_checked_expansion_binds_the_arm_to_a_real_normalized_visit
    {nullable : Address → Bool} {source : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable source choices tree) {certificate : ActualArmInterval}
    (checked : certificate.check source choices tree indexed.bindings = true) :
    certificate.interval.visit ∈ selectedVisitKeys choices tree ∧
    indexed.bindings.map Prod.snd = indexed.path.bindings.map Prod.snd := by
  obtain ⟨h, _, _, located, _, _, _, _, _, direct, _, _⟩ :=
    an_actual_arm_certificate_has_exact_direct_occurrences checked
  have member := a_located_occurrence_has_its_exact_selected_slot located
  have domain : visitDomain certificate.interval.visit choices tree certificate.interval.head :=
    ⟨h, member, (Bool.and_eq_true_iff.mp direct).1⟩
  exact ⟨certified_visit_domain_binds_a_real_selected_invocation indexed.certificate
    certificate.interval.visit certificate.interval.head domain,
    indexed_path_preserves_normalized_physical_actors_and_payloads indexed⟩

theorem the_actual_arm_return_restores_the_same_affine_endpoint
    {certificate : ActualArmInterval} {source : Source} {choices : Choices}
    {tree : Padded} {bindings : Rows}
    (checked : certificate.check source choices tree bindings = true) :
    receiveTransfer bindings certificate.interval.transfer.resource
      certificate.interval.transfer.returned
      (.inFlight certificate.interval.transfer.returned certificate.interval.transfer.borrower
        certificate.interval.transfer.owner) = some (.held certificate.interval.transfer.owner) :=
  (a_checked_excursion_moves_and_restores_the_actual_value
    (an_actual_arm_certificate_keeps_the_checked_same_resource_return checked)).2.2.2

/-- Both independent checks are required: the immutable original arm/head
catalogue and the actual ownership-normalized expansion. This result does
not replace either by an arbitrary supplied binding or current choice. -/
theorem checked_source_and_actual_interval_certificates_compose
    {nullable : Address → Bool} {source : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable source choices tree) {certificate : ActualArmInterval}
    {actors : Nat → Option (Nat × Nat)}
    (staticChecked : certificate.original.check source actors = true)
    (actualChecked : certificate.check source choices tree indexed.bindings = true) :
    certificate.original.facts source actors ∧
    certificate.original.arm.route ∈ sourceRoutes source [] 0 ∧
    certificate.interval.visit ∈ selectedVisitKeys choices tree ∧
    indexed.bindings.map Prod.snd = indexed.path.bindings.map Prod.snd ∧
    certificate.interval.transfer.check tree.layout indexed.bindings = true ∧
    receiveTransfer indexed.bindings certificate.interval.transfer.resource
      certificate.interval.transfer.returned
      (.inFlight certificate.interval.transfer.returned certificate.interval.transfer.borrower
        certificate.interval.transfer.owner) = some (.held certificate.interval.transfer.owner) := by
  have original := checked_source_arm_certificate_has_all_its_original_obligations staticChecked
  have normalized := a_checked_expansion_binds_the_arm_to_a_real_normalized_visit indexed actualChecked
  exact ⟨original, original.1, normalized.1, normalized.2,
    an_actual_arm_certificate_keeps_the_checked_same_resource_return actualChecked,
    the_actual_arm_return_restores_the_same_affine_endpoint actualChecked⟩

theorem an_accepted_arm_head_excludes_body_entry_until_its_actual_return
    {certificate : ActualArmInterval} {word : List Point}
    (head : seen word (.accepted certificate.interval.head) = true)
    (notReturned : seen word
      (.committed ⟨certificate.interval.transfer.returned, .receive⟩) = false) :
    active certificate.interval word = true ∧
    admitsBody certificate.interval word .freshEntry = false ∧
    admitsBody certificate.interval word .outgoingCarrier = false ∧
    admitsBody certificate.interval word .independentSuffix = true :=
  a_real_head_excludes_fresh_or_outgoing_R_use_before_its_return head notReturned

theorem the_existing_zero_cut_and_arm_exclusion_compose
    {source : Source} {bindings : Rows} {body : Body} {owner : Nat}
    {resource : EndpointKey} {witnesses : List (Nat × Witness)} {before : List Point}
    {certificate : ActualArmInterval}
    (history : History source bindings body before)
    (cut : zeroOrDrained source bindings body owner resource witnesses
      (replay before).observe = true)
    (notReturned : seen (.accepted certificate.interval.head :: before)
      (.committed ⟨certificate.interval.transfer.returned, .receive⟩) = false) :
    (∀ row ∈ bindings, originalBodyDomain body row.1 = true →
      row.2.message.receiver = resource → seen before (.accepted row.1) = true →
      seen before (receivePoint row) = true) ∧
    admitsBody certificate.interval (.accepted certificate.interval.head :: before) .freshEntry = false ∧
    admitsBody certificate.interval (.accepted certificate.interval.head :: before) .outgoingCarrier = false ∧
    admitsBody certificate.interval (.accepted certificate.interval.head :: before) .independentSuffix = true :=
  the_head_cut_drains_prior_inputs_and_excludes_new_R_calls history cut notReturned

/- Reset correspondence. A direct occurrence has the exact innermost visit
stamp followed by the same outer context. This proves equal credited-child
searches for H/U, even when an outer Roll retains their entire common child.
It does NOT assert that a reset happened just because a Roll exists. -/

theorem same_direct_visit_has_the_same_complete_roll_context
    {visit : VisitKey} {head returned : Occurrence}
    (h : directVisit visit head = true) (u : directVisit visit returned = true) :
    head.identity.enclosing = returned.identity.enclosing := by
  have hContext := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have uContext := of_decide_eq_true (Bool.and_eq_true_iff.mp u).2
  exact hContext.trans uContext.symm

def strictChildren (parent : Address) (context : List Stamp) : List Stamp :=
  context.takeWhile fun stamp => decide (stamp.site ≠ parent)

def creditedChild (parent : Address) (context : List Stamp) (credits : Stamp → Bool) : Option Stamp :=
  ((strictChildren parent context).filter credits).getLast?

def preservedChild (parent : Address) (context : List Stamp) (credits : Stamp → Bool)
    (entry : Option Nat) (containsEntry parallelEntry : Stamp → Nat → Bool) : Option Stamp := do
  let actualEntry ← entry
  let child ← creditedChild parent context credits
  if containsEntry child actualEntry then none
  else if parallelEntry child actualEntry then some child else none

def rollClears (parent : Address) (context : List Stamp) (credits : Stamp → Bool)
    (entry : Option Nat) (containsEntry parallelEntry : Stamp → Nat → Bool) : Bool :=
  context.any (fun stamp => decide (stamp.site = parent)) &&
    (preservedChild parent context credits entry containsEntry parallelEntry).isNone

theorem the_direct_roll_has_no_strictly_inner_return_child
    (visit : VisitKey) (outer : List Stamp) :
    strictChildren visit.scope.site (⟨visit.scope.site, visit.ordinal⟩ :: outer) = [] := by
  simp [strictChildren]

theorem a_route_style_reset_never_preserves_a_child
    (parent : Address) (context : List Stamp) (credits : Stamp → Bool)
    (containsEntry parallelEntry : Stamp → Nat → Bool) :
    preservedChild parent context credits none containsEntry parallelEntry = none := by
  simp [preservedChild]

theorem a_credited_child_is_an_actual_enclosing_roll
    {parent : Address} {context : List Stamp} {credits : Stamp → Bool} {child : Stamp}
    (found : creditedChild parent context credits = some child) : child ∈ context := by
  have filtered := List.mem_of_getLast? found
  have inner := (List.mem_filter.mp filtered).1
  exact List.takeWhile_subset (fun stamp : Stamp => decide (stamp.site ≠ parent)) inner

/-- At a real entry H, every Roll in H's source ancestry contains H. Thus a
reset whose entry is H cannot retain any credited child containing H. The
premise concerns immutable source containment, not a cleared return bit. -/
theorem a_reset_at_the_head_cannot_preserve_its_own_enclosing_child
    (parent : Address) (context : List Stamp) (credits : Stamp → Bool)
    (entry : Nat) (containsEntry parallelEntry : Stamp → Nat → Bool)
    (entryInside : ∀ child ∈ context, containsEntry child entry = true) :
    preservedChild parent context credits (some entry) containsEntry parallelEntry = none := by
  cases found : creditedChild parent context credits with
  | none => simp [preservedChild, found]
  | some child =>
      have contained := entryInside child (a_credited_child_is_an_actual_enclosing_roll found)
      simp [preservedChild, found, contained]

theorem a_real_enclosing_roll_reset_clears_its_own_head
    (parent : Address) (context : List Stamp) (credits : Stamp → Bool)
    (entry : Nat) (containsEntry parallelEntry : Stamp → Nat → Bool)
    (inside : context.any (fun stamp => decide (stamp.site = parent)) = true)
    (entryInside : ∀ child ∈ context, containsEntry child entry = true) :
    rollClears parent context credits (some entry) containsEntry parallelEntry = true := by
  have noChild := a_reset_at_the_head_cannot_preserve_its_own_enclosing_child
    parent context credits entry containsEntry parallelEntry entryInside
  simp [rollClears, inside, noChild]

theorem a_roll_reset_clears_or_retains_direct_head_and_return_together
    {visit : VisitKey} {head returned : Occurrence}
    (h : directVisit visit head = true) (u : directVisit visit returned = true)
    (parent : Address) (credits : Stamp → Bool) (entry : Option Nat)
    (containsEntry parallelEntry : Stamp → Nat → Bool) :
    rollClears parent head.identity.enclosing credits entry containsEntry parallelEntry =
      rollClears parent returned.identity.enclosing credits entry containsEntry parallelEntry := by
  rw [same_direct_visit_has_the_same_complete_roll_context h u]

def routeClears (route : OriginalRoute) (event : Nat) : Bool := (route.armAt event).isSome

theorem an_original_route_reset_clears_or_retains_checked_head_and_return_together
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    {head : Nat} (checked : certificate.headFacts source actors head)
    {route : OriginalRoute} (present : route ∈ sourceRoutes source [] 0) :
    routeClears route head = routeClears route certificate.transfer.returned := by
  unfold routeClears
  rw [every_checked_head_and_return_have_the_same_route_reset_domain checked present]

structure Bits where
  pendingHead : Bool
  headDone : Bool
  returnDone : Bool
  deriving Repr, DecidableEq

def Bits.initial : Bits := ⟨false, false, false⟩

/-- This is the priority of the actual kernel: accepted-but-unpublished H is
tested before the return bit, which may still refer to the preceding visit. -/
def Bits.active (bits : Bits) : Bool :=
  bits.pendingHead || (bits.headDone && !bits.returnDone)

def Bits.coherent (bits : Bits) : Prop := bits.returnDone = true → bits.headDone = true

def Bits.reset (bits : Bits) (clearHead clearReturn : Bool) : Bits :=
  ⟨bits.pendingHead, (if clearHead then false else bits.headDone),
    (if clearReturn then false else bits.returnDone)⟩

inductive Progress : Bits → Bits → Prop where
  | accepted (bits : Bits) : Progress bits { bits with pendingHead := true }
  | headPublished (bits : Bits) (fresh : bits.headDone = false) :
      Progress bits { bits with pendingHead := false, headDone := true }
  | actualReturnReceived (bits : Bits) (headPublished : bits.headDone = true) :
      Progress bits { bits with returnDone := true }
  | reset (bits : Bits) (headClear returnClear : Bool) (coupled : headClear = returnClear) :
      Progress bits (bits.reset headClear returnClear)

theorem actual_pending_acceptance_has_priority_over_any_old_return_bit
    (bits : Bits) (pending : bits.pendingHead = true) : bits.active = true := by
  simp [Bits.active, pending]

theorem paired_reset_preserves_the_return_implies_head_invariant
    {bits : Bits} (coherent : bits.coherent) {headClear returnClear : Bool}
    (coupled : headClear = returnClear) : (bits.reset headClear returnClear).coherent := by
  subst returnClear
  cases headClear <;> simp_all [Bits.reset, Bits.coherent]

theorem every_actual_progress_step_preserves_return_head_coherence
    {before after : Bits} (step : Progress before after) (coherent : before.coherent) :
    after.coherent := by
  cases step with
  | accepted => exact coherent
  | headPublished => simp [Bits.coherent]
  | actualReturnReceived published => simpa [Bits.coherent] using published
  | reset headClear returnClear coupled =>
      exact paired_reset_preserves_the_return_implies_head_invariant coherent coupled

inductive Reachable : Bits → Prop where
  | initial : Reachable Bits.initial
  | next {before after : Bits} (reachable : Reachable before) (step : Progress before after) :
      Reachable after

theorem every_reachable_cut_has_return_head_coherence
    {bits : Bits} (reachable : Reachable bits) : bits.coherent := by
  induction reachable with
  | initial => simp [Bits.coherent, Bits.initial]
  | next before step ih => exact every_actual_progress_step_preserves_return_head_coherence step ih

theorem a_fresh_head_cannot_publish_while_retaining_an_old_return
    {bits : Bits} (reachable : Reachable bits) (fresh : bits.headDone = false) :
    bits.returnDone = false ∧ ({ bits with pendingHead := false, headDone := true } : Bits).active = true := by
  have coherent := every_reachable_cut_has_return_head_coherence reachable
  have absent : bits.returnDone = false := by
    cases returned : bits.returnDone with
    | false => rfl
    | true => have := coherent returned; simp_all
  exact ⟨absent, by simp [Bits.active, absent]⟩

theorem paired_roll_reset_is_an_allowed_progress_step
    {visit : VisitKey} {head returned : Occurrence}
    (h : directVisit visit head = true) (u : directVisit visit returned = true)
    (parent : Address) (credits : Stamp → Bool) (entry : Option Nat)
    (containsEntry parallelEntry : Stamp → Nat → Bool) (bits : Bits) :
    Progress bits (bits.reset
      (rollClears parent head.identity.enclosing credits entry containsEntry parallelEntry)
      (rollClears parent returned.identity.enclosing credits entry containsEntry parallelEntry)) :=
  .reset bits _ _ (a_roll_reset_clears_or_retains_direct_head_and_return_together
    h u parent credits entry containsEntry parallelEntry)

theorem paired_route_reset_is_an_allowed_progress_step
    {certificate : ArmInterval} {source : Source} {actors : Nat → Option (Nat × Nat)}
    {head : Nat} (checked : certificate.headFacts source actors head)
    {route : OriginalRoute} (present : route ∈ sourceRoutes source [] 0) (bits : Bits) :
    Progress bits (bits.reset (routeClears route head)
      (routeClears route certificate.transfer.returned)) :=
  .reset bits _ _
    (an_original_route_reset_clears_or_retains_checked_head_and_return_together checked present)

/-- The real enclosing-entry reset produces the freshness used by
Progress.headPublished. This handles an H whose old completion bit was true;
it does not assume that bit was false before the prepared reset. -/
theorem real_head_reentry_clears_old_return_before_fresh_publication
    {visit : VisitKey} {head returned : Occurrence}
    (h : directVisit visit head = true) (u : directVisit visit returned = true)
    (parent : Address) (credits : Stamp → Bool) (entry : Nat)
    (containsEntry parallelEntry : Stamp → Nat → Bool)
    (inside : head.identity.enclosing.any (fun stamp => decide (stamp.site = parent)) = true)
    (entryInside : ∀ child ∈ head.identity.enclosing, containsEntry child entry = true)
    (bits : Bits) :
    let reset := bits.reset
      (rollClears parent head.identity.enclosing credits (some entry) containsEntry parallelEntry)
      (rollClears parent returned.identity.enclosing credits (some entry) containsEntry parallelEntry)
    reset.headDone = false ∧ reset.returnDone = false ∧
    Progress reset { reset with pendingHead := false, headDone := true } ∧
    ({ reset with pendingHead := false, headDone := true } : Bits).active = true := by
  have hClear := a_real_enclosing_roll_reset_clears_its_own_head
    parent head.identity.enclosing credits entry containsEntry parallelEntry inside entryInside
  have same := a_roll_reset_clears_or_retains_direct_head_and_return_together
    h u parent credits (some entry) containsEntry parallelEntry
  have uClear : rollClears parent returned.identity.enclosing credits (some entry)
      containsEntry parallelEntry = true := same.symm.trans hClear
  simp only [hClear, uClear, Bits.reset, ↓reduceIte]
  exact ⟨by decide, by decide, .headPublished _ rfl, rfl⟩

/-- Existing whole-Roll recognition keeps exact priority and result. The
fallback supplies a separate certificate; it never rewrites the old one. -/
def withArmFallback {α : Type} (whole : Option α) (arm : Unit → Option α) : Option α :=
  match whole with | some result => some result | none => arm ()

theorem an_existing_whole_roll_result_is_preserved
    {α : Type} (result : α) (arm : Unit → Option α) :
    withArmFallback (some result) arm = some result := rfl

end Hibana.NullableBranchInterval
