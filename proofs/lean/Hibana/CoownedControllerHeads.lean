import Hibana.OwnershipDescriptor

namespace Hibana.CoownedController
open EndpointDelegation

structure SourceHead where
  event : Nat
  endpoint : EndpointKey
  deriving Repr, DecidableEq

/-- Exact first-visible sender occurrences. Sequential suffixes do not become
heads; both alternative and parallel prefixes contribute their actual heads.
The ordinal is the existing global source event position. -/
def firstHeads : Source → Nat → List SourceHead
  | .send message, start => [{ event := start, endpoint := message.sender }]
  | .seq left _, start => firstHeads left start
  | .par left right, start | .route _ left right, start =>
      firstHeads left start ++ firstHeads right (start + left.eventCount)
  | .roll body, start => firstHeads body start

/-- Independent structural specification of a first-visible source sender. -/
inductive FirstSourceSend : Source → Nat → SourceHead → Prop where
  | send (message : Message) (start : Nat) :
      FirstSourceSend (.send message) start { event := start, endpoint := message.sender }
  | seq {left right start head} : FirstSourceSend left start head →
      FirstSourceSend (.seq left right) start head
  | parLeft {left right start head} : FirstSourceSend left start head →
      FirstSourceSend (.par left right) start head
  | parRight {left right start head} :
      FirstSourceSend right (start + left.eventCount) head →
      FirstSourceSend (.par left right) start head
  | routeLeft {resolver left right start head} : FirstSourceSend left start head →
      FirstSourceSend (.route resolver left right) start head
  | routeRight {resolver left right start head} :
      FirstSourceSend right (start + left.eventCount) head →
      FirstSourceSend (.route resolver left right) start head
  | roll {body start head} : FirstSourceSend body start head →
      FirstSourceSend (.roll body) start head

theorem derived_heads_are_exact_first_source_sends
    (source : Source) (start : Nat) (head : SourceHead) :
    head ∈ firstHeads source start ↔ FirstSourceSend source start head := by
  induction source generalizing start with
  | send message =>
      constructor
      · intro member
        have same : head = { event := start, endpoint := message.sender } := by
          simpa [firstHeads] using member
        subst head
        exact .send message start
      · intro derived
        cases derived
        simp [firstHeads]
  | seq left right ihLeft _ =>
      constructor
      · intro member
        exact .seq ((ihLeft start).mp member)
      · intro derived
        cases derived with
        | seq prior => exact (ihLeft start).mpr prior
  | par left right ihLeft ihRight =>
      constructor
      · intro member
        rcases List.mem_append.mp member with one | other
        · exact .parLeft ((ihLeft start).mp one)
        · exact .parRight ((ihRight _).mp other)
      · intro derived
        cases derived with
        | parLeft prior => exact List.mem_append.mpr (.inl ((ihLeft _).mpr prior))
        | parRight prior => exact List.mem_append.mpr (.inr ((ihRight _).mpr prior))
  | route resolver left right ihLeft ihRight =>
      constructor
      · intro member
        rcases List.mem_append.mp member with one | other
        · exact .routeLeft ((ihLeft start).mp one)
        · exact .routeRight ((ihRight _).mp other)
      · intro derived
        cases derived with
        | routeLeft prior => exact List.mem_append.mpr (.inl ((ihLeft _).mpr prior))
        | routeRight prior => exact List.mem_append.mpr (.inr ((ihRight _).mpr prior))
  | roll body ih =>
      constructor
      · intro member
        exact .roll ((ih start).mp member)
      · intro derived
        cases derived with
        | roll prior => exact (ih start).mpr prior

theorem every_source_has_a_positive_event_count (source : Source) :
    0 < source.eventCount := by
  induction source <;> simp only [Source.eventCount] <;> omega

theorem derived_head_is_inside_its_source_interval
    {source : Source} {start : Nat} {head : SourceHead}
    (member : head ∈ firstHeads source start) :
    start ≤ head.event ∧ head.event < start + source.eventCount := by
  induction source generalizing start with
  | send message =>
      have same : head = { event := start, endpoint := message.sender } := by
        simpa [firstHeads] using member
      subst head
      simp [Source.eventCount]
  | seq left right ihLeft _ =>
      have bounds := ihLeft member
      simp only [Source.eventCount]
      refine ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2 ?_⟩
      simpa only [Nat.add_assoc] using
        Nat.le_add_right (start + left.eventCount) right.eventCount
  | par left right ihLeft ihRight | route _ left right ihLeft ihRight =>
      rcases List.mem_append.mp member with one | other
      · have bounds := ihLeft one
        simp only [Source.eventCount]
        refine ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2 ?_⟩
        simpa only [Nat.add_assoc] using
          Nat.le_add_right (start + left.eventCount) right.eventCount
      · have bounds := ihRight other
        simp only [Source.eventCount]
        refine ⟨Nat.le_trans (Nat.le_add_right _ _) bounds.1, ?_⟩
        simpa only [Nat.add_assoc] using bounds.2
  | roll body ih => exact ih member

theorem a_sequential_suffix_is_not_a_controller_head
    {left right : Source} {start : Nat} {head : SourceHead}
    (suffix : start + left.eventCount ≤ head.event) :
    head ∉ firstHeads (.seq left right) start := by
  intro member
  have bounds := derived_head_is_inside_its_source_interval
    (source := left) (start := start) member
  exact (Nat.not_lt_of_ge suffix) bounds.2

structure RouteSite where
  start : Nat
  resolver : Option Nat
  left : Source
  right : Source
  deriving Repr, DecidableEq

/-- Route sites are collected from the actual full source, including their
exact subtrees and event offsets. A caller cannot invent a head roster. -/
def routeSites : Source → Nat → List RouteSite
  | .send _, _ => []
  | .seq left right, start | .par left right, start =>
      routeSites left start ++ routeSites right (start + left.eventCount)
  | .route resolver left right, start =>
      { start, resolver, left, right } ::
        (routeSites left start ++ routeSites right (start + left.eventCount))
  | .roll body, start => routeSites body start

def RouteSite.heads (site : RouteSite) : List SourceHead :=
  firstHeads site.left site.start ++
    firstHeads site.right (site.start + site.left.eventCount)

theorem every_route_head_has_a_structural_source_origin
    {site : RouteSite} {head : SourceHead} (member : head ∈ site.heads) :
    FirstSourceSend site.left site.start head ∨
      FirstSourceSend site.right (site.start + site.left.eventCount) head := by
  rcases List.mem_append.mp member with left | right
  · exact .inl ((derived_heads_are_exact_first_source_sends _ _ _).mp left)
  · exact .inr ((derived_heads_are_exact_first_source_sends _ _ _).mp right)

def headReference? (columns : DecodedProgramColumns) (head : SourceHead) : Option Nat :=
  (columns.actorBindings[head.event]?).map Prod.fst

/-- This is the exact-reference merge, not an equality test on the possible
values of two conditional owner functions. Empty/missing/unequal heads fail. -/
def commonHeadReference? (columns : DecodedProgramColumns) : List SourceHead → Option Nat
  | [] => none
  | first :: rest => do
      let reference ← headReference? columns first
      if (first :: rest).all (fun head => headReference? columns head == some reference)
      then some reference else none

theorem a_common_head_reference_covers_every_derived_head
    {columns : DecodedProgramColumns} {heads : List SourceHead} {reference : Nat}
    (accepted : commonHeadReference? columns heads = some reference) :
    ∀ head ∈ heads, ∃ receiver,
      columns.actorBindings[head.event]? = some (reference, receiver) := by
  cases heads with
  | nil => simp [commonHeadReference?] at accepted
  | cons first rest =>
      unfold commonHeadReference? at accepted
      obtain ⟨actual, actualAt, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      next checked =>
        have same : actual = reference := Option.some.inj accepted
        subst actual
        intro head member
        have atHead : headReference? columns head = some reference :=
          beq_iff_eq.mp (List.all_eq_true.mp checked head member)
        unfold headReference? at atHead
        cases bindingAt : columns.actorBindings[head.event]? with
        | none => simp [bindingAt] at atHead
        | some pair =>
            rcases pair with ⟨sender, receiver⟩
            have same : sender = reference := by simpa [bindingAt] using atHead
            subst sender
            exact ⟨receiver, rfl⟩
      next refused => simp at accepted

/-- The head reference is checked against the full source site, not supplied
as a permission. The returned reference is derived from that site's columns. -/
def sourceHeadReference? (source : Source) (columns : DecodedProgramColumns)
    (site : RouteSite) : Option Nat :=
  if decide (site ∈ routeSites source 0) then commonHeadReference? columns site.heads
  else none

theorem accepted_head_certificate_is_a_source_site
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite} {reference : Nat}
    (accepted : sourceHeadReference? source columns site = some reference) :
    site ∈ routeSites source 0 ∧ commonHeadReference? columns site.heads = some reference := by
  unfold sourceHeadReference? at accepted
  split at accepted
  next present => exact ⟨of_decide_eq_true present, accepted⟩
  next absent => simp at accepted

def RouteSite.ranges (site : RouteSite) : (Nat × Nat) × (Nat × Nat) :=
  ((site.start, site.start + site.left.eventCount),
    (site.start + site.left.eventCount,
      site.start + site.left.eventCount + site.right.eventCount))

/-- The current source marker scope locates exactly one actual route subtree.
This supplies shared-head membership independently of the single canonical
controller byte. Neither participants nor row unions are used. -/
def sourceRouteSite? (choreo : Choreo) (scope : Nat) : Option RouteSite := do
  let source ← choreo.ownershipSource?
  let ranges ← routeArmRanges? (canonicalProgramSource choreo).markers scope
  resolveUnique? ((routeSites source 0).filter fun site => decide (site.ranges = ranges))

theorem a_scope_lookup_binds_the_full_source_and_exact_ranges
    {choreo : Choreo} {scope : Nat} {site : RouteSite}
    (found : sourceRouteSite? choreo scope = some site) :
    ∃ source ranges, choreo.ownershipSource? = some source ∧
      routeArmRanges? (canonicalProgramSource choreo).markers scope = some ranges ∧
      site ∈ routeSites source 0 ∧ site.ranges = ranges := by
  unfold sourceRouteSite? at found
  obtain ⟨source, sourceAt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ranges, rangesAt, found⟩ := Option.bind_eq_some_iff.mp found
  have unique := resolveUnique?_eq_some_iff.mp found
  have member : site ∈ (routeSites source 0).filter (fun site => decide (site.ranges = ranges)) := by
    rw [unique]
    simp
  have facts := List.mem_filter.mp member
  exact ⟨source, ranges, sourceAt, rangesAt, facts.1, of_decide_eq_true facts.2⟩

def lexicalFirstSender : Source → EndpointKey
  | .send message => message.sender
  | .seq left _ | .par left _ | .route _ left _ => lexicalFirstSender left
  | .roll body => lexicalFirstSender body

theorem the_canonical_sender_byte_is_a_real_first_head (source : Source) (start : Nat) :
    { event := start, endpoint := lexicalFirstSender source } ∈ firstHeads source start := by
  induction source generalizing start with
  | send message => simp [lexicalFirstSender, firstHeads]
  | seq left right ih _ => exact ih start
  | par left right ih _ | route _ left right ih _ =>
      exact List.mem_append.mpr (.inl (ih start))
  | roll body ih => exact ih start

/-- Only actual send endpoints enter the participant image. Endpoint payload
roles are ownership resources and do not become message participants here. -/
def messageParticipants : Source → List Nat
  | .send message => [message.sender.role, message.receiver.role]
  | .seq left right | .par left right | .route _ left right =>
      messageParticipants left ++ messageParticipants right
  | .roll body => messageParticipants body

/-- Same canonical first sender and per-arm participant insertion as the
production eight-byte row. Exact head authority remains independently derived;
the canonical byte is not reinterpreted as a physical actor. -/
def RouteSite.compiledResolver (site : RouteSite) (scope : Nat) : DecodedRouteResolver := {
  scope
  authority := match site.resolver with | none => .intrinsic | some id => .dynamic id
  controller := some (lexicalFirstSender site.left).role
  leftParticipants := canonicalParticipants
    ((lexicalFirstSender site.left).role :: messageParticipants site.left)
  rightParticipants := canonicalParticipants
    ((lexicalFirstSender site.left).role :: messageParticipants site.right)
}

def compiledResolverAt? (choreo : Choreo) (scope : Nat) : Option DecodedRouteResolver := do
  let site ← sourceRouteSite? choreo scope
  pure (site.compiledResolver scope)

theorem compiled_controller_metadata_has_a_structural_source_head
    (site : RouteSite) (scope : Nat) :
    ∃ head, head ∈ site.heads ∧
      (site.compiledResolver scope).controller = some head.endpoint.role := by
  refine ⟨{ event := site.start, endpoint := lexicalFirstSender site.left }, ?_, rfl⟩
  exact List.mem_append.mpr (.inl (the_canonical_sender_byte_is_a_real_first_head _ _))

def RouteSite.hasHeadView (site : RouteSite) (view : Nat) : Bool :=
  site.heads.any fun head => head.endpoint.component == 0 && head.endpoint.role == view

theorem a_head_view_has_an_actual_structural_sender
    {site : RouteSite} {view : Nat} (present : site.hasHeadView view = true) :
    ∃ head, head ∈ site.heads ∧ head.endpoint.component = 0 ∧ head.endpoint.role = view ∧
      (FirstSourceSend site.left site.start head ∨
        FirstSourceSend site.right (site.start + site.left.eventCount) head) := by
  obtain ⟨head, member, fields⟩ := List.any_eq_true.mp present
  have names : head.endpoint.component = 0 ∧ head.endpoint.role = view := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using fields
  exact ⟨head, member, names.1, names.2,
    every_route_head_has_a_structural_source_origin member⟩

theorem a_non_head_view_is_not_a_controller
    {site : RouteSite} {view : Nat}
    (absent : ∀ head ∈ site.heads, head.endpoint.role ≠ view) :
    site.hasHeadView view = false := by
  cases result : site.hasHeadView view with
  | false => rfl
  | true =>
      obtain ⟨head, member, _, role, _⟩ := a_head_view_has_an_actual_structural_sender result
      exact False.elim ((absent head member) role)

def scopeHeadView (choreo : Choreo) (scope view : Nat) : Bool :=
  match sourceRouteSite? choreo scope with
  | none => false
  | some site => site.hasHeadView view

/-- This replaces the old canonical-controller inequality shortcut in a new
candidate query. A shared head view must agree with the actual callback input,
irrespective of the canonical controller byte. Committed/retained knowledge
keeps its existing behavior rather than reevaluating a callback. -/
def dynamicInputAgrees (head : Bool) (selected : Option RouteArm) (heldPreview : Bool)
    (arm resolver : Nat) (input : List Nat) : Bool :=
  !head || selected.isSome || heldPreview || arm == (if input.contains resolver then 1 else 0)


end Hibana.CoownedController
