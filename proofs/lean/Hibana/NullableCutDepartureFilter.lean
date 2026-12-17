import Hibana.NullableExpansionWeave

set_option autoImplicit false

namespace Hibana.NullableCutDepartureFilter
open EndpointDelegation NullableExpansion NullableExpansionWeave

/-!
This is an exact query-order change in the retrospective cut checker. The
original owner, complete source-body, accepted-I/O, actual-return, and retained
history checks are not weakened. An immutable endpoint tag and a necessary
physical-sender condition can reject a departure before the expensive immutable
source-discharge query. The remaining evaluator is arbitrary and stateful here:
its result, callback effects, and invocation order are preserved exactly.

The existing native constructors supply the compact-source/image correspondence:
the actual Unfolded origin is in the original source and is copied into the
immutable index for EVERY layout slot. The finite populate/read identity is
proved below. Padded/layoutRows name the existing source-shaped expansion,
including dormant metadata and both route arms. This is not an extraction
theorem for arbitrary Rust executions or a proof that any cut succeeds.
-/

def tokenOrigin : LayoutToken → Nat
  | .operation occurrence => occurrence.origin
  | .dormant _ origin _ offset => origin + offset

/-- Positive-layout cells, independently of selected actors and branches. -/
def originCells : Padded → List Nat
  | .dormant _ origin body => (List.range body.eventCount).map (origin + ·)
  | .atom occurrence => [occurrence.origin]
  | .seq left right | .par left right | .route _ _ left right | .more left right =>
      originCells left ++ originCells right
  | .visit _ _ body => originCells body

theorem origin_cells_are_the_existing_complete_layout_tokens
    (tree : Padded) (start : Nat) :
    originCells tree = (layoutRows tree start).map (fun row => tokenOrigin row.2) := by
  induction tree generalizing start with
  | dormant scope origin body => simp [originCells, layoutRows, List.map_map, tokenOrigin]
  | atom occurrence => rfl
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp only [originCells, layoutRows, List.map_append]
      rw [← ihl, ← ihr]
  | route invocation resolver left right ihl ihr =>
      simp only [originCells, layoutRows, List.map_append]
      rw [← ihl, ← ihr]
  | visit invocation ordinal body ih => exact ih start

theorem every_positive_layout_slot_has_one_origin_cell (tree : Padded) :
    (originCells tree).length = tree.layout.eventCount := by
  induction tree with
  | dormant scope origin body => simp [originCells, Padded.layout]
  | atom occurrence => rfl
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp [originCells, Padded.layout, Source.eventCount, ihl, ihr]
  | route invocation resolver left right ihl ihr =>
      simp [originCells, Padded.layout, Source.eventCount, ihl, ihr]
  | visit invocation ordinal body ih => exact ih

theorem both_selected_and_unselected_route_arms_keep_their_cells
    (invocation : Instance) (resolver : Option Nat) (left right : Padded) :
    originCells (.route invocation resolver left right) =
      originCells left ++ originCells right := rfl

theorem dormant_layout_keeps_the_actual_original_offset
    (scope : Instance) (origin : Nat) (body : Source) (offset : Nat)
    (inside : offset < body.eventCount) :
    (originCells (.dormant scope origin body))[offset]? = some (origin + offset) := by
  simp only [originCells, List.getElem?_map, List.getElem?_range inside, Option.map_some]

/-- Literal finite enumeration used to populate the immutable origin cells.
The default is never read for a bounded populated cell. -/
def populate (origins : List Nat) : List Nat :=
  (List.range origins.length).map fun event => origins[event]?.getD 0

theorem populating_then_reading_keeps_every_original_origin
    (origins : List Nat) (event : Nat) :
    (populate origins)[event]? = origins[event]? := by
  by_cases inside : event < origins.length
  · rw [populate, List.getElem?_map, List.getElem?_range inside, Option.map_some]
    simp only [List.getElem?_eq_getElem inside, Option.getD_some]
  · have absent : origins[event]? = none :=
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)
    have absentRange : (List.range origins.length)[event]? = none :=
      List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt inside)
    simp only [populate, List.getElem?_map, absentRange, Option.map_none, absent]

def originalMessages (source : Source) : List Message :=
  (source.messageEntries 0).map Prod.snd

private theorem message_entry_length (source : Source) (start : Nat) :
    (source.messageEntries start).length = source.eventCount := by
  induction source generalizing start with
  | send message => rfl
  | seq left right ihl ihr | par left right ihl ihr | route resolver left right ihl ihr =>
      simp [Source.messageEntries, Source.eventCount, ihl, ihr]
  | roll body ih => exact ih start

theorem original_message_rows_cover_the_exact_source_size (source : Source) :
    (originalMessages source).length = source.eventCount := by
  simp only [originalMessages, List.length_map, message_entry_length]

private theorem appended_origin_bounds
    {left right : List Nat} {start leftSize rightSize : Nat}
    (first : ∀ origin ∈ left, start ≤ origin ∧ origin < start + leftSize)
    (second : ∀ origin ∈ right,
      start + leftSize ≤ origin ∧ origin < start + leftSize + rightSize) :
    ∀ origin ∈ left ++ right, start ≤ origin ∧ origin < start + (leftSize + rightSize) := by
  intro origin present
  rcases List.mem_append.mp present with inLeft | inRight
  · have bounds := first origin inLeft
    exact ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2
      (Nat.add_le_add_left (Nat.le_add_right leftSize rightSize) start)⟩
  · have bounds := second origin inRight
    refine ⟨Nat.le_trans (Nat.le_add_right start leftSize) bounds.1, ?_⟩
    simpa only [Nat.add_assoc] using bounds.2

/-- The actual original-source derivation bounds ALL positive-layout tokens,
including dormant cells and unselected branches. This supplies the new early
source-row read's bound without assuming a selected occurrence. -/
theorem original_derivation_bounds_every_layout_origin
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) :
    ∀ origin ∈ originCells tree, start ≤ origin ∧ origin < start + source.eventCount := by
  induction derived with
  | send message site context start =>
      intro origin present
      have same := List.mem_singleton.mp present
      subst origin
      simp [Source.eventCount]
  | seq a b ihl ihr | par a b ihl ihr | route a b ihl ihr =>
      exact appended_origin_bounds ihl ihr
  | zero allowed =>
      intro origin present
      obtain ⟨offset, inRange, same⟩ := List.mem_map.mp present
      subst origin
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp inRange) _⟩
  | once inner ih => exact ih
  | more prior inner ihl ihr =>
      intro origin present
      rcases List.mem_append.mp present with old | next
      · exact ihl origin old
      · exact ihr origin next

/-- Existing sealed constructor boundary, stated explicitly. `populated` binds
the copied actual origin table; `sourceBounds` is the checked source-region
descent invariant. Neither predicate asserts discharge, selection or readiness. -/
structure OriginBoundary (source : Source) (tree : Padded) where
  indexed : List Nat
  populated : indexed = populate (originCells tree)
  sourceBounds : ∀ (event origin : Nat), (originCells tree)[event]? = some origin →
    origin < source.eventCount

def OriginBoundary.fromDerived
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {tree : Padded}
    (derived : Derives nullable source site context 0 tree)
    (indexed : List Nat) (populated : indexed = populate (originCells tree)) :
    OriginBoundary source tree where
  indexed := indexed
  populated := populated
  sourceBounds := by
    intro event origin found
    have member : origin ∈ originCells tree := List.mem_of_getElem? found
    have bounds := original_derivation_bounds_every_layout_origin derived origin member
    simpa only [Nat.zero_add] using bounds.2

theorem the_native_index_query_equals_the_actual_layout_origin
    {source : Source} {tree : Padded} (boundary : OriginBoundary source tree)
    (event : Nat) : boundary.indexed[event]? = (originCells tree)[event]? := by
  rw [boundary.populated, populating_then_reading_keeps_every_original_origin]

/-- On the real loop domain the newly written Option-else branch is unreachable;
no absent metadata is being reclassified as an admissible departure. -/
theorem every_bounded_departure_reads_the_same_bounded_original_message
    {source : Source} {tree : Padded} (boundary : OriginBoundary source tree)
    (event : Nat) (inside : event < tree.layout.eventCount) :
    ∃ origin message,
      boundary.indexed[event]? = some origin ∧
      (originCells tree)[event]? = some origin ∧
      origin < source.eventCount ∧
      (originalMessages source)[origin]? = some message := by
  have slotBound : event < (originCells tree).length := by
    simpa only [every_positive_layout_slot_has_one_origin_cell] using inside
  let origin := (originCells tree)[event]
  have originAt : (originCells tree)[event]? = some origin :=
    List.getElem?_eq_getElem slotBound
  have sourceBound := boundary.sourceBounds event origin originAt
  have messageBound : origin < (originalMessages source).length := by
    simpa only [original_message_rows_cover_the_exact_source_size] using sourceBound
  refine ⟨origin, (originalMessages source)[origin], ?_, originAt, sourceBound, ?_⟩
  · rw [the_native_index_query_equals_the_actual_layout_origin, originAt]
  · exact List.getElem?_eq_getElem messageBound

theorem the_original_derivation_and_actual_population_make_the_early_read_safe
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {tree : Padded}
    (derived : Derives nullable source site context 0 tree)
    (indexed : List Nat) (populated : indexed = populate (originCells tree))
    (event : Nat) (inside : event < tree.layout.eventCount) :
    ∃ origin message, indexed[event]? = some origin ∧
      (originCells tree)[event]? = some origin ∧ origin < source.eventCount ∧
      (originalMessages source)[origin]? = some message :=
  every_bounded_departure_reads_the_same_bounded_original_message
    (OriginBoundary.fromDerived derived indexed populated) event inside

/-- The checked source image's high payload-class byte. The two constructors
are the existing Message payload constructors; this is not an actor heuristic. -/
def payloadTag (message : Message) : Nat := match message.payload with
  | .wire _ => 0
  | .endpoint _ => 1

def endpoint (message : Message) : Bool := payloadTag message == 1

theorem the_endpoint_filter_is_exact_original_payload_classification (message : Message) :
    endpoint message = true ↔ ∃ key, message.payload = .endpoint key := by
  cases payload : message.payload with
  | wire schema =>
      have classified : endpoint message = false := by
        simpa only [endpoint, payloadTag, payload] using (show (0 == 1) = false from rfl)
      constructor
      · intro impossible
        rw [classified] at impossible
        contradiction
      · rintro ⟨key, impossible⟩
        cases impossible
  | endpoint key =>
      constructor
      · intro _
        exact ⟨key, rfl⟩
      · intro _
        simpa only [endpoint, payloadTag, payload] using (show (1 == 1) = true from rfl)

abbrev Actors := Option (Nat × Nat)

def sameSender (actor : Nat) (actors : Actors) : Bool :=
  actors.any fun pair => pair.1 == actor

/-- The existing downstream conditions remain present in both evaluators. -/
def originalOwnerGate (actor owner : Nat) (actors : Actors) (bodyUses : Bool) : Bool :=
  ((actor == owner) && (actors.any fun pair => pair.1 == owner)) && bodyUses

theorem the_unchanged_owner_gate_requires_the_same_physical_sender
    (actor owner : Nat) (actors : Actors) (bodyUses : Bool)
    (passed : originalOwnerGate actor owner actors bodyUses = true) :
    sameSender actor actors = true := by
  have gates := Bool.and_eq_true_iff.mp passed
  have actorOwner := (Bool.and_eq_true_iff.mp gates.1).1
  have senderOwner := (Bool.and_eq_true_iff.mp gates.1).2
  have equal : actor = owner := beq_iff_eq.mp actorOwner
  simpa only [sameSender, equal] using senderOwner

theorem an_inactive_or_different_sender_cannot_reach_the_original_remainder
    (actor owner : Nat) (actors : Actors) (bodyUses : Bool)
    (different : sameSender actor actors = false) :
    originalOwnerGate actor owner actors bodyUses = false := by
  cases gate : originalOwnerGate actor owner actors bodyUses with
  | false => rfl
  | true =>
      have same := the_unchanged_owner_gate_requires_the_same_physical_sender
        actor owner actors bodyUses gate
      rw [different] at same
      contradiction

/-- Complete immutable input of one departure. `discharged` is the exact old
source-discharge result; the theorem does not assume it true. A failed origin
or row lookup is a total model case, unreachable on the bounded native loop. -/
structure Departure where
  row : Option Message
  actors : Actors
  owner : Nat
  bodyUses : Bool
  discharged : Bool

def before {State Role : Type} (actor : Nat) (departure : Departure)
    (rest : Message → State → Option Role × State) (state : State) : Option Role × State :=
  if departure.discharged then
    match departure.row with
    | none => (none, state)
    | some message =>
        if endpoint message then
          if originalOwnerGate actor departure.owner departure.actors departure.bodyUses then
            rest message state
          else (none, state)
        else (none, state)
  else (none, state)

def afterTag {State Role : Type} (actor : Nat) (departure : Departure)
    (rest : Message → State → Option Role × State) (state : State) : Option Role × State :=
  match departure.row with
  | none => (none, state)
  | some message =>
      if endpoint message then
        if departure.discharged then
          if originalOwnerGate actor departure.owner departure.actors departure.bodyUses then
            rest message state
          else (none, state)
        else (none, state)
      else (none, state)

def afterSenderTag {State Role : Type} (actor : Nat) (departure : Departure)
    (rest : Message → State → Option Role × State) (state : State) : Option Role × State :=
  if sameSender actor departure.actors then afterTag actor departure rest state
  else (none, state)

theorem moving_only_the_endpoint_test_preserves_result_and_callback_state
    {State Role : Type} (actor : Nat) (departure : Departure)
    (rest : Message → State → Option Role × State) (state : State) :
    before actor departure rest state = afterTag actor departure rest state := by
  cases row : departure.row with
  | none => simp [before, afterTag, row]
  | some message =>
      cases discharge : departure.discharged <;> cases tag : endpoint message <;>
        simp [before, afterTag, row, discharge, tag]

theorem moving_sender_and_endpoint_tests_preserves_result_and_callback_state
    {State Role : Type} (actor : Nat) (departure : Departure)
    (rest : Message → State → Option Role × State) (state : State) :
    before actor departure rest state = afterSenderTag actor departure rest state := by
  cases sender : sameSender actor departure.actors with
  | true =>
      simpa only [afterSenderTag, sender, ite_true] using
        moving_only_the_endpoint_test_preserves_result_and_callback_state
          actor departure rest state
  | false =>
      have noRemainder := an_inactive_or_different_sender_cannot_reach_the_original_remainder
        actor departure.owner departure.actors departure.bodyUses sender
      cases row : departure.row with
      | none => simp [before, afterSenderTag, sender, row]
      | some message =>
          cases discharge : departure.discharged <;> cases tag : endpoint message <;>
            simp [before, afterSenderTag, sender, row, noRemainder, discharge, tag]

/-- Literal ordered first-result scan. State can include the unchanged source
word, exact accepted/committed observations, and an arbitrary callback trace. -/
def findMapState {Item State Role : Type}
    (evaluate : Item → State → Option Role × State) :
    List Item → State → Option Role × State
  | [], state => (none, state)
  | item :: items, state =>
      let result := evaluate item state
      match result.1 with
      | some _ => result
      | none => findMapState evaluate items result.2

theorem the_ordered_departure_scan_keeps_the_same_first_role_and_effects
    {State Role : Type} (actor : Nat) (departures : List Departure)
    (rest : Departure → Message → State → Option Role × State) (state : State) :
    findMapState (fun departure => before actor departure (rest departure)) departures state =
      findMapState (fun departure => afterSenderTag actor departure (rest departure))
        departures state := by
  have same : (fun departure state => before actor departure (rest departure) state) =
      (fun departure state => afterSenderTag actor departure (rest departure) state) := by
    funext departure state
    exact moving_sender_and_endpoint_tests_preserves_result_and_callback_state
      actor departure (rest departure) state
  rw [same]

theorem the_literal_find_map_keeps_the_same_first_failing_role
    {Role : Type} (actor : Nat) (departures : List Departure)
    (rest : Departure → Message → Option Role) :
    departures.findSome? (fun departure =>
      (before actor departure (fun message state => (rest departure message, state)) ()).1) =
    departures.findSome? (fun departure =>
      (afterSenderTag actor departure (fun message state => (rest departure message, state)) ()).1) := by
  apply congrArg (fun evaluate => departures.findSome? evaluate)
  funext departure
  exact congrArg Prod.fst
    (moving_sender_and_endpoint_tests_preserves_result_and_callback_state
      actor departure (fun message state => (rest departure message, state)) ())

theorem every_actual_cut_keeps_the_same_first_role_and_effects
    {Cut State Role : Type} (cuts : List Cut) (actor : Nat)
    (departures : Cut → List Departure)
    (rest : Cut → Departure → Message → State → Option Role × State) (state : State) :
    findMapState (fun cut =>
      findMapState (fun departure => before actor departure (rest cut departure))
        (departures cut)) cuts state =
    findMapState (fun cut =>
      findMapState (fun departure => afterSenderTag actor departure (rest cut departure))
        (departures cut)) cuts state := by
  apply congrArg (fun evaluate => findMapState evaluate cuts state)
  funext cut prior
  exact the_ordered_departure_scan_keeps_the_same_first_role_and_effects
    actor (departures cut) (rest cut) prior

theorem all_cuts_find_map_preserves_the_exact_first_cut_and_role
    {Cut Role : Type} (cuts : List Cut) (actor : Nat)
    (departures : Cut → List Departure) (rest : Cut → Departure → Message → Option Role) :
    cuts.findSome? (fun cut => ((departures cut).findSome? (fun departure =>
      (before actor departure (fun message state => (rest cut departure message, state)) ()).1)).map
        (fun role => (cut, role))) =
    cuts.findSome? (fun cut => ((departures cut).findSome? (fun departure =>
      (afterSenderTag actor departure
        (fun message state => (rest cut departure message, state)) ()).1)).map
        (fun role => (cut, role))) := by
  apply congrArg (fun evaluate => cuts.findSome? evaluate)
  funext cut
  rw [the_literal_find_map_keeps_the_same_first_failing_role]

/-- Candidate facts are built from the same complete original-source rows and
the same actual per-cut predicates. No selected-row filter is used to populate
the candidate domain; the physical sender is queried separately. -/
def sourceDeparture (source : Source) (origins : List Nat)
    (actors : Nat → Actors) (owners : Nat → Nat) (bodyUses discharged : Nat → Bool)
    (event : Nat) : Departure where
  row := origins[event]?.bind fun origin => (originalMessages source)[origin]?
  actors := actors event
  owner := owners event
  bodyUses := bodyUses event
  discharged := discharged event

theorem the_filter_uses_the_same_actual_indexed_source_row
    {source : Source} {tree : Padded} (boundary : OriginBoundary source tree)
    (actors : Nat → Actors) (owners : Nat → Nat) (bodyUses discharged : Nat → Bool)
    (event : Nat) :
    sourceDeparture source boundary.indexed actors owners bodyUses discharged event =
      sourceDeparture source (originCells tree) actors owners bodyUses discharged event := by
  simp only [sourceDeparture, the_native_index_query_equals_the_actual_layout_origin]

theorem the_actual_all_slot_cut_scan_has_the_identical_result
    {State Role : Type} {source : Source} {tree : Padded}
    (boundary : OriginBoundary source tree) (actor : Nat)
    (actors : Nat → Actors) (owners : Nat → Nat) (bodyUses discharged : Nat → Bool)
    (rest : Nat → Message → State → Option Role × State) (state : State) :
    findMapState (fun event => before actor
      (sourceDeparture source (originCells tree) actors owners bodyUses discharged event)
      (rest event)) (List.range tree.layout.eventCount) state =
    findMapState (fun event => afterSenderTag actor
      (sourceDeparture source boundary.indexed actors owners bodyUses discharged event)
      (rest event)) (List.range tree.layout.eventCount) state := by
  apply congrArg (fun evaluate => findMapState evaluate (List.range tree.layout.eventCount) state)
  funext event prior
  rw [the_filter_uses_the_same_actual_indexed_source_row]
  exact moving_sender_and_endpoint_tests_preserves_result_and_callback_state
    actor (sourceDeparture source (originCells tree) actors owners bodyUses discharged event)
    (rest event) prior

/-- Direct source-derived composition: the only table premise is the literal
population performed by the existing immutable native index constructor. -/
theorem an_original_derived_all_slot_scan_preserves_the_complete_result
    {State Role : Type} {nullable : Address → Bool} {source : Source}
    {site : Address} {context : List Stamp} {tree : Padded}
    (derived : Derives nullable source site context 0 tree)
    (indexed : List Nat) (populated : indexed = populate (originCells tree))
    (actor : Nat) (actors : Nat → Actors) (owners : Nat → Nat)
    (bodyUses discharged : Nat → Bool)
    (rest : Nat → Message → State → Option Role × State) (state : State) :
    findMapState (fun event => before actor
      (sourceDeparture source (originCells tree) actors owners bodyUses discharged event)
      (rest event)) (List.range tree.layout.eventCount) state =
    findMapState (fun event => afterSenderTag actor
      (sourceDeparture source indexed actors owners bodyUses discharged event)
      (rest event)) (List.range tree.layout.eventCount) state :=
  the_actual_all_slot_cut_scan_has_the_identical_result
    (OriginBoundary.fromDerived derived indexed populated) actor actors owners bodyUses
    discharged rest state

end Hibana.NullableCutDepartureFilter
