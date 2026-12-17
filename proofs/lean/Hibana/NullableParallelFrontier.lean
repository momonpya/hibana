import Hibana.NullableViewCompletion
import Hibana.NullableExpansionFirst
import Hibana.ReceiptSourceBoundary

set_option autoImplicit false

namespace Hibana.NullableParallelFrontier
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullableHardOrigins NullableTerminalCut

/-!
The parallel-region scan performs no source operation. An untouched optional
body is a current zero-visit alternative to its genuine source continuation.
It is not a completed visit and its entry carriers need not be retired.

This model composes the existing complete-original-origin/accepted-I/O cut with
actual source-roll membership and the whole-body predecessor classifier. The
new omission is derived from these checks, rather than from an assumed
`eligible` result. Rows keep the same original logical view, source ordinal and
admission result. Legacy outside alternatives are unchanged query results.

The original checked expansion/Binding adapter supplies the exact current
invocation, normalized bindings and history for each observation. As with the
existing terminal-cut models, this is a source-shaped kernel composition, not
an extraction theorem for arbitrary Rust machine executions.

The native nullable_body_quiet also rejects retained completion. The accepted-I/O
quietCheck used here does not model that retained-state flag; the native guard
is an additional conservative precondition, never removed by this composition.
-/

abbrev Context := NullableViewCompletion.Context

/-- Each catalogue entry is the complete body of an actual original roll.
The location is obtained from the source constructors, not an arbitrary span. -/
theorem actual_source_roll_has_a_complete_subtree_context
    (source : Source) (site : Address) (start : Nat) (roll : StaticRoll)
    (member : roll ∈ sourceRolls source site start) :
    ∃ geometry : ReceiptSourceBoundary.Context,
      geometry.plug roll.body = source ∧ start + geometry.offset = roll.origin := by
  induction source generalizing site start with
  | send message => simp [sourceRolls] at member
  | seq left right ihl ihr =>
      rcases List.mem_append.mp member with inLeft | inRight
      · obtain ⟨geometry, plugged, offset⟩ := ihl _ _ inLeft
        refine ⟨.left .seq geometry right, ?_, offset⟩
        simpa [ReceiptSourceBoundary.Context.plug, ReceiptSourceBoundary.Binary.join] using
          congrArg (fun body => Source.seq body right) plugged
      · obtain ⟨geometry, plugged, offset⟩ := ihr _ _ inRight
        refine ⟨.right .seq left geometry, ?_, ?_⟩
        · simpa [ReceiptSourceBoundary.Context.plug, ReceiptSourceBoundary.Binary.join] using
            congrArg (fun body => Source.seq left body) plugged
        · simpa only [ReceiptSourceBoundary.Context.offset, Nat.add_assoc] using offset
  | par left right ihl ihr =>
      rcases List.mem_append.mp member with inLeft | inRight
      · obtain ⟨geometry, plugged, offset⟩ := ihl _ _ inLeft
        refine ⟨.left .par geometry right, ?_, offset⟩
        simpa [ReceiptSourceBoundary.Context.plug, ReceiptSourceBoundary.Binary.join] using
          congrArg (fun body => Source.par body right) plugged
      · obtain ⟨geometry, plugged, offset⟩ := ihr _ _ inRight
        refine ⟨.right .par left geometry, ?_, ?_⟩
        · simpa [ReceiptSourceBoundary.Context.plug, ReceiptSourceBoundary.Binary.join] using
            congrArg (fun body => Source.par left body) plugged
        · simpa only [ReceiptSourceBoundary.Context.offset, Nat.add_assoc] using offset
  | route resolver left right ihl ihr =>
      rcases List.mem_append.mp member with inLeft | inRight
      · obtain ⟨geometry, plugged, offset⟩ := ihl _ _ inLeft
        refine ⟨.left (.route resolver) geometry right, ?_, offset⟩
        simpa [ReceiptSourceBoundary.Context.plug, ReceiptSourceBoundary.Binary.join] using
          congrArg (fun body => Source.route resolver body right) plugged
      · obtain ⟨geometry, plugged, offset⟩ := ihr _ _ inRight
        refine ⟨.right (.route resolver) left geometry, ?_, ?_⟩
        · simpa [ReceiptSourceBoundary.Context.plug, ReceiptSourceBoundary.Binary.join] using
            congrArg (fun body => Source.route resolver left body) plugged
        · simpa only [ReceiptSourceBoundary.Context.offset, Nat.add_assoc] using offset
  | roll body ih =>
      rcases List.mem_cons.mp member with original | nested
      · subst roll
        exact ⟨.roll .hole, rfl, Nat.add_zero start⟩
      · obtain ⟨geometry, plugged, offset⟩ := ih _ _ nested
        refine ⟨.roll geometry, ?_, offset⟩
        exact congrArg Source.roll plugged

/-- This is the last-row query used by nullable_roll_precedes_after_minimum.
The target bound and original located body are required for its soundness. -/
def lastBoundary (source : Source) (roll : StaticRoll) (after : Nat) : Bool :=
  decide (roll.origin < roll.origin + roll.body.eventCount ∧
    roll.origin + roll.body.eventCount ≤ after ∧ after < source.eventCount) &&
    source.before (roll.origin + roll.body.eventCount - 1) after

theorem the_actual_last_row_query_implies_the_whole_original_prefix
    {source : Source} {roll : StaticRoll} {after : Nat}
    (member : roll ∈ sourceRolls source [] 0)
    (boundary : lastBoundary source roll after = true) :
    NullablePredecessors.prefixBefore source roll after = true := by
  obtain ⟨geometry, plugged, offset⟩ :=
    actual_source_roll_has_a_complete_subtree_context source [] 0 roll member
  have atOrigin : geometry.offset = roll.origin := by simpa using offset
  have checks := Bool.and_eq_true_iff.mp boundary
  have bounds := of_decide_eq_true checks.1
  have bodyBound := ReceiptSourceBoundary.a_real_source_subtree_keeps_its_complete_interval
    geometry roll.body
  rw [atOrigin, plugged] at bodyBound
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simpa using And.intro bodyBound (And.intro bounds.2.1 bounds.2.2), ?_⟩
  apply List.all_eq_true.mpr
  intro index inside
  have indexBound := List.mem_range.mp inside
  have rowInside : geometry.offset ≤ roll.origin + index ∧
      roll.origin + index < geometry.offset + roll.body.eventCount := by
    rw [atOrigin]
    exact ⟨Nat.le_add_right roll.origin index, Nat.add_lt_add_left indexBound roll.origin⟩
  have targetBound : after < (geometry.plug roll.body).eventCount := by
    simpa [plugged] using bounds.2.2
  have lastBefore : (geometry.plug roll.body).before
      (geometry.offset + roll.body.eventCount - 1) after = true := by
    simpa [plugged, atOrigin] using checks.2
  simpa [plugged] using
    ReceiptSourceBoundary.every_real_subtree_row_precedes_a_target_after_its_last_row
      geometry roll.body (roll.origin + index) after rowInside targetBound lastBefore

structure Prefix where
  roll : StaticRoll
  observation : NullableViewCompletion.Candidate
  complete : Bool
  receipts : Bool
  children : Bool

/-- A minimum-zero source roll and the observed invocation have the same
original address and original interval. Enclosing visit identity stays in the
observation and its history; it is not reconstructed from an interval. -/
def sameBody (cert : Prefix) : Bool :=
  decide (cert.observation.body.identity.site = cert.roll.site ∧
    cert.observation.body.first = cert.roll.origin ∧
    cert.observation.body.stop = cert.roll.origin + cert.roll.body.eventCount)

/-- The quiet branch of the unchanged full cut. There is intentionally no
head-departure condition, completed-row bit, new epoch or retirement flag. -/
def quietCut (context : Context) (cert : Prefix) : Bool :=
  !cert.observation.pendingReset && !cert.observation.unpublished &&
    !cert.observation.stagedInput &&
    NullableViewCompletion.rooted context cert.observation &&
    NullableViewCompletion.quiet context cert.observation

private theorem quietCut_fields {context : Context} {cert : Prefix}
    (accepted : quietCut context cert = true) :
    cert.observation.pendingReset = false ∧
      cert.observation.unpublished = false ∧
      cert.observation.stagedInput = false ∧
      NullableViewCompletion.rooted context cert.observation = true ∧
      NullableViewCompletion.quiet context cert.observation = true := by
  simpa [quietCut, Bool.and_eq_true_iff, and_assoc] using accepted

theorem the_quiet_query_is_exactly_the_existing_full_cut
    (context : Context) (cert : Prefix) :
    quietCut context cert = true ↔
      (NullableViewCompletion.quiet context cert.observation = true ∧
        (NullableTerminalShortCircuit.reorderedCut
          (NullableViewCompletion.snapshot context cert.observation
            cert.complete cert.receipts cert.children)).result = .ok ()) := by
  cases reset : cert.observation.pendingReset <;>
    cases pending : cert.observation.unpublished <;>
    cases staged : cert.observation.stagedInput <;>
    cases roots : NullableViewCompletion.rooted context cert.observation <;>
    cases empty : NullableViewCompletion.quiet context cert.observation <;>
    simp [quietCut, NullableTerminalShortCircuit.reorderedCut,
      NullableTerminalShortCircuit.pendingPrefix, NullableTerminalShortCircuit.inspect,
      NullableTerminalShortCircuit.reorderedTail,
      NullableTerminalShortCircuit.reorderedOriginTail,
      NullableTerminalShortCircuit.accept, NullableTerminalShortCircuit.reject,
      NullableTerminalShortCircuit.finish, NullableViewCompletion.snapshot,
      reset, pending, staged, roots, empty]

/-- The actual containing original source scope, source ordering and current
quiet cut are all checked before this old row can leave the frontier. -/
def prefixAllows (context : Context) (cert : Prefix) (event after : Nat) : Bool :=
  decide (cert.roll ∈ sourceRolls context.source [] 0) &&
    context.nullable cert.roll.site && NullablePredecessors.contains cert.roll event &&
    lastBoundary context.source cert.roll after &&
    sameBody cert && quietCut context cert

def omitted (context : Context) (prefixes : List Prefix) (event after : Nat) : Bool :=
  prefixes.any fun cert => prefixAllows context cert event after

private theorem prefix_fields {context : Context} {cert : Prefix} {event after : Nat}
    (accepted : prefixAllows context cert event after = true) :
    cert.roll ∈ NullablePredecessors.covering context.source context.nullable event after ∧
      sameBody cert = true ∧ quietCut context cert = true := by
  have fields : decide (cert.roll ∈ sourceRolls context.source [] 0) = true ∧
      context.nullable cert.roll.site = true ∧
      NullablePredecessors.contains cert.roll event = true ∧
      lastBoundary context.source cert.roll after = true ∧
      sameBody cert = true ∧ quietCut context cert = true := by
    simpa [prefixAllows, Bool.and_eq_true_iff, and_assoc] using accepted
  have member := of_decide_eq_true fields.1
  have ordered := the_actual_last_row_query_implies_the_whole_original_prefix member fields.2.2.2.1
  have covers : NullablePredecessors.covers context.source context.nullable
      event after cert.roll = true := by
    simp [NullablePredecessors.covers, fields.2.1, fields.2.2.1, ordered]
  exact ⟨List.mem_filter.mpr ⟨member, covers⟩,
    fields.2.2.2.2.1, fields.2.2.2.2.2⟩

theorem every_omission_names_an_exact_original_nullable_prefix
    {context : Context} {prefixes : List Prefix} {event after : Nat}
    (accepted : omitted context prefixes event after = true) :
    ∃ cert ∈ prefixes,
      cert.roll ∈ sourceRolls context.source [] 0 ∧
      context.nullable cert.roll.site = true ∧
      NullablePredecessors.contains cert.roll event = true ∧
      NullablePredecessors.prefixBefore context.source cert.roll after = true ∧
      sameBody cert = true ∧ quietCut context cert = true := by
  obtain ⟨cert, member, allowed⟩ := List.any_eq_true.mp accepted
  have fields := prefix_fields allowed
  have source := NullablePredecessors.each_discharge_names_an_actual_source_roll fields.1
  exact ⟨cert, member, source.1, source.2.1, source.2.2.1,
    source.2.2.2, fields.2.1, fields.2.2⟩

/-- The full-origin cut excludes an entry of any row in this original body,
including a remote row different from the outside row being omitted. -/
theorem every_original_body_row_of_an_omission_has_no_current_actual_entry
    {context : Context} {cert : Prefix} {event after : Nat}
    (history : NullableHardOrigins.History context.source context.nullable
      context.bindings cert.observation.body cert.observation.word)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (inside : originalBodyDomain cert.observation.body row.1 = true)
    (accepted : prefixAllows context cert event after = true) :
    seen cert.observation.word (entryPoint row) = false := by
  have cut := quietCut_fields (prefix_fields accepted).2.2
  exact full_owner_quiet_excludes_even_a_remote_nonresource_prefix history
    (NullableViewCompletion.the_rooted_catalogue_contains_the_full_origin_catalogue cut.2.2.2.1)
    cut.2.2.2.2 present inside

theorem an_entry_in_any_original_body_row_blocks_the_new_omission
    {context : Context} {cert : Prefix} {event after : Nat}
    (history : NullableHardOrigins.History context.source context.nullable
      context.bindings cert.observation.body cert.observation.word)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (inside : originalBodyDomain cert.observation.body row.1 = true)
    (live : seen cert.observation.word (entryPoint row) = true) :
    prefixAllows context cert event after = false := by
  cases accepted : prefixAllows context cert event after with
  | false => rfl
  | true =>
      have absent := every_original_body_row_of_an_omission_has_no_current_actual_entry
        history present inside accepted
      simp [live] at absent

theorem an_omitted_row_has_no_current_actual_entry
    {context : Context} {cert : Prefix} {after : Nat}
    (history : NullableHardOrigins.History context.source context.nullable
      context.bindings cert.observation.body cert.observation.word)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (accepted : prefixAllows context cert row.1 after = true) :
    seen cert.observation.word (entryPoint row) = false := by
  have fields := prefix_fields accepted
  have source := NullablePredecessors.each_discharge_names_an_actual_source_roll fields.1
  have identity := of_decide_eq_true fields.2.1
  have inside : originalBodyDomain cert.observation.body row.1 = true := by
    simpa [originalBodyDomain, NullablePredecessors.contains,
      identity.2.1, identity.2.2] using source.2.2.1
  exact every_original_body_row_of_an_omission_has_no_current_actual_entry
    history present inside accepted

theorem accepted_or_partial_invocations_cannot_use_this_omission
    {context : Context} {cert : Prefix} {after : Nat}
    (history : NullableHardOrigins.History context.source context.nullable
      context.bindings cert.observation.body cert.observation.word)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (live : seen cert.observation.word (entryPoint row) = true) :
    prefixAllows context cert row.1 after = false := by
  cases accepted : prefixAllows context cert row.1 after with
  | false => rfl
  | true =>
      have absent := an_omitted_row_has_no_current_actual_entry history present accepted
      simp [live] at absent

theorem mandatory_bodies_remain_outside_this_rule
    (context : Context) (cert : Prefix) (event after : Nat)
    (mandatory : context.nullable cert.roll.site = false) :
    prefixAllows context cert event after = false := by
  simp [prefixAllows, mandatory]

theorem pending_io_and_nonquiet_bodies_cannot_be_omitted
    (context : Context) (cert : Prefix) (event after : Nat)
    (blocked : cert.observation.pendingReset = true ∨
      cert.observation.unpublished = true ∨ cert.observation.stagedInput = true ∨
      NullableViewCompletion.quiet context cert.observation = false) :
    prefixAllows context cert event after = false := by
  rcases blocked with reset | pending | staged | nonquiet <;>
    simp_all [prefixAllows, quietCut]

theorem every_omission_preserves_whole_body_source_order
    {context : Context} {cert : Prefix} {event after offset : Nat}
    (accepted : prefixAllows context cert event after = true)
    (inside : offset < cert.roll.body.eventCount) :
    context.source.before (cert.roll.origin + offset) after = true := by
  exact NullablePredecessors.every_discharge_keeps_the_whole_source_prefix_check
    (prefix_fields accepted).1 inside

theorem independent_siblings_cannot_be_mistaken_for_zero_prefixes
    {context : Context} {cert : Prefix} {event after : Nat}
    (independent : context.source.before event after = false) :
    prefixAllows context cert event after = false := by
  cases accepted : prefixAllows context cert event after with
  | false => rfl
  | true =>
      have source := NullablePredecessors.each_discharge_names_an_actual_source_roll
        (prefix_fields accepted).1
      have bounds : cert.roll.origin ≤ event ∧
          event < cert.roll.origin + cert.roll.body.eventCount :=
        of_decide_eq_true source.2.2.1
      have inside : event - cert.roll.origin < cert.roll.body.eventCount :=
        Nat.sub_lt_left_of_lt_add bounds.1 bounds.2
      have same : cert.roll.origin + (event - cert.roll.origin) = event :=
        Nat.add_sub_of_le bounds.1
      have before := every_omission_preserves_whole_body_source_order accepted inside
      simp [same, independent] at before

structure Region where
  first : Nat
  stop : Nat

private def Region.contains (region : Region) (event : Nat) : Bool :=
  decide (region.first ≤ event ∧ event < region.stop)

inductive Admission where
  | ready
  | otherViewPending
  | heldPredecessorPending
  | rejected
  deriving DecidableEq, Repr

private def Admission.inFrontier : Admission → Bool
  | .ready | .otherViewPending | .heldPredecessorPending => true
  | .rejected => false

structure Row where
  event : Nat
  view : Nat
  admission : Admission
  legacyOutside : Bool

/-- Same view/parent bounds and the same three frontier admission classes. -/
def relevant (view : Nat) (parent : Region) (row : Row) : Bool :=
  decide (row.view = view) && parent.contains row.event && row.admission.inFrontier

def outsideAlternative (context : Context) (prefixes : List Prefix)
    (region : Region) (row : Row) : Bool :=
  row.legacyOutside || omitted context prefixes row.event region.first

/-- Source-shaped scan: one admitted inside witness, and no uncovered outside
row. The old alternatives and all actual admission results are retained. -/
def scan (context : Context) (prefixes : List Prefix) (view : Nat)
    (parent region : Region) : Bool → List Row → Bool
  | inside, [] => inside
  | inside, row :: rows =>
      if relevant view parent row then
        if region.contains row.event then scan context prefixes view parent region true rows
        else if outsideAlternative context prefixes region row then
          scan context prefixes view parent region inside rows
        else false
      else scan context prefixes view parent region inside rows

def insideWitness (view : Nat) (parent region : Region) (rows : List Row) : Bool :=
  rows.any fun row => relevant view parent row && region.contains row.event

def outsideCovered (context : Context) (prefixes : List Prefix) (view : Nat)
    (parent region : Region) (rows : List Row) : Bool :=
  rows.all fun row => !relevant view parent row || region.contains row.event ||
    outsideAlternative context prefixes region row

theorem the_frontier_scan_checks_an_inside_witness_and_every_outside_row
    (context : Context) (prefixes : List Prefix) (view : Nat)
    (parent region : Region) (inside : Bool) (rows : List Row) :
    scan context prefixes view parent region inside rows =
      ((inside || insideWitness view parent region rows) &&
        outsideCovered context prefixes view parent region rows) := by
  induction rows generalizing inside with
  | nil => simp [scan, insideWitness, outsideCovered]
  | cons row rows ih =>
      cases rel : relevant view parent row <;>
        cases member : region.contains row.event <;>
        cases alternative : outsideAlternative context prefixes region row <;>
        cases inside <;>
        simp [scan, insideWitness, outsideCovered, rel, member, alternative, ih]

theorem an_accepted_frontier_contains_an_actual_inside_admission
    {context : Context} {prefixes : List Prefix} {view : Nat}
    {parent region : Region} {rows : List Row}
    (accepted : scan context prefixes view parent region false rows = true) :
    ∃ row ∈ rows, relevant view parent row = true ∧ region.contains row.event = true := by
  rw [the_frontier_scan_checks_an_inside_witness_and_every_outside_row] at accepted
  have witness : insideWitness view parent region rows = true := by
    simpa using (Bool.and_eq_true_iff.mp accepted).1
  obtain ⟨row, member, fields⟩ := List.any_eq_true.mp witness
  exact ⟨row, member, (Bool.and_eq_true_iff.mp fields).1,
    (Bool.and_eq_true_iff.mp fields).2⟩

theorem every_new_outside_exception_has_the_checked_zero_prefix
    {context : Context} {prefixes : List Prefix} {view : Nat}
    {parent region : Region} {rows : List Row} {row : Row}
    (accepted : scan context prefixes view parent region false rows = true)
    (member : row ∈ rows) (active : relevant view parent row = true)
    (outside : region.contains row.event = false) (notOld : row.legacyOutside = false) :
    omitted context prefixes row.event region.first = true := by
  rw [the_frontier_scan_checks_an_inside_witness_and_every_outside_row] at accepted
  have covered := List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 row member
  simpa [active, outside, outsideAlternative, notOld] using covered

/-- Availability is constructed from the actual source/observation fields.
No frontier-eligible result, permanent retirement or completed visit is assumed. -/
theorem an_old_zero_prefix_and_a_new_inside_witness_make_the_scan_available
    (context : Context) (cert : Prefix) (view : Nat) (parent region : Region)
    (oldRow insideRow : Row)
    (sourceMember : cert.roll ∈ sourceRolls context.source [] 0)
    (optional : context.nullable cert.roll.site = true)
    (containsOld : NullablePredecessors.contains cert.roll oldRow.event = true)
    (ordered : lastBoundary context.source cert.roll region.first = true)
    (sameInvocation : sameBody cert = true)
    (checkedZeroCut : quietCut context cert = true)
    (activeInside : relevant view parent insideRow = true)
    (newInside : region.contains insideRow.event = true) :
    scan context [cert] view parent region false [oldRow, insideRow] = true := by
  have omission : omitted context [cert] oldRow.event region.first = true := by
    simp [omitted, prefixAllows, sourceMember, optional, containsOld,
      ordered, sameInvocation, checkedZeroCut]
  have oldAlternative : outsideAlternative context [cert] region oldRow = true := by
    simp [outsideAlternative, omission]
  cases oldActive : relevant view parent oldRow <;>
    cases oldInside : region.contains oldRow.event <;>
    simp [scan, oldActive, oldInside, oldAlternative, activeInside, newInside]

/-- The same construction scales to the complete frontier: each relevant
outside row has an unchanged old alternative or an actual checked certificate. -/
theorem checked_prefix_fields_and_an_inside_witness_make_the_full_scan_available
    (context : Context) (certificates : List Prefix) (view : Nat)
    (parent region : Region) (rows : List Row)
    (witness : ∃ row ∈ rows, relevant view parent row = true ∧
      region.contains row.event = true)
    (covered : ∀ row ∈ rows, relevant view parent row = true →
      region.contains row.event = false → row.legacyOutside = true ∨
      ∃ cert ∈ certificates,
        cert.roll ∈ sourceRolls context.source [] 0 ∧
        context.nullable cert.roll.site = true ∧
        NullablePredecessors.contains cert.roll row.event = true ∧
        lastBoundary context.source cert.roll region.first = true ∧
        sameBody cert = true ∧ quietCut context cert = true) :
    scan context certificates view parent region false rows = true := by
  rw [the_frontier_scan_checks_an_inside_witness_and_every_outside_row]
  have actualWitness : insideWitness view parent region rows = true := by
    obtain ⟨row, member, active, inside⟩ := witness
    apply List.any_eq_true.mpr
    exact ⟨row, member, by simp [active, inside]⟩
  have everyOutside : outsideCovered context certificates view parent region rows = true := by
    apply List.all_eq_true.mpr
    intro row member
    cases active : relevant view parent row with
    | false => simp
    | true =>
        cases inside : region.contains row.event with
        | true => simp
        | false =>
            rcases covered row member active inside with old | certified
            · simp [outsideAlternative, old]
            · obtain ⟨cert, present, sourceMember, optional, containsOld,
                ordered, sameInvocation, checkedZeroCut⟩ := certified
              have omission : omitted context certificates row.event region.first = true := by
                apply List.any_eq_true.mpr
                refine ⟨cert, present, ?_⟩
                simp [prefixAllows, sourceMember, optional, containsOld,
                  ordered, sameInvocation, checkedZeroCut]
              simp [outsideAlternative, omission]
  simp [actualWitness, everyOutside]

/-- The concrete query returns its Boolean beside exactly the unchanged
progress object. Actual send/receive admission is not discharged by this API. -/
def discover {State : Type} (progress : State) (context : Context)
    (prefixes : List Prefix) (view : Nat) (parent region : Region) (rows : List Row) :
    State × Bool :=
  (progress, scan context prefixes view parent region false rows)

theorem discovery_preserves_progress_and_every_actual_operation_admission
    {State Event Result : Type} (progress : State) (context : Context)
    (prefixes : List Prefix) (view : Nat) (parent region : Region) (rows : List Row)
    (operationAdmission : State → Event → Result) (event : Event) :
    (discover progress context prefixes view parent region rows).1 = progress ∧
      operationAdmission (discover progress context prefixes view parent region rows).1 event =
        operationAdmission progress event := ⟨rfl, rfl⟩

/-- Entry-cut tags store stamps as pairs, while the expansion uses Stamp.
This structural conversion preserves the full enclosing visit list. -/
def expansionScope (body : Body) : NullableExpansion.Instance :=
  ⟨body.identity.site, body.identity.enclosing.map fun stamp => ⟨stamp.1, stamp.2⟩⟩

theorem expansion_scope_preserves_exact_site_and_enclosing_visits (body : Body) :
    (expansionScope body).site = body.identity.site ∧
      (expansionScope body).enclosing.map (fun stamp => (stamp.site, stamp.visit)) =
        body.identity.enclosing := by
  simp [expansionScope, List.map_map, Function.comp_def]

theorem this_zero_alternative_does_not_consume_its_later_first_visit
    {context : Context} {cert : Prefix} {event after : Nat} {fresh : Padded}
    (accepted : prefixAllows context cert event after = true)
    (derived : Derives context.nullable cert.roll.body
      (2 :: (expansionScope cert.observation.body).site)
      (⟨(expansionScope cert.observation.body).site, 0⟩ ::
        (expansionScope cert.observation.body).enclosing) cert.roll.origin fresh) :
    Derives context.nullable (.roll cert.roll.body)
      (expansionScope cert.observation.body).site (expansionScope cert.observation.body).enclosing
      cert.roll.origin
      (NullableExpansionFirst.encodedFirst (expansionScope cert.observation.body)
        cert.roll.origin cert.roll.body fresh) := by
  have fields := prefix_fields accepted
  have minimum := (NullablePredecessors.each_discharge_names_an_actual_source_roll fields.1).2.1
  have identity := of_decide_eq_true fields.2.1
  apply NullableExpansionFirst.encoding_is_derived_from_the_same_original_nullable_roll
  · simpa [expansionScope, identity.1] using minimum
  · exact derived

theorem the_zero_alternative_creates_no_completed_visit_credit
    (scope : NullableExpansion.Instance) (origin : Nat) (body : Source) (choices : Choices)
    (actor : Nat) (committed : ActionId → Bool) :
    (Padded.dormant scope origin body).nextVisit scope = 0 ∧
      selectedRows choices (.dormant scope origin body) 0 = [] ∧
      ¬ visitCredit [] actor committed := by
  have original := NullableExpansionFirst.dormant_has_no_active_ordinal_or_completion_anchor
    scope origin body choices actor committed
  exact ⟨original.1, original.2.2.1, original.2.2.2⟩

#print axioms the_quiet_query_is_exactly_the_existing_full_cut
#print axioms actual_source_roll_has_a_complete_subtree_context
#print axioms the_actual_last_row_query_implies_the_whole_original_prefix
#print axioms every_omission_names_an_exact_original_nullable_prefix
#print axioms every_original_body_row_of_an_omission_has_no_current_actual_entry
#print axioms an_entry_in_any_original_body_row_blocks_the_new_omission
#print axioms an_omitted_row_has_no_current_actual_entry
#print axioms accepted_or_partial_invocations_cannot_use_this_omission
#print axioms mandatory_bodies_remain_outside_this_rule
#print axioms pending_io_and_nonquiet_bodies_cannot_be_omitted
#print axioms every_omission_preserves_whole_body_source_order
#print axioms independent_siblings_cannot_be_mistaken_for_zero_prefixes
#print axioms the_frontier_scan_checks_an_inside_witness_and_every_outside_row
#print axioms an_accepted_frontier_contains_an_actual_inside_admission
#print axioms every_new_outside_exception_has_the_checked_zero_prefix
#print axioms an_old_zero_prefix_and_a_new_inside_witness_make_the_scan_available
#print axioms checked_prefix_fields_and_an_inside_witness_make_the_full_scan_available
#print axioms discovery_preserves_progress_and_every_actual_operation_admission
#print axioms expansion_scope_preserves_exact_site_and_enclosing_visits
#print axioms this_zero_alternative_does_not_consume_its_later_first_visit
#print axioms the_zero_alternative_creates_no_completed_visit_credit

end Hibana.NullableParallelFrontier
