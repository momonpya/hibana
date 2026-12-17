import Hibana.NullableExpansionBinding
import Hibana.NullableExpansionDomain
import Hibana.NullableExpansionGraft
import Hibana.NullablePredecessors

set_option autoImplicit false

/-!
A finite partial-visit weave preserves actual selected occurrences; it does
not replace a partial visit by Zero or turn a complete body into an unchecked
parallel sibling. The candidate remains a finite seq/par source, normalized
using the original resource inventory and issuance. The only omitted old
edges are tied to one actual nullable original Roll invocation.

This is the expansion/correspondence boundary. Runtime owner-head admission,
incoming acceptance drainage, the actual same-resource return, current lease
checks and replay of captured operations remain mandatory separate checks.
-/
namespace Hibana.NullableExpansionWeave
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding

/-- Both finite arrays are checked. No monotonicity is assumed: an old body
    suffix may move behind a continuation while its own identity is retained. -/
structure SlotMap where
  forward : List Nat
  inverse : List Nat
  deriving Repr, DecidableEq

def SlotMap.apply (mapping : SlotMap) (event : Nat) : Nat :=
  (mapping.forward[event]?).getD mapping.forward.length

def SlotMap.original (mapping : SlotMap) (event : Nat) : Nat :=
  (mapping.inverse[event]?).getD mapping.inverse.length

def SlotMap.check (mapping : SlotMap) (oldSlots newSlots : Nat) : Bool :=
  decide (mapping.forward.length = oldSlots ∧ mapping.inverse.length = newSlots) &&
  ((List.range oldSlots).all fun event =>
    decide (mapping.apply event < newSlots ∧ mapping.original (mapping.apply event) = event)) &&
  (List.range newSlots).all fun event =>
    decide (mapping.original event < oldSlots ∧ mapping.apply (mapping.original event) = event)

theorem checked_slot_map_preserves_every_old_position
    {mapping : SlotMap} {oldSlots newSlots event : Nat}
    (checked : mapping.check oldSlots newSlots = true) (inside : event < oldSlots) :
    mapping.apply event < newSlots ∧ mapping.original (mapping.apply event) = event := by
  have first := (Bool.and_eq_true_iff.mp checked).1
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp first).2 event
    (List.mem_range.mpr inside))

theorem checked_slot_map_has_no_unaccounted_new_position
    {mapping : SlotMap} {oldSlots newSlots event : Nat}
    (checked : mapping.check oldSlots newSlots = true) (inside : event < newSlots) :
    mapping.original event < oldSlots ∧ mapping.apply (mapping.original event) = event :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 event
    (List.mem_range.mpr inside))

theorem checked_weave_never_aliases_old_positions
    {mapping : SlotMap} {oldSlots newSlots first second : Nat}
    (checked : mapping.check oldSlots newSlots = true)
    (one : first < oldSlots) (two : second < oldSlots)
    (same : mapping.apply first = mapping.apply second) : first = second := by
  have left := (checked_slot_map_preserves_every_old_position checked one).2
  have right := (checked_slot_map_preserves_every_old_position checked two).2
  rw [same] at left
  exact left.symm.trans right

/-- The same checker is used for occurrence rows and full normalized Binding
    values. It consumes both domains; no selected row may be added or omitted. -/
def preserves {α : Type} [DecidableEq α] (mapping : SlotMap)
    (oldRows newRows : List (Nat × α)) : Bool :=
  (oldRows.all fun row => decide ((mapping.apply row.1, row.2) ∈ newRows)) &&
  (newRows.all fun row => decide ((mapping.original row.1, row.2) ∈ oldRows))

theorem preserves_every_previous_row {α : Type} [DecidableEq α]
    {mapping : SlotMap} {oldRows newRows : List (Nat × α)}
    (checked : preserves mapping oldRows newRows = true)
    {event : Nat} {value : α} (present : (event, value) ∈ oldRows) :
    (mapping.apply event, value) ∈ newRows :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1
    (event, value) present)

theorem every_new_row_has_the_same_old_value {α : Type} [DecidableEq α]
    {mapping : SlotMap} {oldRows newRows : List (Nat × α)}
    (checked : preserves mapping oldRows newRows = true)
    {event : Nat} {value : α} (present : (event, value) ∈ newRows) :
    (mapping.original event, value) ∈ oldRows :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2
    (event, value) present)

/-- Padding retains the complete original source body and its structural
    invocation. These tokens have no selected operation or completion credit. -/
inductive LayoutToken where
  | operation (occurrence : Occurrence)
  | dormant (scope : Instance) (origin : Nat) (body : Source) (offset : Nat)
  deriving Repr, DecidableEq

def layoutRows : Padded → Nat → List (Nat × LayoutToken)
  | .dormant scope origin body, start =>
      (List.range body.eventCount).map fun offset =>
        (start + offset, .dormant scope origin body offset)
  | .atom occurrence, start => [(start, .operation occurrence)]
  | .seq left right, start | .par left right, start |
      .route _ _ left right, start | .more left right, start =>
      layoutRows left start ++ layoutRows right (start + left.layout.eventCount)
  | .visit _ _ body, start => layoutRows body start

def ordered : Expansion → Instance → Instance → Bool
  | .empty _, _, _ | .atom _, _, _ => false
  | .seq left right, first, second =>
      (ordered left first second || ordered right first second) ||
        decide (first ∈ left.identities ∧ second ∈ right.identities)
  | .par left right, first, second =>
      ordered left first second || ordered right first second

theorem ordered_checks_the_actual_finite_source (tree : Expansion) (first second : Instance) :
    ordered tree first second = true ↔ tree.Before first second := by
  induction tree with
  | empty => simp [ordered, Expansion.Before]
  | atom => simp [ordered, Expansion.Before]
  | seq left right ihl ihr => simp [ordered, Expansion.Before, ihl, ihr, or_assoc]
  | par left right ihl ihr => simp [ordered, Expansion.Before, ihl, ihr]

/-- A source scope is bound by its original address/body/origin and an actual
    selected wrapper from the original-derived expansion. A numeric event
    range or a newly invented tag cannot supply this certificate. -/
structure CutSite (nullable : Address → Bool) (original : Source)
    (choices : Choices) (oldTree : Padded) where
  roll : StaticRoll
  originalRoll : roll ∈ sourceRolls original [] 0
  key : VisitKey
  sameSite : key.scope.site = roll.site
  allowsEmpty : nullable roll.site = true
  actualInvocation : key ∈ selectedVisitKeys choices oldTree

def CutSite.discharges {nullable : Address → Bool} {original : Source}
    {choices : Choices} {oldTree : Padded}
    (cut : CutSite nullable original choices oldTree) (first second : Occurrence) : Bool :=
  ((cut.key.contains first && !cut.key.contains second) &&
    decide (cut.key.scope.enclosing.IsSuffix second.identity.enclosing)) &&
  (NullablePredecessors.contains cut.roll first.origin &&
    NullablePredecessors.prefixBefore original cut.roll second.origin)

theorem a_weave_discharge_is_an_actual_nullable_source_boundary
    {nullable : Address → Bool} {original : Source} {choices : Choices} {oldTree : Padded}
    (cut : CutSite nullable original choices oldTree) {first second : Occurrence}
    (checked : cut.discharges first second = true) :
    cut.roll ∈ sourceRolls original [] 0 ∧ nullable cut.roll.site = true ∧
      cut.key.contains first = true ∧ cut.key.contains second = false ∧
      cut.key.scope.enclosing.IsSuffix second.identity.enclosing ∧
      NullablePredecessors.contains cut.roll first.origin = true ∧
      NullablePredecessors.prefixBefore original cut.roll second.origin = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have context := Bool.and_eq_true_iff.mp fields.1
  have sides := Bool.and_eq_true_iff.mp context.1
  have bounds := Bool.and_eq_true_iff.mp fields.2
  have outside : cut.key.contains second = false := by simpa using sides.2
  exact ⟨cut.originalRoll, cut.allowsEmpty, sides.1,
    outside, of_decide_eq_true context.2, bounds.1, bounds.2⟩

def edgeCheck {nullable : Address → Bool} {original : Source}
    {choices : Choices} {oldTree : Padded}
    (cut : CutSite nullable original choices oldTree) (mapping : SlotMap)
    (newTree : Padded) : Bool :=
  (selectedRows choices oldTree 0).all fun first =>
    (selectedRows choices oldTree 0).all fun second =>
      if oldTree.layout.before first.1 second.1 then
        newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) ||
          cut.discharges first.2 second.2
      else true

theorem checked_weave_retains_every_edge_not_at_the_certified_cut
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded} {mapping : SlotMap}
    (cut : CutSite nullable original choices oldTree)
    (checked : edgeCheck cut mapping newTree = true)
    {first second : Nat × Occurrence}
    (one : first ∈ selectedRows choices oldTree 0)
    (two : second ∈ selectedRows choices oldTree 0)
    (oldEdge : oldTree.layout.before first.1 second.1 = true)
    (notDischarged : cut.discharges first.2 second.2 = false) :
    newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp checked first one) second two
  simpa [oldEdge, notDischarged] using row

theorem the_same_visit_body_keeps_all_internal_source_edges
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded} {mapping : SlotMap}
    (cut : CutSite nullable original choices oldTree)
    (checked : edgeCheck cut mapping newTree = true) {first second : Nat × Occurrence}
    (one : first ∈ selectedRows choices oldTree 0)
    (two : second ∈ selectedRows choices oldTree 0)
    (oldEdge : oldTree.layout.before first.1 second.1 = true)
    (inside : cut.key.contains second.2 = true) :
    newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) = true := by
  apply checked_weave_retains_every_edge_not_at_the_certified_cut cut checked one two oldEdge
  simp [CutSite.discharges, inside]

theorem the_continuation_and_external_predecessors_keep_their_source_edges
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded} {mapping : SlotMap}
    (cut : CutSite nullable original choices oldTree)
    (checked : edgeCheck cut mapping newTree = true) {first second : Nat × Occurrence}
    (one : first ∈ selectedRows choices oldTree 0)
    (two : second ∈ selectedRows choices oldTree 0)
    (oldEdge : oldTree.layout.before first.1 second.1 = true)
    (outside : cut.key.contains first.2 = false) :
    newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) = true := by
  apply checked_weave_retains_every_edge_not_at_the_certified_cut cut checked one two oldEdge
  simp [CutSite.discharges, outside]

theorem an_unrelated_enclosing_visit_cannot_use_this_cut
    {nullable : Address → Bool} {original : Source} {choices : Choices} {oldTree : Padded}
    (cut : CutSite nullable original choices oldTree) (first second : Occurrence)
    (different : ¬ cut.key.scope.enclosing.IsSuffix second.identity.enclosing) :
    cut.discharges first second = false := by
  simp [CutSite.discharges, different]

theorem positive_sources_have_no_nullable_cut
    {original : Source} {choices : Choices} {oldTree : Padded}
    (cut : CutSite (fun _ => false) original choices oldTree) : False := by
  have impossible := cut.allowsEmpty
  contradiction

/-- The old expansion is source-derived and fully normalized. The new finite
    tree independently re-runs ownership using the ORIGINAL issuance. Exact
    full Binding preservation rejects a schedule that reassigns a logical
    operation to whoever happens to hold its carrier at a proposed new slot. -/
structure WeaveImage (nullable : Address → Bool) (original : Source)
    (choices : Choices) (oldTree newTree : Padded) where
  indexed : IndexedPath nullable original choices oldTree
  mapping : SlotMap
  mapChecked : mapping.check oldTree.layout.eventCount newTree.layout.eventCount = true
  layoutChecked : preserves mapping (layoutRows oldTree 0) (layoutRows newTree 0) = true
  rowsChecked : preserves mapping (selectedRows choices oldTree 0)
    (selectedRows choices newTree 0) = true
  routesChecked : (oldTree.selections choices).Perm (newTree.selections choices)
  normalization : Normalization
  normalized : newTree.normalize original indexed.certificate.originalNormalization.issuance
    choices = some normalization
  path : NormalizedPath
  pathSelected : path ∈ normalization.paths
  bindings : List (Nat × Binding)
  bindingsIndexed : reindex (selectedRows choices newTree 0) path.bindings 0 = some bindings
  bindingsChecked : preserves mapping indexed.bindings bindings = true

/-- This binds every structural checker together. It is still a retrospective
    source correspondence certificate, not permission for an Endpoint call. -/
structure CheckedWeave (nullable : Address → Bool) (original : Source)
    (choices : Choices) (oldTree newTree : Padded) where
  image : WeaveImage nullable original choices oldTree newTree
  cut : CutSite nullable original choices oldTree
  edgesChecked : edgeCheck cut image.mapping newTree = true

theorem static_padding_keeps_its_original_body_origin_and_invocation
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    {event origin offset : Nat} {scope : Instance} {body : Source}
    (present : (event, LayoutToken.dormant scope origin body offset) ∈ layoutRows oldTree 0) :
    (image.mapping.apply event, LayoutToken.dormant scope origin body offset) ∈
      layoutRows newTree 0 := preserves_every_previous_row image.layoutChecked present

theorem a_checked_weave_preserves_original_resource_issuance
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree) :
    image.normalization.issuance = image.indexed.certificate.originalNormalization.issuance :=
  normalized_issuance_is_never_reinferred original
    image.indexed.certificate.originalNormalization.issuance (newTree.selectedSource? choices)
    image.normalization image.normalized

theorem a_checked_weave_keeps_every_selected_origin_and_message
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    {event : Nat} {occurrence : Occurrence}
    (present : (event, occurrence) ∈ selectedRows choices newTree 0) :
    (occurrence.origin, occurrence.message) ∈ original.messageEntries 0 := by
  have old := every_new_row_has_the_same_old_value image.rowsChecked present
  apply derived_selected_messages_have_exact_original_origins
    image.indexed.certificate.derivesOriginal choices occurrence
  rw [← selected_rows_are_exactly_semantic_erasure choices oldTree 0]
  exact List.mem_map.mpr ⟨(image.mapping.original event, occurrence), old, rfl⟩

theorem weave_visit_membership_still_names_the_original_actual_invocation
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    {key : VisitKey} {event : Nat} {occurrence : Occurrence}
    (present : (event, occurrence) ∈ selectedRows choices newTree 0)
    (inside : key.contains occurrence = true) :
    key ∈ selectedVisitKeys choices oldTree := by
  have old := every_new_row_has_the_same_old_value image.rowsChecked present
  exact certified_visit_domain_binds_a_real_selected_invocation
    image.indexed.certificate key (image.mapping.original event) ⟨occurrence, old, inside⟩

theorem no_selected_body_input_can_disappear_during_the_weave
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    {key : VisitKey} {event : Nat} {occurrence : Occurrence} {binding : Binding}
    (selected : (event, occurrence) ∈ selectedRows choices oldTree 0)
    (bound : (event, binding) ∈ image.indexed.bindings)
    (inside : key.contains occurrence = true) :
    (image.mapping.apply event, occurrence) ∈ selectedRows choices newTree 0 ∧
      (image.mapping.apply event, binding) ∈ image.bindings ∧
      key.contains occurrence = true :=
  ⟨preserves_every_previous_row image.rowsChecked selected,
    preserves_every_previous_row image.bindingsChecked bound, inside⟩

def moveCapture (mapping : SlotMap) (point : NullableExpansionGraft.CapturePoint) :
    NullableExpansionGraft.CapturePoint := { point with event := mapping.apply point.event }

theorem a_partial_capture_keeps_its_occurrence_binding_phase_and_producer
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (point : NullableExpansionGraft.CapturePoint) (binding : Binding)
    (selected : (point.event, point.occurrence) ∈ selectedRows choices oldTree 0)
    (bound : (point.event, binding) ∈ image.indexed.bindings) :
    ((moveCapture image.mapping point).event, point.occurrence) ∈ selectedRows choices newTree 0 ∧
      ((moveCapture image.mapping point).event, binding) ∈ image.bindings ∧
      (moveCapture image.mapping point).producer = point.producer ∧
      (moveCapture image.mapping point).ordinal = point.ordinal ∧
      (moveCapture image.mapping point).phase = point.phase ∧
      (moveCapture image.mapping point).occurrence = point.occurrence := by
  exact ⟨preserves_every_previous_row image.rowsChecked selected,
    preserves_every_previous_row image.bindingsChecked bound, rfl, rfl, rfl, rfl⟩

theorem a_nonempty_partial_visit_cannot_be_replaced_by_dormant_padding
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree : Padded} {scope : Instance} {origin : Nat} {body : Source}
    (image : WeaveImage nullable original choices oldTree (.dormant scope origin body))
    {event : Nat} {occurrence : Occurrence}
    (selected : (event, occurrence) ∈ selectedRows choices oldTree 0) : False := by
  have impossible := preserves_every_previous_row image.rowsChecked selected
  simp [selectedRows] at impossible

/- The concrete partial shape is prefix-R ; (independent suffix || real R
   excursion) ; outgoing-R tail. This is a source/ownership regression, not
   an application receipt or Endpoint runtime execution. -/
namespace Example

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .endpoint (key 9)⟩

def prefixMessage : Message := wire 9 2 1
def independentMessage : Message := wire 10 2 2
def tailMessage : Message := wire 9 2 3
def loanMessage : Message := loan 0 1 4
def returnMessage : Message := loan 1 0 5
def body : Source := .seq (.send prefixMessage)
  (.seq (.send independentMessage) (.send tailMessage))
def original : Source := .seq (.roll body)
  (.seq (.send loanMessage) (.send returnMessage))
def nullable (site : Address) : Bool := site == [0]
def choices : Choices := fun _ => .left
def scope : Instance := ⟨[0], []⟩
def visit : VisitKey := ⟨scope, 0⟩
def stamps : List Stamp := [⟨[0], 0⟩]
def prefixOccurrence : Occurrence := ⟨⟨[0, 2, 0], stamps⟩, 0, prefixMessage⟩
def independentOccurrence : Occurrence := ⟨⟨[0, 1, 2, 0], stamps⟩, 1, independentMessage⟩
def tailOccurrence : Occurrence := ⟨⟨[1, 1, 2, 0], stamps⟩, 2, tailMessage⟩
def loanOccurrence : Occurrence := ⟨⟨[0, 1], []⟩, 3, loanMessage⟩
def returnOccurrence : Occurrence := ⟨⟨[1, 1], []⟩, 4, returnMessage⟩
def bodyTree : Padded := .seq (.atom prefixOccurrence)
  (.seq (.atom independentOccurrence) (.atom tailOccurrence))
def continuation : Padded := .seq (.atom loanOccurrence) (.atom returnOccurrence)
def oldTree : Padded := .seq (.visit scope 0 bodyTree) continuation
def newTree : Padded := .seq (.atom prefixOccurrence)
  (.seq (.par (.atom independentOccurrence) continuation) (.atom tailOccurrence))
def mapping : SlotMap := ⟨[0, 1, 4, 2, 3], [0, 1, 3, 4, 2]⟩
def issuance : List Issuance := [⟨key 9, 0⟩]
def oldBindings : List (Nat × Binding) := [
  (0, ⟨prefixMessage, 0, 2⟩), (1, ⟨independentMessage, 10, 2⟩),
  (2, ⟨tailMessage, 0, 2⟩), (3, ⟨loanMessage, 0, 1⟩),
  (4, ⟨returnMessage, 1, 0⟩)]
def newBindings : List (Nat × Binding) := [
  (0, ⟨prefixMessage, 0, 2⟩), (1, ⟨independentMessage, 10, 2⟩),
  (2, ⟨loanMessage, 0, 1⟩), (3, ⟨returnMessage, 1, 0⟩),
  (4, ⟨tailMessage, 0, 2⟩)]
def oldNormalization : Normalization := ⟨issuance, [⟨[], oldBindings⟩]⟩
def newNormalization : Normalization := ⟨issuance, [⟨[], newBindings⟩]⟩

theorem original_derivation : Derives nullable original [] [] 0 oldTree := by
  apply Derives.seq
  · apply Derives.once
    apply Derives.seq
    · exact Derives.send _ _ _ _
    · apply Derives.seq
      · exact Derives.send _ _ _ _
      · exact Derives.send _ _ _ _
  · apply Derives.seq
    · exact Derives.send _ _ _ _
    · exact Derives.send _ _ _ _

def indexed : IndexedPath nullable original choices oldTree where
  certificate := {
    originalNormalization := oldNormalization
    originalAccepted := by decide
    derivesOriginal := original_derivation
    canonical := by simp [oldTree, bodyTree, continuation, Padded.Canonical]
    unique := by decide
    selectedNormalization := oldNormalization
    selectedAccepted := by decide
  }
  path := ⟨[], oldBindings⟩
  selectedPath := by simp [oldNormalization]
  bindings := oldBindings
  checked := by decide

def cut : CutSite nullable original choices oldTree where
  roll := ⟨[0], body, 0⟩
  originalRoll := by decide
  key := visit
  sameSite := rfl
  allowsEmpty := by decide
  actualInvocation := by decide

def image : WeaveImage nullable original choices oldTree newTree where
  indexed := indexed
  mapping := mapping
  mapChecked := by decide
  layoutChecked := by decide
  rowsChecked := by decide
  routesChecked := by simp [oldTree, newTree, bodyTree, continuation, Padded.selections]
  normalization := newNormalization
  normalized := by decide
  path := ⟨[], newBindings⟩
  pathSelected := by simp [newNormalization]
  bindings := newBindings
  bindingsIndexed := by decide
  bindingsChecked := by decide

theorem independent_suffix_can_cross_the_actual_loan_and_return :
    edgeCheck cut mapping newTree = true ∧
      mapping.apply 2 = 4 ∧ mapping.apply 3 = 2 ∧
      ordered (newTree.erase choices) loanOccurrence.identity returnOccurrence.identity = true ∧
      ordered (newTree.erase choices) returnOccurrence.identity tailOccurrence.identity = true ∧
      ordered (newTree.erase choices) independentOccurrence.identity loanOccurrence.identity = false ∧
      ordered (newTree.erase choices) loanOccurrence.identity independentOccurrence.identity = false := by
  decide

def checked : CheckedWeave nullable original choices oldTree newTree :=
  ⟨image, cut, independent_suffix_can_cross_the_actual_loan_and_return.1⟩

theorem complete_body_parallel_with_its_resource_transfer_is_rejected :
    (Padded.par bodyTree continuation).normalize original issuance choices = none := by
  decide

def foreignTree : Padded := .seq (.atom prefixOccurrence)
  (.seq (.atom loanOccurrence) (.seq (.atom independentOccurrence)
    (.seq (.atom tailOccurrence) (.atom returnOccurrence))))
def foreignMapping : SlotMap := ⟨[0, 2, 3, 1, 4], [0, 3, 1, 2, 4]⟩
def foreignBindings : List (Nat × Binding) := [
  (0, ⟨prefixMessage, 0, 2⟩), (1, ⟨loanMessage, 0, 1⟩),
  (2, ⟨independentMessage, 10, 2⟩), (3, ⟨tailMessage, 1, 2⟩),
  (4, ⟨returnMessage, 1, 0⟩)]

/-- Edge classification alone is insufficient: moving the R-carried tail
    inside the excursion would change its physical sender. Exact original
    Binding preservation rejects that candidate even if its abstract owners
    could execute it from another actor. -/
theorem a_tail_while_foreign_cannot_substitute_the_borrower_as_its_sender :
    edgeCheck cut foreignMapping foreignTree = true ∧
      foreignTree.normalize original issuance choices =
        some ⟨issuance, [⟨[], foreignBindings⟩]⟩ ∧
      preserves foreignMapping oldBindings foreignBindings = false := by
  decide

end Example

#print axioms checked_weave_never_aliases_old_positions
#print axioms ordered_checks_the_actual_finite_source
#print axioms a_weave_discharge_is_an_actual_nullable_source_boundary
#print axioms the_same_visit_body_keeps_all_internal_source_edges
#print axioms the_continuation_and_external_predecessors_keep_their_source_edges
#print axioms positive_sources_have_no_nullable_cut
#print axioms a_checked_weave_preserves_original_resource_issuance
#print axioms static_padding_keeps_its_original_body_origin_and_invocation
#print axioms a_checked_weave_keeps_every_selected_origin_and_message
#print axioms weave_visit_membership_still_names_the_original_actual_invocation
#print axioms no_selected_body_input_can_disappear_during_the_weave
#print axioms a_partial_capture_keeps_its_occurrence_binding_phase_and_producer
#print axioms a_nonempty_partial_visit_cannot_be_replaced_by_dormant_padding
#print axioms Example.checked
#print axioms Example.independent_suffix_can_cross_the_actual_loan_and_return
#print axioms Example.complete_body_parallel_with_its_resource_transfer_is_rejected
#print axioms Example.a_tail_while_foreign_cannot_substitute_the_borrower_as_its_sender

end Hibana.NullableExpansionWeave
