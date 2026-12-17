import Hibana.SourceReceiptDependency
import Hibana.NullableExpansionWeaveMany

set_option autoImplicit false

/-!
Factor the original resource-origin argument at a checked final normalization.
This deliberately does not manufacture a SourceOccurrenceTrace for the old
positive source, or add a post-weave all-used-entry guard.

The actual-receipt theorem keeps one explicit adapter obligation: this exact
resource receipt dependency must survive the complete word check, including
its earlier-visit exceptions. A generic ordinary-prefix closure is NOT a
premise. A captured receive is a member of the unchanged interpreted capture
list with the same full occurrence and actual producer/ordinal; SEND_POLL,
publication, an old receipt or an arbitrary Boolean cannot create it.

The source window result concerns the chosen normalized source only. Binding
the derived last handoff to the actual current D Loan requires the separate
same-word occurrence/custody argument. Until that argument is supplied this
module licenses no new runtime refusal, and proves no all-grammar exclusion.
-/
namespace Hibana.NullableWovenReceiptOrigin
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionGraft NullableExpansionWeave

/-- Nonempty selected normalization uses the original inventory and issuance,
    with the exact binding output, even after an allowed nullable weave. -/
theorem selected_normalization_has_its_exact_original_derivation
    (original source : Source) (issuance : List Issuance)
    (normalized : Normalization) (path : NormalizedPath)
    (accepted : normalizeSelected original issuance (some source) = some normalized)
    (selected : path ∈ normalized.paths) :
    ∃ run,
      elaborate original.resources (initialOwners original.resources) [] source 0 = some run ∧
      run.equations.all (equationAccepted issuance) = true ∧
      (run.bindings.mapM fun (event, symbolic) => do
        let binding ← instantiateBinding issuance symbolic
        some (event, binding)) = some path.bindings := by
  unfold normalizeSelected at accepted
  obtain ⟨run, runAt, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  cases solved : run.equations.all (equationAccepted issuance) with
  | false => simp [solved] at remaining
  | true =>
      simp only [solved, Bool.not_true, Bool.false_eq_true, ite_false] at remaining
      obtain ⟨bindings, mapped, same⟩ := Option.bind_eq_some_iff.mp remaining
      cases same
      have samePath := List.mem_singleton.mp selected
      cases samePath
      exact ⟨run, runAt, solved, mapped⟩

theorem a_checked_weave_supplies_that_same_final_derivation
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (source : Source) (sourceAt : newTree.selectedSource? choices = some source) :
    ∃ run,
      elaborate original.resources (initialOwners original.resources) [] source 0 = some run ∧
      run.equations.all
        (equationAccepted image.indexed.certificate.originalNormalization.issuance) = true ∧
      (run.bindings.mapM fun (event, symbolic) => do
        let binding ← instantiateBinding
          image.indexed.certificate.originalNormalization.issuance symbolic
        some (event, binding)) = some image.path.bindings := by
  have accepted := image.normalized
  change normalizeSelected original
    image.indexed.certificate.originalNormalization.issuance
    (newTree.selectedSource? choices) = some image.normalization at accepted
  rw [sourceAt] at accepted
  exact selected_normalization_has_its_exact_original_derivation original source
    image.indexed.certificate.originalNormalization.issuance image.normalization
    image.path accepted image.pathSelected

/-- Alignment checks compact numbers as well as messages. The original
    layout slots are not assumed to equal compact normalization positions. -/
theorem aligned_compact_lookup_is_the_same_list_position
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)}
    {start : Nat} (aligned : Aligned rows bindings start output) (position : Nat) :
    bindings.find? (fun row => row.1 == start + position) = bindings[position]? := by
  induction aligned generalizing position with
  | nil => rfl
  | @cons slot event start occurrence binding rows bindings output index message rest ih =>
      subst event
      cases position with
      | zero =>
          have matched : (start == start + 0) = true := decide_eq_true (Eq.refl start)
          rw [List.find?_cons, matched]
          rfl
      | succ position =>
          have different : start ≠ start + (position + 1) :=
            Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos position))
          have rejected : (start == start + (position + 1)) = false :=
            decide_eq_false different
          rw [List.find?_cons, rejected, List.getElem?_cons_succ]
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih position

theorem an_aligned_compact_binding_keeps_its_layout_slot_and_occurrence
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)}
    {start : Nat} (aligned : Aligned rows bindings start output)
    (position : Nat) (binding : Binding)
    (atPosition : bindings[position]? = some (start + position, binding)) :
    ∃ slot occurrence,
      rows[position]? = some (slot, occurrence) ∧
      (slot, binding) ∈ output ∧ binding.message = occurrence.message := by
  induction aligned generalizing position with
  | nil => simp at atPosition
  | @cons slot event start occurrence headBinding rows bindings output index message rest ih =>
      subst event
      cases position with
      | zero =>
          have same : headBinding = binding := by simpa using atPosition
          subst headBinding
          exact ⟨slot, occurrence, rfl, List.mem_cons_self, message⟩
      | succ position =>
          have next : bindings[position]? = some (start + 1 + position, binding) := by
            simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using atPosition
          obtain ⟨found, actual, rowAt, present, same⟩ := ih position next
          exact ⟨found, actual, rowAt, List.mem_cons_of_mem _ present, same⟩

/-- Proof interpretation of the actual decoded capture, after its existing
    checked all-slot transport into this one layout. This does not append a
    record. Producer, ordinal and full Instance belong to `point` itself. -/
def CapturedReceipt (rows : List (Nat × Occurrence))
    (captures : List CapturePoint) (compact : Nat) : Prop :=
  ∃ slot occurrence point,
    rows[compact]? = some (slot, occurrence) ∧ point ∈ captures ∧
    point.event = slot ∧ point.occurrence = occurrence ∧
    point.phase = .committed .receive

/-- An actual receipt selected through a checked compact/layout alignment
    keeps its full original source message and full-key endpoint payload. -/
theorem a_captured_woven_transfer_keeps_its_original_full_key
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (captures : List CapturePoint) (event : Nat) (binding : Binding) (key : EndpointKey)
    (located : image.path.bindings.find? (fun row => row.1 == event) = some (event, binding))
    (payload : binding.message.payload = .endpoint key)
    (received : CapturedReceipt (selectedRows choices newTree 0) captures event) :
    ∃ point ∈ captures,
      point.phase = .committed .receive ∧
      point.occurrence.message.payload = .endpoint key ∧
      (point.occurrence.origin, point.occurrence.message) ∈ original.messageEntries 0 ∧
      (point.event, point.occurrence) ∈ selectedRows choices newTree 0 := by
  have aligned := checked_reindex_is_exact_alignment _ _ _ _ image.bindingsIndexed
  have lookup := aligned_compact_lookup_is_the_same_list_position aligned event
  simp only [Nat.zero_add] at lookup
  have atPosition : image.path.bindings[event]? = some (0 + event, binding) := by
    simpa only [Nat.zero_add] using lookup.symm.trans located
  obtain ⟨slot, occurrence, rowAt, _, message⟩ :=
    an_aligned_compact_binding_keeps_its_layout_slot_and_occurrence
      aligned event binding atPosition
  obtain ⟨actualSlot, actualOccurrence, point, actualAt, present, sameSlot, sameOccurrence, phase⟩ := received
  have sameRow := Option.some.inj (rowAt.symm.trans actualAt)
  cases sameRow
  have selected : (point.event, point.occurrence) ∈ selectedRows choices newTree 0 := by
    rw [sameSlot, sameOccurrence]
    exact List.mem_of_getElem? rowAt
  refine ⟨point, present, phase, ?_,
    a_checked_weave_keeps_every_selected_origin_and_message image selected, selected⟩
  rw [sameOccurrence, ← message]
  exact payload

/-- The lower resource-origin theorem gives a last symbolic transfer. Only
    its exact receiver dependency is required here; earlier-visit exceptions
    must be shown not to waive that dependency by the concrete adapter. -/
theorem an_unwaived_noninitial_carrier_has_its_captured_last_handoff
    {source : Source} {resources : List EndpointKey} {owners : OwnerMap}
    {path : List Selection} {run : Elaboration} {issuance : List Issuance}
    {index event : Nat} {symbolic : SymbolicBinding} {binding : Binding}
    {bindings : List (Nat × Binding)} {key : EndpointKey} {side : Side} {action : Action}
    {rows : List (Nat × Occurrence)} {captures : List CapturePoint}
    (accepted : elaborate resources owners path source 0 = some run)
    (present : run.bindings[index]? = some (event, symbolic))
    (instantiated : instantiateBinding issuance symbolic = some binding)
    (solved : run.equations.all (equationAccepted issuance) = true)
    (mapped : (run.bindings.mapM fun (atEvent, item) => do
      let actual ← instantiateBinding issuance item
      some (atEvent, actual)) = some bindings)
    (required : match side with
      | .receive => symbolic.message.receiver = key
      | .send => symbolic.message.sender = key ∨ symbolic.message.payload = .endpoint key
      | .local => symbolic.message.sender = key)
    (decoded : action? bindings ⟨event, side⟩ = some action)
    (noninitial : instantiate issuance (owners key) ≠ some action.actor)
    (respected : ∀ previous previousBinding beforeAction,
      bindings.find? (fun row => row.1 == previous) = some (previous, previousBinding) →
      previousBinding.message.payload = .endpoint key →
      action? bindings ⟨previous, .receive⟩ = some beforeAction →
      beforeAction.actor = action.actor →
      SourcePointEdge source bindings (.committed ⟨previous, .receive⟩)
        (ActionId.entryPoint ⟨event, side⟩) →
      CapturedReceipt rows captures previous) :
    ∃ previous previousBinding beforeAction earlier symbolicPrevious later,
      bindings.find? (fun row => row.1 == previous) = some (previous, previousBinding) ∧
      previousBinding.message.payload = .endpoint key ∧
      action? bindings ⟨previous, .receive⟩ = some beforeAction ∧
      beforeAction.actor = action.actor ∧
      precedes source bindings ⟨previous, .receive⟩ ⟨event, side⟩ = true ∧
      run.bindings.take index = earlier ++ (previous, symbolicPrevious) :: later ∧
      symbolicPrevious.message.payload = .endpoint key ∧
      (∀ row ∈ later, row.2.message.payload ≠ .endpoint key) ∧
      instantiateBinding issuance symbolicPrevious = some previousBinding ∧
      CapturedReceipt rows captures previous := by
  rcases accepted_resource_action_has_initial_authority_or_a_receipt_dependency
      accepted present instantiated solved mapped required decoded with
    ⟨initialActor, issued, sameActor, _⟩ |
    ⟨previous, previousBinding, beforeAction, located, payload, receiveAt, sameActor,
      _, before, edge, earlier, symbolicPrevious, later, shape, transferred,
      untouched, previousAt⟩
  · exact False.elim (noninitial (by simpa only [sameActor] using issued))
  · exact ⟨previous, previousBinding, beforeAction, earlier, symbolicPrevious, later,
      located, payload, receiveAt, sameActor, before, shape, transferred, untouched,
      previousAt, respected previous previousBinding beforeAction located payload
        receiveAt sameActor edge⟩

/-- Once the last handoff is identified with the actual current loan, a
    distinct later transfer of that same full key cannot precede its target.
    This is the original normalized-source interval theorem, not a live-owner
    condition and not a claim that the target uses every key at this instant. -/
theorem a_following_same_key_handoff_stays_after_the_last_receipt_target
    {source : Source} {resources : List EndpointKey} {owners : OwnerMap}
    {path : List Selection} {run : Elaboration} {index target current following : Nat}
    {targetBinding nextBinding previous : SymbolicBinding} {key : EndpointKey}
    {earlier later : List (Nat × SymbolicBinding)}
    (accepted : elaborate resources owners path source 0 = some run)
    (targetAt : run.bindings[index]? = some (target, targetBinding))
    (shape : run.bindings.take index = earlier ++ (current, previous) :: later)
    (payload : previous.message.payload = .endpoint key)
    (untouched : ∀ row ∈ later, row.2.message.payload ≠ .endpoint key)
    (nextAt : (following, nextBinding) ∈ run.bindings)
    (nextPayload : nextBinding.message.payload = .endpoint key)
    (used : targetBinding.message.sender = key ∨ targetBinding.message.receiver = key ∨
      targetBinding.message.payload = .endpoint key)
    (sameWindow : source.before current following = true)
    (different : following ≠ target) :
    source.before target following = true := by
  have forward := source_order_strictly_increases_event sameWindow
  rcases a_resource_handoff_is_outside_its_last_receipt_to_target_interval
      accepted targetAt shape payload untouched nextAt nextPayload used with
    before | same | same | after
  · have reverse := source_order_strictly_increases_event before
    omega
  · omega
  · exact False.elim (different same)
  · exact after

#print axioms selected_normalization_has_its_exact_original_derivation
#print axioms a_checked_weave_supplies_that_same_final_derivation
#print axioms aligned_compact_lookup_is_the_same_list_position
#print axioms an_aligned_compact_binding_keeps_its_layout_slot_and_occurrence
#print axioms a_captured_woven_transfer_keeps_its_original_full_key
#print axioms an_unwaived_noninitial_carrier_has_its_captured_last_handoff
#print axioms a_following_same_key_handoff_stays_after_the_last_receipt_target
end Hibana.NullableWovenReceiptOrigin
