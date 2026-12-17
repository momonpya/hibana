import Hibana.NullableExpansionWeave
import Hibana.NullableExpansionFirst

set_option autoImplicit false

/-!
Multiple nullable cuts share ONE original source-derived expansion and ONE
two-way checked slot map. They are not sequential rewrites of an already
weakened image. A missing edge needs an actual source-bound invocation in the
finite cut catalogue. The original issuance, full bindings, static padding
and every accepted/committed capture remain those of WeaveImage.

Runtime/capture admission is conjunctive over that catalogue. These theorems
compose the existing cut obligations; they do not replace the owner/transfer
cut or the complete execution checker by a geometry-only result.
-/
namespace Hibana.NullableExpansionWeaveMany
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave

def discharged {nullable : Address → Bool} {original : Source}
    {choices : Choices} {oldTree : Padded}
    (cuts : List (CutSite nullable original choices oldTree))
    (first second : Occurrence) : Bool :=
  cuts.any fun cut => cut.discharges first second

def edgeCheckMany {nullable : Address → Bool} {original : Source}
    {choices : Choices} {oldTree : Padded}
    (cuts : List (CutSite nullable original choices oldTree))
    (mapping : SlotMap) (newTree : Padded) : Bool :=
  (selectedRows choices oldTree 0).all fun first =>
    (selectedRows choices oldTree 0).all fun second =>
      if oldTree.layout.before first.1 second.1 then
        newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) ||
          discharged cuts first.2 second.2
      else true

theorem every_omitted_edge_has_an_actual_original_nullable_invocation
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded} {mapping : SlotMap}
    (cuts : List (CutSite nullable original choices oldTree))
    (checked : edgeCheckMany cuts mapping newTree = true)
    {first second : Nat × Occurrence}
    (one : first ∈ selectedRows choices oldTree 0)
    (two : second ∈ selectedRows choices oldTree 0)
    (oldEdge : oldTree.layout.before first.1 second.1 = true)
    (missing : newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) = false) :
    ∃ cut ∈ cuts,
      cut.roll ∈ sourceRolls original [] 0 ∧ nullable cut.roll.site = true ∧
      cut.key ∈ selectedVisitKeys choices oldTree ∧ cut.discharges first.2 second.2 = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp checked first one) second two
  have omitted : discharged cuts first.2 second.2 = true := by
    simpa [oldEdge, missing] using row
  obtain ⟨cut, member, fact⟩ := List.any_eq_true.mp omitted
  exact ⟨cut, member, cut.originalRoll, cut.allowsEmpty, cut.actualInvocation, fact⟩

theorem an_edge_outside_every_actual_cut_is_retained
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded} {mapping : SlotMap}
    (cuts : List (CutSite nullable original choices oldTree))
    (checked : edgeCheckMany cuts mapping newTree = true)
    {first second : Nat × Occurrence}
    (one : first ∈ selectedRows choices oldTree 0)
    (two : second ∈ selectedRows choices oldTree 0)
    (oldEdge : oldTree.layout.before first.1 second.1 = true)
    (kept : discharged cuts first.2 second.2 = false) :
    newTree.layout.before (mapping.apply first.1) (mapping.apply second.1) = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp checked first one) second two
  simpa [oldEdge, kept] using row

theorem a_cut_for_a_different_visit_cannot_supply_this_discharge
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree : Padded} (cut : CutSite nullable original choices oldTree)
    (first second : Occurrence) (different : cut.key.contains first = false) :
    cut.discharges first second = false := by
  simp [CutSite.discharges, different]

structure CheckedMany (nullable : Address → Bool) (original : Source)
    (choices : Choices) (oldTree newTree : Padded) where
  image : WeaveImage nullable original choices oldTree newTree
  cuts : List (CutSite nullable original choices oldTree)
  distinct : (cuts.map fun cut => cut.key).Nodup
  edgesChecked : edgeCheckMany cuts image.mapping newTree = true

theorem every_cut_uses_the_same_original_source_and_actual_selected_context
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (checked : CheckedMany nullable original choices oldTree newTree)
    (cut : CutSite nullable original choices oldTree) (_member : cut ∈ checked.cuts) :
    cut.roll ∈ sourceRolls original [] 0 ∧ cut.key.scope.site = cut.roll.site ∧
      nullable cut.roll.site = true ∧ cut.key ∈ selectedVisitKeys choices oldTree :=
  ⟨cut.originalRoll, cut.sameSite, cut.allowsEmpty, cut.actualInvocation⟩

theorem multiple_cuts_preserve_the_original_resource_issuance
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (checked : CheckedMany nullable original choices oldTree newTree) :
    checked.image.normalization.issuance =
      checked.image.indexed.certificate.originalNormalization.issuance :=
  a_checked_weave_preserves_original_resource_issuance checked.image

theorem multiple_cuts_do_not_drop_a_partial_body_capture
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (checked : CheckedMany nullable original choices oldTree newTree)
    (point : NullableExpansionGraft.CapturePoint) (binding : Binding)
    (selected : (point.event, point.occurrence) ∈ selectedRows choices oldTree 0)
    (bound : (point.event, binding) ∈ checked.image.indexed.bindings) :
    ((moveCapture checked.image.mapping point).event, point.occurrence) ∈
        selectedRows choices newTree 0 ∧
      ((moveCapture checked.image.mapping point).event, binding) ∈ checked.image.bindings ∧
      (moveCapture checked.image.mapping point).producer = point.producer ∧
      (moveCapture checked.image.mapping point).ordinal = point.ordinal ∧
      (moveCapture checked.image.mapping point).phase = point.phase ∧
      (moveCapture checked.image.mapping point).occurrence = point.occurrence :=
  a_partial_capture_keeps_its_occurrence_binding_phase_and_producer
    checked.image point binding selected bound

/-- The real per-cut admission predicate is supplied by the existing owner,
    input, same-resource return and complete replay checks. No cut may be
    omitted just because another cut accepted this same observation. -/
def allCutsAtEveryPoint {Cut Point : Type}
    (cuts : List Cut) (points : List Point) (admit : Cut → Point → Bool) : Bool :=
  points.all fun point => cuts.all fun cut => admit cut point

theorem a_passed_replay_has_passed_every_individual_cut
    {Cut Point : Type} (cuts : List Cut) (points : List Point)
    (admit : Cut → Point → Bool)
    (checked : allCutsAtEveryPoint cuts points admit = true)
    (cut : Cut) (cutPresent : cut ∈ cuts) (point : Point) (pointPresent : point ∈ points) :
    admit cut point = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked point pointPresent) cut cutPresent

theorem one_rejected_cut_rejects_the_composed_replay
    {Cut Point : Type} (cuts : List Cut) (points : List Point)
    (admit : Cut → Point → Bool)
    (cut : Cut) (cutPresent : cut ∈ cuts) (point : Point) (pointPresent : point ∈ points)
    (rejected : admit cut point = false) :
    allCutsAtEveryPoint cuts points admit = false := by
  cases result : allCutsAtEveryPoint cuts points admit with
  | false => rfl
  | true =>
      have accepted := a_passed_replay_has_passed_every_individual_cut
        cuts points admit result cut cutPresent point pointPresent
      rw [rejected] at accepted
      contradiction

/-- Finite structural locators. Checking must still bind the original Roll
    and actual selected invocation; a slot is not a completed visit anchor. -/
def anchorCandidates (scopes slots : Nat) : List (Nat × Nat) :=
  (List.range scopes).flatMap fun scope =>
    (List.range slots).map fun slot => (scope, slot)

theorem every_bounded_source_scope_and_slot_is_enumerated
    (scopes slots scope slot : Nat) (scopeBound : scope < scopes) (slotBound : slot < slots) :
    (scope, slot) ∈ anchorCandidates scopes slots := by
  apply List.mem_flatMap.mpr
  refine ⟨scope, List.mem_range.mpr scopeBound, ?_⟩
  exact List.mem_map.mpr ⟨slot, List.mem_range.mpr slotBound, rfl⟩

private theorem fixedWidth {α β : Type} (items : List α) (expand : α → List β)
    (width : Nat) (fixed : ∀ item ∈ items, (expand item).length = width) :
    (items.flatMap expand).length = items.length * width := by
  induction items with
  | nil => simp
  | cons item rest ih =>
      have head := fixed item List.mem_cons_self
      have tail : ∀ value ∈ rest, (expand value).length = width :=
        fun value present => fixed value (List.mem_cons_of_mem _ present)
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        head, ih tail, Nat.succ_mul]
      exact Nat.add_comm _ _

theorem the_source_locator_catalogue_has_a_source_derived_finite_bound
    (scopes slots : Nat) :
    (anchorCandidates scopes slots).length = scopes * slots := by
  have total := fixedWidth (List.range scopes)
    (fun scope => (List.range slots).map fun slot => (scope, slot)) slots
    (by intro scope present; simp)
  simpa only [anchorCandidates, List.length_range] using total

/- Two distinct actual source sites. Either single-cut catalogue rejects its
   missing other boundary. The union accepts both discharges, while the
   cross-site order is still retained. This is a structural regression, not
   a runtime permission certificate or fabricated Endpoint trace. -/
namespace Example
private def wire (sender receiver label : Nat) : Message :=
  ⟨⟨0, sender⟩, ⟨0, receiver⟩, label, .wire 0⟩
def m0 := wire 0 1 1
def m1 := wire 1 2 2
def m2 := wire 3 4 3
def m3 := wire 4 5 4
def original : Source := .seq (.roll (.send m0))
  (.seq (.send m1) (.seq (.roll (.send m2)) (.send m3)))
def nullable (site : Address) : Bool := site == [0] || site == [0, 1, 1]
def choices : Choices := fun _ => .left
def firstScope : Instance := ⟨[0], []⟩
def secondScope : Instance := ⟨[0, 1, 1], []⟩
def o0 : Occurrence := ⟨⟨[2, 0], [⟨[0], 0⟩]⟩, 0, m0⟩
def o1 : Occurrence := ⟨⟨[0, 1], []⟩, 1, m1⟩
def o2 : Occurrence := ⟨⟨[2, 0, 1, 1], [⟨[0, 1, 1], 0⟩]⟩, 2, m2⟩
def o3 : Occurrence := ⟨⟨[1, 1, 1], []⟩, 3, m3⟩
def oldTree : Padded := .seq (.visit firstScope 0 (.atom o0))
  (.seq (.atom o1) (.seq (.visit secondScope 0 (.atom o2)) (.atom o3)))
def newTree : Padded := .seq (.seq (.atom o1) (.atom o0))
  (.seq (.atom o3) (.atom o2))
def mapping : SlotMap := ⟨[1, 0, 3, 2], [1, 0, 3, 2]⟩

theorem actual_original_derivation : Derives nullable original [] [] 0 oldTree := by
  apply Derives.seq
  · apply Derives.once
    exact Derives.send _ _ _ _
  · apply Derives.seq
    · exact Derives.send _ _ _ _
    · apply Derives.seq
      · apply Derives.once
        exact Derives.send _ _ _ _
      · exact Derives.send _ _ _ _

def firstCut : CutSite nullable original choices oldTree where
  roll := ⟨[0], .send m0, 0⟩
  originalRoll := by decide
  key := ⟨firstScope, 0⟩
  sameSite := rfl
  allowsEmpty := by decide
  actualInvocation := by decide

def secondCut : CutSite nullable original choices oldTree where
  roll := ⟨[0, 1, 1], .send m2, 2⟩
  originalRoll := by decide
  key := ⟨secondScope, 0⟩
  sameSite := rfl
  allowsEmpty := by decide
  actualInvocation := by decide

theorem one_cut_cannot_silently_remove_the_other_actual_boundary :
    edgeCheckMany [firstCut] mapping newTree = false ∧
      edgeCheckMany [secondCut] mapping newTree = false := by decide

theorem two_checked_actual_cuts_cover_both_boundaries_and_keep_the_external_order :
    edgeCheckMany [firstCut, secondCut] mapping newTree = true ∧
      ([firstCut, secondCut].map fun cut => cut.key).Nodup ∧
      newTree.layout.before (mapping.apply 1) (mapping.apply 2) = true := by decide
end Example

#print axioms every_omitted_edge_has_an_actual_original_nullable_invocation
#print axioms an_edge_outside_every_actual_cut_is_retained
#print axioms a_cut_for_a_different_visit_cannot_supply_this_discharge
#print axioms multiple_cuts_preserve_the_original_resource_issuance
#print axioms multiple_cuts_do_not_drop_a_partial_body_capture
#print axioms a_passed_replay_has_passed_every_individual_cut
#print axioms one_rejected_cut_rejects_the_composed_replay
#print axioms the_source_locator_catalogue_has_a_source_derived_finite_bound
#print axioms Example.actual_original_derivation
#print axioms Example.one_cut_cannot_silently_remove_the_other_actual_boundary
#print axioms Example.two_checked_actual_cuts_cover_both_boundaries_and_keep_the_external_order
end Hibana.NullableExpansionWeaveMany
