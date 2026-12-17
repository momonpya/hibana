import Hibana.NullableExpansionGraft
import Hibana.NullableExpansionDomain

set_option autoImplicit false

namespace Hibana.NullableExpansionFirst
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionGraft NullableExpansionDomain

/- Representation correspondence for a fresh first visit. The old Dormant
   node stays in the positive layout. `more` appends a new body, whose actual
   visit ordinal is zero because the old node contains no semantic visit.
   This does not authorize the insertion cut or any Endpoint operation. -/

def encodedFirst (scope : Instance) (origin : Nat) (body : Source)
    (fresh : Padded) : Padded :=
  .more (.dormant scope origin body) (.visit scope 0 fresh)

theorem encoding_is_derived_from_the_same_original_nullable_roll
    {nullable : Address → Bool} {body : Source} {scope : Instance}
    {origin : Nat} {fresh : Padded}
    (allowed : nullable scope.site = true)
    (derived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, 0⟩ :: scope.enclosing) origin fresh) :
    Derives nullable (.roll body) scope.site scope.enclosing origin
      (encodedFirst scope origin body fresh) := by
  simpa [encodedFirst, Padded.nextVisit] using
    (Derives.more (Derives.zero (body := body) (start := origin) allowed) derived)

theorem old_padding_remains_and_the_fresh_layout_is_separate
    (scope : Instance) (origin : Nat) (body : Source) (fresh : Padded) :
    (encodedFirst scope origin body fresh).layout = .seq body fresh.layout ∧
    (encodedFirst scope origin body fresh).layout.eventCount =
      body.eventCount + fresh.layout.eventCount ∧
    0 < body.eventCount := by
  exact ⟨rfl, rfl, original_source_is_positive body⟩

theorem zero_then_first_selects_only_fresh_layout_rows
    (scope : Instance) (origin start : Nat) (body : Source)
    (fresh : Padded) (choices : Choices) :
    selectedRows choices (encodedFirst scope origin body fresh) start =
      selectedRows choices fresh (start + body.eventCount) := by
  rfl

theorem a_real_first_body_is_canonical_and_an_empty_extra_body_is_not
    (scope : Instance) (origin : Nat) (body : Source)
    (fresh : Padded) (choices : Choices) :
    (encodedFirst scope origin body fresh).Canonical choices ↔
      fresh.Canonical choices ∧ (fresh.erase choices).occurrences ≠ [] := by
  simp [encodedFirst, Padded.Canonical, Padded.erase]

theorem dormant_has_no_active_ordinal_or_completion_anchor
    (scope : Instance) (origin : Nat) (body : Source) (choices : Choices)
    (actor : Nat) (committed : ActionId → Bool) :
    (Padded.dormant scope origin body).nextVisit scope = 0 ∧
    (Padded.dormant scope origin body).activeVisits choices = [] ∧
    selectedRows choices (.dormant scope origin body) 0 = [] ∧
    ¬ visitCredit [] actor committed := by
  exact ⟨rfl, rfl,
    (dormant_padding_never_supplies_a_completion_anchor
      scope origin body choices actor committed).1,
    (dormant_padding_never_supplies_a_completion_anchor
      scope origin body choices actor committed).2⟩

theorem every_first_row_uses_the_original_scope_and_actual_zero_ordinal
    {nullable : Address → Bool} {body : Source} {scope : Instance}
    {origin start slot : Nat} {fresh : Padded}
    (derived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, 0⟩ :: scope.enclosing) origin fresh)
    (choices : Choices) (occurrence : Occurrence)
    (present : (slot, occurrence) ∈
      selectedRows choices (encodedFirst scope origin body fresh) start) :
    (VisitKey.mk scope 0).contains occurrence = true := by
  rw [zero_then_first_selects_only_fresh_layout_rows] at present
  exact every_selected_body_layout_row_is_covered derived choices slot occurrence present

theorem the_encoding_uses_the_existing_original_issuance_check
    (original body : Source) (issuance : List Issuance) (scope : Instance)
    (origin : Nat) (fresh : Padded) (choices : Choices) :
    (encodedFirst scope origin body fresh).normalize original issuance choices =
      fresh.normalize original issuance choices := by
  simp [encodedFirst, Padded.normalize, Padded.selectedSource?, combineSeq]

/- Full integration still requires FreshVisit.noOldIdentity, exact preserved
   selected bindings and captures, owner-entry/cut legality, and complete replay.
   In particular, finding a Dormant descendant of an already active More is not
   an encoding of an unused invocation. The Rust builder must match the whole
   original Roll subtree as Dormant, not select a padding descendant by span. -/

#print axioms encoding_is_derived_from_the_same_original_nullable_roll
#print axioms old_padding_remains_and_the_fresh_layout_is_separate
#print axioms zero_then_first_selects_only_fresh_layout_rows
#print axioms a_real_first_body_is_canonical_and_an_empty_extra_body_is_not
#print axioms dormant_has_no_active_ordinal_or_completion_anchor
#print axioms every_first_row_uses_the_original_scope_and_actual_zero_ordinal
#print axioms the_encoding_uses_the_existing_original_issuance_check

end Hibana.NullableExpansionFirst
