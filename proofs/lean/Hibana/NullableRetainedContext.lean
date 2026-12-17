import Hibana.NullableExpansionBinding
import Hibana.NullableExpansionDomain
import Hibana.NullableExpansionGraft

set_option autoImplicit false

/-!
Source-identity adapter for a retained child. This is not a permission to
drop any dependency or to admit a terminal operation. The existing positive
resumption syntax, ownership normalization, source entry/anchor checks and
all actual capture cuts remain additional obligations.

The adapter starts at a selected visit in an original-source derivation.
It binds that visit to its original body/site/origin, derives a new body at
the same site and enclosing context, and keeps every original enclosing
visit identity while assigning the child its own new ordinal. It never
infers context from an origin ordinal, span, actor or completion bit.
-/
namespace Hibana.NullableRetainedContext
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionDomain NullableExpansionGraft

structure VisitRef where
  key : VisitKey
  body : Padded
  deriving Repr, DecidableEq

def selectedVisitRefs (choices : Choices) : Padded → List VisitRef
  | .dormant _ _ _ | .atom _ => []
  | .seq left right | .par left right | .more left right =>
      selectedVisitRefs choices left ++ selectedVisitRefs choices right
  | .route invocation _ left right => match choices invocation with
      | .left => selectedVisitRefs choices left
      | .right => selectedVisitRefs choices right
  | .visit scope ordinal body =>
      ⟨⟨scope, ordinal⟩, body⟩ :: selectedVisitRefs choices body

/-- The body is obtained from the selected source traversal. A matching
    public scope number, source span or normalized actor is insufficient. -/
theorem a_selected_visit_binds_its_original_body_and_full_context
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (choices : Choices) (visit : VisitRef)
    (present : visit ∈ selectedVisitRefs choices tree) :
    ∃ body origin,
      ⟨visit.key.scope.site, body, origin⟩ ∈ sourceRolls source site start ∧
      Derives nullable body (2 :: visit.key.scope.site)
        (⟨visit.key.scope.site, visit.key.ordinal⟩ :: visit.key.scope.enclosing)
        origin visit.body := by
  induction derived with
  | send => simp [selectedVisitRefs] at present
  | seq a b ihl ihr | par a b ihl ihr =>
      rcases List.mem_append.mp present with first | second
      · obtain ⟨body, origin, original, derivedBody⟩ := ihl first
        exact ⟨body, origin, List.mem_append_left _ original, derivedBody⟩
      · obtain ⟨body, origin, original, derivedBody⟩ := ihr second
        exact ⟨body, origin, List.mem_append_right _ original, derivedBody⟩
  | route a b ihl ihr =>
      simp only [selectedVisitRefs] at present
      split at present
      · obtain ⟨body, origin, original, derivedBody⟩ := ihl present
        exact ⟨body, origin, List.mem_append_left _ original, derivedBody⟩
      · obtain ⟨body, origin, original, derivedBody⟩ := ihr present
        exact ⟨body, origin, List.mem_append_right _ original, derivedBody⟩
  | zero => simp [selectedVisitRefs] at present
  | @once body site context start expanded inner ih =>
      rcases List.mem_cons.mp present with own | nested
      · subst visit
        exact ⟨body, start, List.mem_cons_self, inner⟩
      · obtain ⟨child, origin, original, derivedBody⟩ := ih nested
        exact ⟨child, origin, List.mem_cons_of_mem _ original, derivedBody⟩
  | @more body site context start earlier next prior inner ihl ihr =>
      rcases List.mem_append.mp present with previous | added
      · exact ihl previous
      · rcases List.mem_cons.mp added with own | nested
        · subst visit
          exact ⟨body, start, List.mem_cons_self, inner⟩
        · obtain ⟨child, origin, original, derivedBody⟩ := ihr nested
          exact ⟨child, origin, List.mem_cons_of_mem _ original, derivedBody⟩

/-- A genuine selected anchor needs a selected occurrence. An empty or
    dormant subtree cannot supply it merely through positive layout size. -/
structure SelectedAnchor (nullable : Address → Bool) (original : Source)
    (choices : Choices) (tree : Padded) where
  indexed : IndexedPath nullable original choices tree
  visit : VisitRef
  selected : visit ∈ selectedVisitRefs choices tree
  occurrence : Occurrence
  inVisit : occurrence ∈ (visit.body.erase choices).occurrences

theorem a_selected_anchor_has_an_original_body_not_a_padding_placeholder
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (anchor : SelectedAnchor nullable original choices tree) :
    ∃ body origin,
      ⟨anchor.visit.key.scope.site, body, origin⟩ ∈ sourceRolls original [] 0 ∧
      Derives nullable body (2 :: anchor.visit.key.scope.site)
        (⟨anchor.visit.key.scope.site, anchor.visit.key.ordinal⟩ ::
          anchor.visit.key.scope.enclosing) origin anchor.visit.body ∧
      (anchor.visit.body.erase choices).occurrences ≠ [] := by
  obtain ⟨body, origin, originalAt, derived⟩ :=
    a_selected_visit_binds_its_original_body_and_full_context
      anchor.indexed.certificate.derivesOriginal choices anchor.visit anchor.selected
  refine ⟨body, origin, originalAt, derived, ?_⟩
  intro empty
  have present := anchor.inVisit
  rw [empty] at present
  simp at present

/-- This relation is checked against the original source address and every
    enclosing stamp. It is not an interval inclusion or a runtime generation. -/
structure Enclosing (outer : VisitKey) (child : Instance) : Prop where
  source : (2 :: outer.scope.site).IsSuffix child.site
  context : contextAt outer.scope.site child.enclosing =
    some (outer.ordinal, outer.scope.enclosing)

private theorem lookup_skips_strict_descendants
    (site : Address) (inner outer : List Stamp)
    (fresh : ∀ stamp ∈ inner, stamp.site ≠ site) :
    contextAt site (inner ++ outer) = contextAt site outer := by
  induction inner with
  | nil => rfl
  | cons stamp rest ih =>
      have head := fresh stamp List.mem_cons_self
      have tail : ∀ item ∈ rest, item.site ≠ site :=
        fun item present => fresh item (List.mem_cons_of_mem _ present)
      simpa only [List.cons_append, contextAt, head, ite_false] using ih tail

/-- Every new selected child occurrence keeps the exact original outer visit,
    including all stamps outside it. Its physical placement is irrelevant. -/
theorem a_resumed_body_preserves_each_checked_enclosing_visit
    {nullable : Address → Bool} {body : Source} {child : Instance}
    {ordinal origin : Nat} {freshBody : Padded}
    (derived : Derives nullable body (2 :: child.site)
      (⟨child.site, ordinal⟩ :: child.enclosing) origin freshBody)
    (choices : Choices) (outer : VisitKey) (enclosing : Enclosing outer child)
    (occurrence : Occurrence)
    (present : occurrence ∈ (freshBody.erase choices).occurrences) :
    outer.contains occurrence = true := by
  have actual := derived_occurrences_extend_the_actual_source_and_context
    derived choices occurrence present
  obtain ⟨sourceInner, sourceAt⟩ := actual.sourceSuffix
  obtain ⟨contextInner, contextAtEq, longer⟩ := actual.contextSuffix
  obtain ⟨path, sourceChild⟩ := enclosing.source
  have shorter : outer.scope.site.length < child.site.length := by
    have lengths := congrArg List.length sourceChild
    simp only [List.length_append, List.length_cons] at lengths
    omega
  have sourceBound : (2 :: outer.scope.site).IsSuffix occurrence.identity.site := by
    refine ⟨sourceInner ++ [2] ++ path, ?_⟩
    rw [sourceAt, ← sourceChild]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have noShadow : ∀ stamp ∈ contextInner, stamp.site ≠ outer.scope.site := by
    intro stamp member same
    have bound := longer stamp member
    rw [same] at bound
    simp only [List.length_cons] at bound
    omega
  have childDifferent : child.site ≠ outer.scope.site := by
    intro same
    rw [same] at shorter
    omega
  have exactContext : contextAt outer.scope.site occurrence.identity.enclosing =
      some (outer.ordinal, outer.scope.enclosing) := by
    rw [contextAtEq, lookup_skips_strict_descendants _ _ _ noShadow]
    simpa only [contextAt, childDifferent, ite_false] using enclosing.context
  simp [VisitKey.contains, sourceBound, exactContext]

/-- Recovering an outer identity never reuses a child's earlier visit. This
    distinction is required when an old receipt and a new foreign acceptance
    have the same original event ordinal. -/
theorem different_child_visits_cannot_share_a_full_occurrence_identity
    {nullable : Address → Bool} {body : Source} {scope : Instance}
    {oldOrdinal newOrdinal origin : Nat} {oldBody newBody : Padded}
    (oldDerived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, oldOrdinal⟩ :: scope.enclosing) origin oldBody)
    (newDerived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, newOrdinal⟩ :: scope.enclosing) origin newBody)
    (different : oldOrdinal ≠ newOrdinal) (choices : Choices)
    (oldOccurrence newOccurrence : Occurrence)
    (oldPresent : oldOccurrence ∈ (oldBody.erase choices).occurrences)
    (newPresent : newOccurrence ∈ (newBody.erase choices).occurrences) :
    oldOccurrence.identity ≠ newOccurrence.identity := by
  intro sameIdentity
  have oldInside := every_selected_body_occurrence_is_in_its_exact_visit_domain
    oldDerived choices oldOccurrence oldPresent
  have newInside := every_selected_body_occurrence_is_in_its_exact_visit_domain
    newDerived choices newOccurrence newPresent
  have oldAtNew : (VisitKey.mk scope oldOrdinal).contains newOccurrence = true := by
    simpa only [VisitKey.contains, sameIdentity] using oldInside
  have sameKey := one_occurrence_has_only_one_visit_at_a_given_source_site
    ⟨scope, oldOrdinal⟩ ⟨scope, newOrdinal⟩ newOccurrence rfl oldAtNew newInside
  exact different (congrArg VisitKey.ordinal sameKey)

/-- The source-identity result composes with the existing full-row insertion
    check. Accepted and committed record identities and phases stay unchanged. -/
theorem recovering_context_does_not_rewrite_previous_capture_points
    (insertion : Insertion) (oldRows newRows : Rows)
    (checked : preservesRows insertion oldRows newRows = true)
    (point : CapturePoint) (supported : point.supported oldRows) :
    atRow newRows (point.relocate insertion).event = some point.occurrence ∧
      (point.relocate insertion).producer = point.producer ∧
      (point.relocate insertion).ordinal = point.ordinal ∧
      (point.relocate insertion).occurrence = point.occurrence ∧
      (point.relocate insertion).phase = point.phase :=
  accepted_or_committed_capture_keeps_exact_identity_and_payload
    insertion oldRows newRows checked point supported

namespace Example
def outer : VisitKey := ⟨⟨[], []⟩, 7⟩
def child : Instance := ⟨[0, 2], [⟨[], 7⟩]⟩
def trial : Message := ⟨⟨0, 13⟩, ⟨0, 12⟩, 101, .wire 0⟩
def old : Occurrence := ⟨⟨[2, 0, 2], [⟨[0, 2], 4⟩, ⟨[], 7⟩]⟩, 5, trial⟩
def fresh : Occurrence := ⟨⟨[2, 0, 2], [⟨[0, 2], 5⟩, ⟨[], 7⟩]⟩, 5, trial⟩

theorem same_original_event_keeps_outer_but_not_old_child_identity :
    old.origin = fresh.origin ∧ outer.contains old = true ∧ outer.contains fresh = true ∧
      (VisitKey.mk child 4).contains old = true ∧
      (VisitKey.mk child 4).contains fresh = false ∧
      (VisitKey.mk child 5).contains fresh = true ∧
      (VisitKey.mk ⟨[], []⟩ 8).contains fresh = false := by decide
end Example

#print axioms a_selected_visit_binds_its_original_body_and_full_context
#print axioms a_selected_anchor_has_an_original_body_not_a_padding_placeholder
#print axioms a_resumed_body_preserves_each_checked_enclosing_visit
#print axioms different_child_visits_cannot_share_a_full_occurrence_identity
#print axioms recovering_context_does_not_rewrite_previous_capture_points
#print axioms Example.same_original_event_keeps_outer_but_not_old_child_identity

end Hibana.NullableRetainedContext
