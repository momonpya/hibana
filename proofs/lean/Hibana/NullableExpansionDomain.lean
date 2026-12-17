import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.NullableExpansionDomain
open EndpointDelegation NullableExpansion NullableExpansionAdapter

/-- Actual descendants keep the source address suffix and add only stamps
    from original roll sites at or below that address. -/
structure Extends (site : Address) (context : List Stamp) (occurrence : Occurrence) : Prop where
  sourceSuffix : ∃ inner, occurrence.identity.site = inner ++ site
  contextSuffix : ∃ inner, occurrence.identity.enclosing = inner ++ context ∧
    ∀ stamp ∈ inner, site.length ≤ stamp.site.length

private theorem child_extends_parent
    {site : Address} {context : List Stamp} {occurrence : Occurrence} {edge : Nat}
    (inside : Extends (edge :: site) context occurrence) : Extends site context occurrence := by
  obtain ⟨sourceInner, sourceAt⟩ := inside.sourceSuffix
  obtain ⟨contextInner, contextAt, bound⟩ := inside.contextSuffix
  refine ⟨⟨sourceInner ++ [edge], ?_⟩, ⟨contextInner, contextAt, ?_⟩⟩
  · simpa only [List.append_assoc, List.singleton_append] using sourceAt
  · intro stamp present
    have longer := bound stamp present
    simp only [List.length_cons] at longer
    omega

private theorem entered_body_extends_parent
    {site : Address} {context : List Stamp} {occurrence : Occurrence} {ordinal : Nat}
    (inside : Extends (2 :: site) (⟨site, ordinal⟩ :: context) occurrence) :
    Extends site context occurrence := by
  obtain ⟨sourceInner, sourceAt⟩ := inside.sourceSuffix
  obtain ⟨contextInner, contextAt, bound⟩ := inside.contextSuffix
  refine ⟨⟨sourceInner ++ [2], ?_⟩,
    ⟨contextInner ++ [⟨site, ordinal⟩], ?_, ?_⟩⟩
  · simpa only [List.append_assoc, List.singleton_append] using sourceAt
  · simpa only [List.append_assoc, List.singleton_append] using contextAt
  · intro stamp present
    rcases List.mem_append.mp present with nested | current
    · have longer := bound stamp nested
      simp only [List.length_cons] at longer
      omega
    · have equal := List.mem_singleton.mp current
      subst stamp
      exact Nat.le_refl _

theorem derived_occurrences_extend_the_actual_source_and_context
    {nullable : Address → Bool} {source : Source} {site : Address} {context : List Stamp}
    {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) (choices : Choices) :
    ∀ occurrence ∈ (tree.erase choices).occurrences, Extends site context occurrence := by
  induction derived with
  | send message site context start =>
      intro occurrence present
      have same := List.mem_singleton.mp present
      subst occurrence
      exact ⟨⟨[], rfl⟩, ⟨[], rfl, by simp⟩⟩
  | seq a b ihl ihr | par a b ihl ihr =>
      intro occurrence present
      rcases List.mem_append.mp present with left | right
      · exact child_extends_parent (ihl occurrence left)
      · exact child_extends_parent (ihr occurrence right)
  | route a b ihl ihr =>
      intro occurrence present
      simp only [Padded.erase] at present
      split at present
      · exact child_extends_parent (ihl occurrence present)
      · exact child_extends_parent (ihr occurrence present)
  | zero => simp [Padded.erase, Expansion.occurrences]
  | once inner ih =>
      intro occurrence present
      exact entered_body_extends_parent (ih occurrence present)
  | more prior inner ihl ihr =>
      intro occurrence present
      rcases List.mem_append.mp present with earlier | next
      · exact ihl occurrence earlier
      · exact entered_body_extends_parent (ihr occurrence next)

private theorem context_lookup_skips_only_foreign_source_sites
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

/-- Completeness is essential: the checked domain cannot omit a real incoming
    body operation by inventing a narrow predicate. Every selected message of
    the original-derived visit body is included, including nested visits. -/
theorem every_selected_body_occurrence_is_in_its_exact_visit_domain
    {nullable : Address → Bool} {body : Source} {scope : Instance} {ordinal start : Nat}
    {tree : Padded}
    (derived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, ordinal⟩ :: scope.enclosing) start tree)
    (choices : Choices) (occurrence : Occurrence)
    (present : occurrence ∈ (tree.erase choices).occurrences) :
    (VisitKey.mk scope ordinal).contains occurrence = true := by
  have descendant := derived_occurrences_extend_the_actual_source_and_context derived choices occurrence present
  obtain ⟨sourceInner, sourceAt⟩ := descendant.sourceSuffix
  obtain ⟨contextInner, contextAtEq, longer⟩ := descendant.contextSuffix
  have sourceBound : (2 :: scope.site).IsSuffix occurrence.identity.site :=
    ⟨sourceInner, sourceAt.symm⟩
  have fresh : ∀ stamp ∈ contextInner, stamp.site ≠ scope.site := by
    intro stamp member same
    have lengthAt := longer stamp member
    have equalLength := congrArg List.length same
    simp only [List.length_cons] at lengthAt
    omega
  have exactContext : contextAt scope.site occurrence.identity.enclosing =
      some (ordinal, scope.enclosing) := by
    rw [contextAtEq, context_lookup_skips_only_foreign_source_sites _ _ _ fresh]
    simp [contextAt]
  simp [VisitKey.contains, sourceBound, exactContext]

theorem every_selected_body_layout_row_is_covered
    {nullable : Address → Bool} {body : Source} {scope : Instance} {ordinal start layoutStart : Nat}
    {tree : Padded}
    (derived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, ordinal⟩ :: scope.enclosing) start tree)
    (choices : Choices) (slot : Nat) (occurrence : Occurrence)
    (present : (slot, occurrence) ∈ selectedRows choices tree layoutStart) :
    (VisitKey.mk scope ordinal).contains occurrence = true := by
  apply every_selected_body_occurrence_is_in_its_exact_visit_domain derived choices occurrence
  rw [← selected_rows_are_exactly_semantic_erasure choices tree layoutStart]
  exact List.mem_map.mpr ⟨(slot, occurrence), present, rfl⟩

#print axioms derived_occurrences_extend_the_actual_source_and_context
#print axioms every_selected_body_occurrence_is_in_its_exact_visit_domain
#print axioms every_selected_body_layout_row_is_covered

end Hibana.NullableExpansionDomain
