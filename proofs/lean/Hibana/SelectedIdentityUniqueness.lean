import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.SelectedIdentityUniqueness
open EndpointDelegation NullableExpansion NullableExpansionAdapter

theorem equal_length_suffixes_are_equal {α : Type} {left right whole : List α}
    (one : left.IsSuffix whole) (two : right.IsSuffix whole)
    (length : left.length = right.length) : left = right := by
  rcases List.suffix_or_suffix_of_suffix one two with before | after
  · exact before.eq_of_length length
  · exact (after.eq_of_length length.symm).symm

/-- Derivations retain the exact structural site and outer visit context. -/
theorem derived_occurrence_keeps_site_and_context
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) :
    ∀ choices event, event ∈ (tree.erase choices).occurrences →
      site.IsSuffix event.identity.site ∧ context.IsSuffix event.identity.enclosing := by
  induction derived with
  | send message site context start =>
      intro choices event selected
      have same := List.mem_singleton.mp selected
      subst event
      exact ⟨List.suffix_refl _, List.suffix_refl _⟩
  | seq first second ihl ihr | par first second ihl ihr =>
      intro choices event selected
      rcases List.mem_append.mp selected with left | right
      · have found := ihl choices event left
        exact ⟨(List.suffix_cons 0 _).trans found.1, found.2⟩
      · have found := ihr choices event right
        exact ⟨(List.suffix_cons 1 _).trans found.1, found.2⟩
  | @route _resolver _left _right routeSite routeContext _start _first _second _a _b ihl ihr =>
      intro choices event selected
      cases chosen : choices ⟨routeSite, routeContext⟩ with
      | left =>
          simp only [Padded.erase, chosen] at selected
          have found := ihl choices event selected
          exact ⟨(List.suffix_cons 0 _).trans found.1, found.2⟩
      | right =>
          simp only [Padded.erase, chosen] at selected
          have found := ihr choices event selected
          exact ⟨(List.suffix_cons 1 _).trans found.1, found.2⟩
  | zero allowed =>
      intro choices event selected
      simp [Padded.erase, Expansion.occurrences] at selected
  | once inner ih =>
      intro choices event selected
      have found := ih choices event selected
      exact ⟨(List.suffix_cons 2 _).trans found.1,
        (List.suffix_cons _ _).trans found.2⟩
  | more prior inner ihl ihr =>
      intro choices event selected
      rcases List.mem_append.mp selected with old | new
      · exact ihl choices event old
      · have found := ihr choices event new
        exact ⟨(List.suffix_cons 2 _).trans found.1,
          (List.suffix_cons _ _).trans found.2⟩

theorem different_source_children_have_distinct_identities
    {nullable : Address → Bool} {left right : Source} {site : Address}
    {leftContext rightContext : List Stamp} {leftStart rightStart : Nat}
    {first second : Padded}
    (one : Derives nullable left (0 :: site) leftContext leftStart first)
    (two : Derives nullable right (1 :: site) rightContext rightStart second)
    (choices : Choices) :
    ∀ a ∈ (first.erase choices).identities,
      ∀ b ∈ (second.erase choices).identities, a ≠ b := by
  intro a presentA b presentB same
  obtain ⟨eventA, selectedA, rfl⟩ := List.mem_map.mp presentA
  obtain ⟨eventB, selectedB, rfl⟩ := List.mem_map.mp presentB
  have leftSuffix := (derived_occurrence_keeps_site_and_context one choices eventA selectedA).1
  have rightSuffix := (derived_occurrence_keeps_site_and_context two choices eventB selectedB).1
  rw [congrArg Instance.site same] at leftSuffix
  have impossible := equal_length_suffixes_are_equal leftSuffix rightSuffix rfl
  cases impossible

/-- A Roll occurrence carries an exact outer visit stamp strictly below the
    unchanged nextVisit counter, even under further nested visits. -/
theorem original_roll_stamps_are_below_next_visit
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) :
    ∀ body, source = .roll body → ∀ choices event,
      event ∈ (tree.erase choices).occurrences →
      ∃ visit, visit < tree.nextVisit ⟨site, context⟩ ∧
        (⟨site, visit⟩ :: context).IsSuffix event.identity.enclosing := by
  induction derived with
  | send => intro body impossible; cases impossible
  | seq => intro body impossible; cases impossible
  | par => intro body impossible; cases impossible
  | route => intro body impossible; cases impossible
  | zero allowed =>
      intro body same choices event selected
      simp [Padded.erase, Expansion.occurrences] at selected
  | once inner _ih =>
      intro body same choices event selected
      have found := (derived_occurrence_keeps_site_and_context inner choices event selected).2
      refine ⟨0, ?_, found⟩
      simp only [Padded.nextVisit, ite_true]
      omega
  | more prior inner ihl _ihr =>
      intro body same choices event selected
      rcases List.mem_append.mp selected with old | new
      · obtain ⟨visit, bound, suffix⟩ := ihl body same choices event old
        refine ⟨visit, ?_, suffix⟩
        simp only [Padded.nextVisit]
        omega
      · have found := (derived_occurrence_keeps_site_and_context inner choices event new).2
        refine ⟨_, ?_, found⟩
        simp only [Padded.nextVisit, ite_true]
        omega

theorem the_actual_next_visit_has_no_prior_selected_identity
    {nullable : Address → Bool} {body : Source} {site : Address}
    {context : List Stamp} {start : Nat} {earlier next : Padded}
    (prior : Derives nullable (.roll body) site context start earlier)
    (later : Derives nullable body (2 :: site)
      (⟨site, earlier.nextVisit ⟨site, context⟩⟩ :: context) start next)
    (choices : Choices) :
    ∀ a ∈ (earlier.erase choices).identities,
      ∀ b ∈ (next.erase choices).identities, a ≠ b := by
  intro a presentA b presentB same
  obtain ⟨eventA, selectedA, rfl⟩ := List.mem_map.mp presentA
  obtain ⟨eventB, selectedB, rfl⟩ := List.mem_map.mp presentB
  obtain ⟨visit, bound, oldSuffix⟩ :=
    original_roll_stamps_are_below_next_visit prior body rfl choices eventA selectedA
  have newSuffix := (derived_occurrence_keeps_site_and_context later choices eventB selectedB).2
  rw [congrArg Instance.enclosing same] at oldSuffix
  have sameContexts := equal_length_suffixes_are_equal oldSuffix newSuffix rfl
  have sameStamps := (List.cons.inj sameContexts).1
  have sameVisit := congrArg Stamp.visit sameStamps
  change visit = earlier.nextVisit ⟨site, context⟩ at sameVisit
  omega

/-- Uniqueness is a theorem of actual Derives, not a supplied certificate.
    No Canonical or expanded ownership-normalization hypothesis is needed. -/
theorem every_derivation_has_unique_selected_identities
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) :
    ∀ choices, (tree.erase choices).identities.Nodup := by
  induction derived with
  | send => intro choices; simp [Padded.erase, Expansion.identities, Expansion.occurrences]
  | seq first second ihl ihr | par first second ihl ihr =>
      intro choices
      simp only [Padded.erase, Expansion.identities, Expansion.occurrences, List.map_append]
      exact List.nodup_append.mpr ⟨ihl choices, ihr choices,
        different_source_children_have_distinct_identities first second choices⟩
  | @route _resolver _left _right routeSite routeContext _start _first _second _a _b ihl ihr =>
      intro choices
      cases chosen : choices ⟨routeSite, routeContext⟩ with
      | left => simpa only [Padded.erase, chosen] using ihl choices
      | right => simpa only [Padded.erase, chosen] using ihr choices
  | zero => intro choices; simp [Padded.erase, Expansion.identities, Expansion.occurrences]
  | once inner ih => exact ih
  | more prior inner ihl ihr =>
      intro choices
      simp only [Padded.erase, Expansion.identities, Expansion.occurrences, List.map_append]
      exact List.nodup_append.mpr ⟨ihl choices, ihr choices,
        the_actual_next_visit_has_no_prior_selected_identity prior inner choices⟩

#print axioms derived_occurrence_keeps_site_and_context
#print axioms original_roll_stamps_are_below_next_visit
#print axioms the_actual_next_visit_has_no_prior_selected_identity
#print axioms every_derivation_has_unique_selected_identities

end Hibana.SelectedIdentityUniqueness
