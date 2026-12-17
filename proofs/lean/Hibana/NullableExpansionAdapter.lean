import Hibana.NullableExpansion

set_option autoImplicit false

namespace Hibana.NullableExpansionAdapter
open EndpointDelegation NullableExpansion

/-- Positive-layout positions of selected semantic occurrences. Dormant
    skeletons and unselected route arms still consume immutable layout slots,
    but contribute no row to this list. -/
def selectedRows (choices : Choices) : Padded → Nat → List (Nat × Occurrence)
  | .dormant _ _ _, _ => []
  | .atom occurrence, start => [(start, occurrence)]
  | .seq left right, start | .par left right, start | .more left right, start =>
      selectedRows choices left start ++
        selectedRows choices right (start + left.layout.eventCount)
  | .route invocation _ left right, start => match choices invocation with
      | .left => selectedRows choices left start
      | .right => selectedRows choices right (start + left.layout.eventCount)
  | .visit _ _ body, start => selectedRows choices body start

theorem selected_rows_are_exactly_semantic_erasure (choices : Choices) (tree : Padded)
    (start : Nat) :
    (selectedRows choices tree start).map Prod.snd = (tree.erase choices).occurrences := by
  induction tree generalizing start with
  | dormant => rfl
  | atom => rfl
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp [selectedRows, Padded.erase, Expansion.occurrences, List.map_append, ihl, ihr]
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation <;> simp [selectedRows, Padded.erase, chosen, ihl, ihr]
  | visit invocation ordinal body ih => exact ih start

theorem selected_rows_stay_in_positive_layout (choices : Choices) (tree : Padded)
    (start : Nat) (row : Nat × Occurrence) (present : row ∈ selectedRows choices tree start) :
    start ≤ row.1 ∧ row.1 < start + tree.layout.eventCount := by
  induction tree generalizing start with
  | dormant => simp [selectedRows] at present
  | atom occurrence =>
      have equal := List.mem_singleton.mp present
      subst row
      simp [Padded.layout, Source.eventCount]
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      rcases List.mem_append.mp present with inLeft | inRight
      · have bound := ihl start inLeft
        simp only [Padded.layout, Source.eventCount]
        exact ⟨bound.1, Nat.lt_of_lt_of_le bound.2
          (Nat.add_le_add_left
            (Nat.le_add_right left.layout.eventCount right.layout.eventCount) start)⟩
      · have bound := ihr (start + left.layout.eventCount) inRight
        simp only [Padded.layout, Source.eventCount]
        refine ⟨Nat.le_trans (Nat.le_add_right start left.layout.eventCount) bound.1, ?_⟩
        simpa only [Nat.add_assoc] using bound.2
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation with
      | left =>
          simp only [selectedRows, chosen] at present
          have bound := ihl start present
          simp only [Padded.layout, Source.eventCount]
          exact ⟨bound.1, Nat.lt_of_lt_of_le bound.2
            (Nat.add_le_add_left
              (Nat.le_add_right left.layout.eventCount right.layout.eventCount) start)⟩
      | right =>
          simp only [selectedRows, chosen] at present
          have bound := ihr (start + left.layout.eventCount) present
          simp only [Padded.layout, Source.eventCount]
          refine ⟨Nat.le_trans (Nat.le_add_right start left.layout.eventCount) bound.1, ?_⟩
          simpa only [Nat.add_assoc] using bound.2
  | visit invocation ordinal body ih => exact ih start present

theorem selected_layout_positions_are_unique (choices : Choices) (tree : Padded) (start : Nat) :
    ((selectedRows choices tree start).map Prod.fst).Nodup := by
  induction tree generalizing start with
  | dormant => simp [selectedRows]
  | atom => simp [selectedRows]
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp only [selectedRows, List.map_append]
      apply List.nodup_append.mpr
      refine ⟨ihl start, ihr (start + left.layout.eventCount), ?_⟩
      intro first firstAt second secondAt same
      obtain ⟨leftRow, leftAt, rfl⟩ := List.mem_map.mp firstAt
      obtain ⟨rightRow, rightAt, rfl⟩ := List.mem_map.mp secondAt
      have lb := selected_rows_stay_in_positive_layout choices left start leftRow leftAt
      have rb := selected_rows_stay_in_positive_layout choices right
        (start + left.layout.eventCount) rightRow rightAt
      exact Nat.not_lt_of_ge rb.1 (same ▸ lb.2)
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation <;> simp [selectedRows, chosen, ihl, ihr]
  | visit invocation ordinal body ih => exact ih start

def compactToLayout (choices : Choices) (tree : Padded) (start compact : Nat) : Option Nat :=
  ((selectedRows choices tree start)[compact]?).map Prod.fst

theorem compact_row_lookup_keeps_exact_occurrence (choices : Choices) (tree : Padded)
    (start compact : Nat) :
    ((selectedRows choices tree start)[compact]?).map Prod.snd =
      (tree.erase choices).occurrences[compact]? := by
  rw [← selected_rows_are_exactly_semantic_erasure choices tree start]
  simp

structure VisitKey where
  scope : Instance
  ordinal : Nat
  deriving Repr, DecidableEq

/-- Lookup retains the exact outer context after the matching stamp. It does
    not use an event interval or an arbitrary user-supplied visit tag. -/
def contextAt (site : Address) : List Stamp → Option (Nat × List Stamp)
  | [] => none
  | stamp :: outer =>
      if stamp.site = site then some (stamp.visit, outer) else contextAt site outer

def VisitKey.contains (key : VisitKey) (occurrence : Occurrence) : Bool :=
  decide ((2 :: key.scope.site).IsSuffix occurrence.identity.site) &&
    decide (contextAt key.scope.site occurrence.identity.enclosing =
      some (key.ordinal, key.scope.enclosing))

def visitDomain (key : VisitKey) (choices : Choices) (tree : Padded) (event : Nat) : Prop :=
  ∃ occurrence, (event, occurrence) ∈ selectedRows choices tree 0 ∧ key.contains occurrence = true

theorem visit_domain_names_an_actual_selected_occurrence
    (key : VisitKey) (choices : Choices) (tree : Padded) (event : Nat)
    (inside : visitDomain key choices tree event) :
    ∃ occurrence, (event, occurrence) ∈ selectedRows choices tree 0 ∧
      occurrence ∈ (tree.erase choices).occurrences ∧ key.contains occurrence = true ∧
      event < tree.layout.eventCount := by
  obtain ⟨occurrence, present, bound⟩ := inside
  have inSemantic : occurrence ∈ (tree.erase choices).occurrences := by
    rw [← selected_rows_are_exactly_semantic_erasure choices tree 0]
    exact List.mem_map.mpr ⟨(event, occurrence), present, rfl⟩
  have range := selected_rows_stay_in_positive_layout choices tree 0 (event, occurrence) present
  exact ⟨occurrence, present, inSemantic, bound, by simpa using range.2⟩

theorem context_lookup_is_an_exact_enclosing_suffix (site : Address) (stamps : List Stamp)
    (ordinal : Nat) (outer : List Stamp)
    (found : contextAt site stamps = some (ordinal, outer)) :
    ∃ inner, stamps = inner ++ (⟨site, ordinal⟩ :: outer) := by
  induction stamps with
  | nil => simp [contextAt] at found
  | cons stamp rest ih =>
      by_cases same : stamp.site = site
      · simp only [contextAt, same, ite_true, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨atOrdinal, atOuter⟩ := found
        refine ⟨[], ?_⟩
        cases stamp
        simp_all
      · simp only [contextAt, same, ite_false] at found
        obtain ⟨inner, rfl⟩ := ih found
        exact ⟨stamp :: inner, rfl⟩

theorem visit_membership_binds_source_path_and_actual_enclosing_suffix
    (key : VisitKey) (occurrence : Occurrence) (inside : key.contains occurrence = true) :
    (2 :: key.scope.site).IsSuffix occurrence.identity.site ∧
      ∃ inner, occurrence.identity.enclosing =
        inner ++ (⟨key.scope.site, key.ordinal⟩ :: key.scope.enclosing) := by
  unfold VisitKey.contains at inside
  have both := Bool.and_eq_true_iff.mp inside
  exact ⟨of_decide_eq_true both.1,
    context_lookup_is_an_exact_enclosing_suffix key.scope.site occurrence.identity.enclosing
      key.ordinal key.scope.enclosing (of_decide_eq_true both.2)⟩

theorem one_occurrence_has_only_one_visit_at_a_given_source_site
    (first second : VisitKey) (occurrence : Occurrence)
    (sameSite : first.scope.site = second.scope.site)
    (inFirst : first.contains occurrence = true)
    (inSecond : second.contains occurrence = true) : first = second := by
  unfold VisitKey.contains at inFirst inSecond
  have firstAt := of_decide_eq_true (Bool.and_eq_true_iff.mp inFirst).2
  have secondAt := of_decide_eq_true (Bool.and_eq_true_iff.mp inSecond).2
  rw [← sameSite] at secondAt
  have same := Option.some.inj (firstAt.symm.trans secondAt)
  have sameOrdinal := congrArg Prod.fst same
  have sameOuter := congrArg Prod.snd same
  rcases first with ⟨⟨firstSite, firstOuter⟩, firstOrdinal⟩
  rcases second with ⟨⟨secondSite, secondOuter⟩, secondOrdinal⟩
  simp_all

/-- This checks the concrete enclosing visit wrappers, independently of the
    stored scope labels. The original-source derivation enforces it. -/
def wellScopedTree (context : List Stamp) : Padded → Prop
  | .dormant invocation _ _ => invocation.enclosing = context
  | .atom occurrence => occurrence.identity.enclosing = context
  | .seq left right | .par left right | .more left right |
      .route _ _ left right => wellScopedTree context left ∧ wellScopedTree context right
  | .visit invocation ordinal body => invocation.enclosing = context ∧
      wellScopedTree (⟨invocation.site, ordinal⟩ :: context) body

theorem original_derivation_checks_actual_enclosing_wrappers
    {nullable : Address → Bool} {source : Source} {site : Address} {context : List Stamp}
    {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) : wellScopedTree context tree := by
  induction derived with
  | send => rfl
  | seq a b ihl ihr | par a b ihl ihr | route a b ihl ihr => exact ⟨ihl, ihr⟩
  | zero => rfl
  | once inner ih => exact ⟨rfl, ih⟩
  | more prior inner ihl ihr => exact ⟨ihl, rfl, ihr⟩

def selectedVisitKeys (choices : Choices) : Padded → List VisitKey
  | .dormant _ _ _ | .atom _ => []
  | .seq left right | .par left right | .more left right =>
      selectedVisitKeys choices left ++ selectedVisitKeys choices right
  | .route invocation _ left right => match choices invocation with
      | .left => selectedVisitKeys choices left
      | .right => selectedVisitKeys choices right
  | .visit invocation ordinal body =>
      ⟨invocation, ordinal⟩ :: selectedVisitKeys choices body

theorem selected_occurrence_visit_is_a_real_wrapper_or_enclosing_visit
    (choices : Choices) (tree : Padded) (context : List Stamp)
    (wellScoped : wellScopedTree context tree) (key : VisitKey) (occurrence : Occurrence)
    (present : occurrence ∈ (tree.erase choices).occurrences)
    (inside : key.contains occurrence = true) :
    key ∈ selectedVisitKeys choices tree ∨
      contextAt key.scope.site context = some (key.ordinal, key.scope.enclosing) := by
  unfold VisitKey.contains at inside
  induction tree generalizing context with
  | dormant => simp [Padded.erase, Expansion.occurrences] at present
  | atom original =>
      have same := List.mem_singleton.mp present
      subst occurrence
      right
      have atContext := of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2
      have contextEqual : original.identity.enclosing = context := wellScoped
      simpa only [contextEqual] using atContext
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      rcases List.mem_append.mp present with inLeft | inRight
      · rcases ihl context wellScoped.1 inLeft with found | outer
        · exact .inl (List.mem_append_left _ found)
        · exact .inr outer
      · rcases ihr context wellScoped.2 inRight with found | outer
        · exact .inl (List.mem_append_right _ found)
        · exact .inr outer
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation with
      | left =>
          simp only [Padded.erase, chosen] at present
          simpa only [selectedVisitKeys, chosen] using ihl context wellScoped.1 present
      | right =>
          simp only [Padded.erase, chosen] at present
          simpa only [selectedVisitKeys, chosen] using ihr context wellScoped.2 present
  | visit invocation ordinal body ih =>
      rcases ih (⟨invocation.site, ordinal⟩ :: context) wellScoped.2 present with found | enclosing
      · exact .inl (List.mem_cons_of_mem _ found)
      · by_cases sameSite : invocation.site = key.scope.site
        · simp only [contextAt, sameSite, ite_true, Option.some.injEq, Prod.mk.injEq] at enclosing
          have sameKey : key = ⟨invocation, ordinal⟩ := by
            cases key
            cases invocation
            simp_all [wellScopedTree]
          exact .inl (sameKey ▸ List.mem_cons_self)
        · exact .inr (by simpa only [contextAt, sameSite, ite_false] using enclosing)

theorem certified_visit_domain_binds_a_real_selected_invocation
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (certificate : ExpansionCertificate nullable original choices tree)
    (key : VisitKey) (event : Nat) (inside : visitDomain key choices tree event) :
    key ∈ selectedVisitKeys choices tree := by
  obtain ⟨occurrence, _, present, member, _⟩ :=
    visit_domain_names_an_actual_selected_occurrence key choices tree event inside
  have checked := original_derivation_checks_actual_enclosing_wrappers certificate.derivesOriginal
  rcases selected_occurrence_visit_is_a_real_wrapper_or_enclosing_visit
    choices tree [] checked key occurrence present member with actual | impossible
  · exact actual
  · simp [contextAt] at impossible

structure StaticRoll where
  site : Address
  body : Source
  origin : Nat
  deriving Repr, DecidableEq

def sourceRolls : Source → Address → Nat → List StaticRoll
  | .send _, _, _ => []
  | .seq left right, site, start | .par left right, site, start |
      .route _ left right, site, start =>
      sourceRolls left (0 :: site) start ++
        sourceRolls right (1 :: site) (start + left.eventCount)
  | .roll body, site, start =>
      ⟨site, body, start⟩ :: sourceRolls body (2 :: site) start

structure DormantRef where
  scope : Instance
  body : Source
  origin : Nat
  deriving Repr, DecidableEq

def dormantRefs (choices : Choices) : Padded → List DormantRef
  | .dormant scope origin body => [⟨scope, body, origin⟩]
  | .atom _ => []
  | .seq left right | .par left right | .more left right =>
      dormantRefs choices left ++ dormantRefs choices right
  | .route invocation _ left right => match choices invocation with
      | .left => dormantRefs choices left
      | .right => dormantRefs choices right
  | .visit _ _ body => dormantRefs choices body

theorem derived_dormant_invocations_bind_exact_original_rolls
    {nullable : Address → Bool} {source : Source} {site : Address} {context : List Stamp}
    {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) (choices : Choices)
    (dormant : DormantRef) (present : dormant ∈ dormantRefs choices tree) :
    ⟨dormant.scope.site, dormant.body, dormant.origin⟩ ∈ sourceRolls source site start := by
  induction derived with
  | send => simp [dormantRefs] at present
  | seq a b ihl ihr | par a b ihl ihr =>
      rcases List.mem_append.mp present with inLeft | inRight
      · exact List.mem_append_left _ (ihl inLeft)
      · exact List.mem_append_right _ (ihr inRight)
  | route a b ihl ihr =>
      simp only [dormantRefs] at present
      split at present
      · exact List.mem_append_left _ (ihl present)
      · exact List.mem_append_right _ (ihr present)
  | zero allowed =>
      have same := List.mem_singleton.mp present
      subst dormant
      exact List.mem_cons_self
  | once inner ih => exact List.mem_cons_of_mem _ (ih present)
  | more prior inner ihl ihr =>
      rcases List.mem_append.mp present with inEarlier | inNext
      · exact ihl inEarlier
      · exact List.mem_cons_of_mem _ (ihr inNext)

/-- The public scope key is bound through the checked source derivation and
    the selected structural traversal, never merely by comparing two tags. -/
structure DormantBinding (nullable : Address → Bool) (original : Source)
    (choices : Choices) (tree : Padded) where
  certificate : ExpansionCertificate nullable original choices tree
  dormant : DormantRef
  selected : dormant ∈ dormantRefs choices tree

theorem dormant_binding_has_original_body_origin_and_structural_site
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (binding : DormantBinding nullable original choices tree) :
    ⟨binding.dormant.scope.site, binding.dormant.body, binding.dormant.origin⟩ ∈
      sourceRolls original [] 0 :=
  derived_dormant_invocations_bind_exact_original_rolls
    binding.certificate.derivesOriginal choices binding.dormant binding.selected

#print axioms selected_rows_are_exactly_semantic_erasure
#print axioms selected_rows_stay_in_positive_layout
#print axioms selected_layout_positions_are_unique
#print axioms compact_row_lookup_keeps_exact_occurrence
#print axioms visit_domain_names_an_actual_selected_occurrence
#print axioms visit_membership_binds_source_path_and_actual_enclosing_suffix
#print axioms one_occurrence_has_only_one_visit_at_a_given_source_site
#print axioms original_derivation_checks_actual_enclosing_wrappers
#print axioms certified_visit_domain_binds_a_real_selected_invocation
#print axioms dormant_binding_has_original_body_origin_and_structural_site

end Hibana.NullableExpansionAdapter
