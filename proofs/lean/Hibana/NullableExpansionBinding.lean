import Hibana.NullableExpansionAdapter

set_option autoImplicit false

namespace Hibana.NullableExpansionBinding
open EndpointDelegation NullableExpansion NullableExpansionAdapter

/-- Lockstep compact-normalization to positive-layout adapter. Every selected
    row and every normalized binding must be consumed, in exact order. -/
def reindex : List (Nat × Occurrence) → List (Nat × Binding) → Nat →
    Option (List (Nat × Binding))
  | [], [], _ => some []
  | (slot, occurrence) :: rows, (event, binding) :: bindings, compact =>
      if event = compact ∧ binding.message = occurrence.message then do
        let rest ← reindex rows bindings (compact + 1)
        some ((slot, binding) :: rest)
      else none
  | _, _, _ => none

inductive Aligned : List (Nat × Occurrence) → List (Nat × Binding) → Nat →
    List (Nat × Binding) → Prop where
  | nil (compact : Nat) : Aligned [] [] compact []
  | cons {slot event compact : Nat} {occurrence : Occurrence} {binding : Binding}
      {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)}
      (index : event = compact) (message : binding.message = occurrence.message)
      (rest : Aligned rows bindings (compact + 1) output) :
      Aligned ((slot, occurrence) :: rows) ((event, binding) :: bindings) compact
        ((slot, binding) :: output)

theorem checked_reindex_is_exact_alignment
    (rows : List (Nat × Occurrence)) (bindings : List (Nat × Binding)) (compact : Nat)
    (output : List (Nat × Binding)) (checked : reindex rows bindings compact = some output) :
    Aligned rows bindings compact output := by
  induction rows generalizing bindings compact output with
  | nil =>
      cases bindings with
      | nil => cases checked; exact .nil compact
      | cons => simp [reindex] at checked
  | cons row rows ih =>
      cases bindings with
      | nil => simp [reindex] at checked
      | cons first bindings =>
          obtain ⟨slot, occurrence⟩ := row
          obtain ⟨event, binding⟩ := first
          simp only [reindex] at checked
          split at checked
          next equal =>
            obtain ⟨rest, restAt, same⟩ := Option.bind_eq_some_iff.mp checked
            cases same
            exact .cons equal.1 equal.2 (ih bindings (compact + 1) rest restAt)
          next different => simp at checked

theorem aligned_inputs_pass_the_same_checker
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)} {compact : Nat}
    (aligned : Aligned rows bindings compact output) :
    reindex rows bindings compact = some output := by
  induction aligned with
  | nil => rfl
  | cons index message rest ih => simp [reindex, index, message, ih]

theorem alignment_preserves_all_original_binding_fields_and_exact_slots
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)} {compact : Nat}
    (aligned : Aligned rows bindings compact output) :
    output.map Prod.fst = rows.map Prod.fst ∧
      output.map Prod.snd = bindings.map Prod.snd ∧
      output.length = rows.length ∧ bindings.length = rows.length := by
  induction aligned with
  | nil => simp
  | cons index message rest ih => simp_all

theorem every_selected_row_has_its_exact_normalized_binding
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)} {compact : Nat}
    (aligned : Aligned rows bindings compact output) (slot : Nat) (occurrence : Occurrence)
    (selected : (slot, occurrence) ∈ rows) :
    ∃ binding, (slot, binding) ∈ output ∧ binding.message = occurrence.message := by
  induction aligned with
  | nil => simp at selected
  | @cons headSlot event compact headOccurrence binding rows bindings output index message rest ih =>
      rcases List.mem_cons.mp selected with head | tail
      · cases head
        exact ⟨binding, List.mem_cons_self, message⟩
      · obtain ⟨found, present, same⟩ := ih tail
        exact ⟨found, List.mem_cons_of_mem _ present, same⟩

theorem every_emitted_binding_has_its_exact_selected_occurrence
    {rows : List (Nat × Occurrence)} {bindings output : List (Nat × Binding)} {compact : Nat}
    (aligned : Aligned rows bindings compact output) (slot : Nat) (binding : Binding)
    (emitted : (slot, binding) ∈ output) :
    ∃ occurrence, (slot, occurrence) ∈ rows ∧ binding.message = occurrence.message := by
  induction aligned with
  | nil => simp at emitted
  | @cons headSlot event compact occurrence headBinding rows bindings output index message rest ih =>
      rcases List.mem_cons.mp emitted with head | tail
      · cases head
        exact ⟨occurrence, List.mem_cons_self, message⟩
      · obtain ⟨found, present, same⟩ := ih tail
        exact ⟨found, List.mem_cons_of_mem _ present, same⟩

def visitDomainBool (key : VisitKey) (choices : Choices) (tree : Padded) (event : Nat) : Bool :=
  (selectedRows choices tree 0).any fun row => row.1 == event && key.contains row.2

theorem checked_visit_domain_is_exact_selected_membership
    (key : VisitKey) (choices : Choices) (tree : Padded) (event : Nat) :
    visitDomainBool key choices tree event = true ↔ visitDomain key choices tree event := by
  constructor
  · intro checked
    obtain ⟨row, present, fields⟩ := List.any_eq_true.mp checked
    have both := Bool.and_eq_true_iff.mp fields
    have same : row.1 = event := of_decide_eq_true both.1
    obtain ⟨slot, occurrence⟩ := row
    change slot = event at same
    subst slot
    exact ⟨occurrence, present, both.2⟩
  · rintro ⟨occurrence, present, bound⟩
    exact List.any_eq_true.mpr ⟨(event, occurrence), present,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Eq.refl event), bound⟩⟩

/-- The source of the physical actors is the selected ownership-normalized
    path, not an unconstrained supplied binding list. -/
structure IndexedPath (nullable : Address → Bool) (original : Source)
    (choices : Choices) (tree : Padded) where
  certificate : ExpansionCertificate nullable original choices tree
  path : NormalizedPath
  selectedPath : path ∈ certificate.selectedNormalization.paths
  bindings : List (Nat × Binding)
  checked : reindex (selectedRows choices tree 0) path.bindings 0 = some bindings

theorem indexed_path_preserves_normalized_physical_actors_and_payloads
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) :
    indexed.bindings.map Prod.snd = indexed.path.bindings.map Prod.snd :=
  (alignment_preserves_all_original_binding_fields_and_exact_slots
    (checked_reindex_is_exact_alignment _ _ _ _ indexed.checked)).2.1

theorem indexed_visit_domain_is_complete_and_bound_to_real_source_invocation
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (key : VisitKey) (event : Nat)
    (inside : visitDomainBool key choices tree event = true) :
    key ∈ selectedVisitKeys choices tree ∧
      ∃ occurrence binding, (event, occurrence) ∈ selectedRows choices tree 0 ∧
        (event, binding) ∈ indexed.bindings ∧ key.contains occurrence = true ∧
        binding.message = occurrence.message := by
  have domain := (checked_visit_domain_is_exact_selected_membership key choices tree event).mp inside
  have actual := certified_visit_domain_binds_a_real_selected_invocation indexed.certificate key event domain
  obtain ⟨occurrence, present, member⟩ := domain
  obtain ⟨binding, emitted, same⟩ := every_selected_row_has_its_exact_normalized_binding
    (checked_reindex_is_exact_alignment _ _ _ _ indexed.checked) event occurrence present
  exact ⟨actual, occurrence, binding, present, emitted, member, same⟩

#print axioms checked_reindex_is_exact_alignment
#print axioms aligned_inputs_pass_the_same_checker
#print axioms alignment_preserves_all_original_binding_fields_and_exact_slots
#print axioms every_selected_row_has_its_exact_normalized_binding
#print axioms every_emitted_binding_has_its_exact_selected_occurrence
#print axioms checked_visit_domain_is_exact_selected_membership
#print axioms indexed_path_preserves_normalized_physical_actors_and_payloads
#print axioms indexed_visit_domain_is_complete_and_bound_to_real_source_invocation

end Hibana.NullableExpansionBinding
