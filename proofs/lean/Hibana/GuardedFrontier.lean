import Hibana.ReceiptPaths

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion

/- Specification03 separates receipt propagation from output obligations.
Restricting a relay must never hide a required observer output check. -/

def sourceFold (leaf : Nat → Transform) (nullable : Address → Bool) :
    Source → Address → Nat → Transform
  | .send _, _, start => leaf start
  | .seq left right, site, start =>
      append (sourceFold leaf nullable left (0 :: site) start)
        (sourceFold leaf nullable right (1 :: site) (start + left.eventCount))
  | .par left right, site, start =>
      branch false (sourceFold leaf nullable left (0 :: site) start)
        (sourceFold leaf nullable right (1 :: site) (start + left.eventCount))
  | .route _ left right, site, start =>
      branch true (sourceFold leaf nullable left (0 :: site) start)
        (sourceFold leaf nullable right (1 :: site) (start + left.eventCount))
  | .roll body, site, start =>
      repeated (nullable site) (sourceFold leaf nullable body (2 :: site) start)

def selectedFold (leaf : Nat → Transform) (choices : Choices) : Padded → Transform
  | .dormant _ _ _ => identity
  | .atom occurrence => leaf occurrence.origin
  | .seq left right | .more left right => append (selectedFold leaf choices left) (selectedFold leaf choices right)
  | .par left right => branch false (selectedFold leaf choices left) (selectedFold leaf choices right)
  | .route invocation _ left right => match choices invocation with
      | .left => selectedFold leaf choices left
      | .right => selectedFold leaf choices right
  | .visit _ _ body => selectedFold leaf choices body

def expansionFold (leaf : Nat → Transform) : Expansion → Transform
  | .empty _ => identity
  | .atom occurrence => leaf occurrence.origin
  | .seq left right => append (expansionFold leaf left) (expansionFold leaf right)
  | .par left right => branch false (expansionFold leaf left) (expansionFold leaf right)

theorem source_fold_well_behaved (leaf : Nat → Transform) (well : ∀ event, WellBehaved (leaf event))
    (nullable : Address → Bool) (source : Source) (site : Address) (start : Nat) :
    WellBehaved (sourceFold leaf nullable source site start) := by
  induction source generalizing site start with
  | send => exact well _
  | seq left right ihl ihr => exact append_well_behaved _ _ (ihl _ _) (ihr _ _)
  | par left right ihl ihr => exact branch_well_behaved false _ _ (ihl _ _) (ihr _ _)
  | route resolver left right ihl ihr => exact branch_well_behaved true _ _ (ihl _ _) (ihr _ _)
  | roll body ih => exact repeated_well_behaved _ _ (ih _ _)

theorem selected_fold_well_behaved (leaf : Nat → Transform) (well : ∀ event, WellBehaved (leaf event))
    (choices : Choices) (tree : Padded) : WellBehaved (selectedFold leaf choices tree) := by
  induction tree with
  | dormant => exact identity_well_behaved
  | atom occurrence => exact well _
  | seq left right ihl ihr | more left right ihl ihr => exact append_well_behaved _ _ ihl ihr
  | par left right ihl ihr => exact branch_well_behaved false _ _ ihl ihr
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation
      · simpa only [selectedFold, chosen] using ihl
      · simpa only [selectedFold, chosen] using ihr
  | visit invocation ordinal body ih => exact ih

theorem every_actual_derivation_preserves_a_checked_leaf_analysis
    (leaf : Nat → Transform) (well : ∀ event, WellBehaved (leaf event)) (choices : Choices)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) :
    Dominates (sourceFold leaf nullable source site start) (selectedFold leaf choices tree) := by
  induction derived with
  | send => exact fun _ => below_refl _
  | @seq left right site context start first second a b ihl ihr =>
      exact append_dominates _ _ _ _ ihl ihr (selected_fold_well_behaved leaf well choices second)
  | par a b ihl ihr => exact parallel_dominates _ _ _ _ ihl ihr
  | @route resolver left right site context start first second a b ihl ihr =>
      cases chosen : choices ⟨site, context⟩
      · simpa only [sourceFold, selectedFold, chosen] using left_choice_dominates _ _ _ ihl
      · simpa only [sourceFold, selectedFold, chosen] using right_choice_dominates _ _ _ ihr
  | @zero body site context start allowed =>
      simpa only [sourceFold, selectedFold, repeated, allowed, if_pos] using
        optional_dominates_zero (sourceFold leaf nullable body (2 :: site) start)
  | @once body site context start expanded inner ih =>
      exact repeated_dominates_once _ _ _ ih (selected_fold_well_behaved leaf well choices expanded)
  | @more body site context start earlier next prior inner ihl ihr =>
      exact repeated_dominates_more .forward (nullable site) _ _ _
        (source_fold_well_behaved leaf well nullable body (2 :: site) start)
        (selected_fold_well_behaved leaf well choices earlier)
        (selected_fold_well_behaved leaf well choices next) ihl ihr

theorem selected_fold_is_its_actual_erasure (leaf : Nat → Transform) (choices : Choices) (tree : Padded) :
    selectedFold leaf choices tree = expansionFold leaf (tree.erase choices) := by
  induction tree with
  | dormant => rfl
  | atom => rfl
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp only [selectedFold, Padded.erase, expansionFold, ihl, ihr]
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation <;> simp only [selectedFold, Padded.erase, chosen, ihl, ihr]
  | visit invocation ordinal body ih => exact ih

def guardedAtom (actors : Actors) (eligible required : Nat → Bool) (observer event : Nat) : Transform :=
  fun facts => ⟨transfer ⟨.forward, observer, eligible⟩ actors event facts,
    if required event && decide ((actors event).1 = observer) then facts observer else true⟩

def guardedScan (actors : Actors) (eligible required : Nat → Bool) (observer : Nat)
    (nullable : Address → Bool) (source : Source) (site : Address) (start : Nat) : Transform :=
  sourceFold (guardedAtom actors eligible required observer) nullable source site start

theorem guarded_atom_well_behaved (actors : Actors) (eligible required : Nat → Bool)
    (observer event : Nat) : WellBehaved (guardedAtom actors eligible required observer event) := by
  constructor
  · intro facts
    exact transfer_extensive _ _ _ _
  · intro lower upper inclusion
    refine ⟨transfer_monotone _ _ _ inclusion, ?_⟩
    intro valid
    by_cases guarded : (required event && decide ((actors event).1 = observer)) = true
    · simp only [guardedAtom, if_pos guarded] at valid ⊢
      exact inclusion observer valid
    · simp only [guardedAtom, if_neg guarded]

theorem guarded_expansion_retains_exact_forward_facts (actors : Actors)
    (eligible required : Nat → Bool) (observer : Nat) (tree : Expansion) (seeds : Marks) :
    (expansionFold (guardedAtom actors eligible required observer) tree seeds).facts =
      (expansionScan ⟨.forward, observer, eligible⟩ actors tree seeds).facts := by
  induction tree generalizing seeds with
  | empty => rfl
  | atom => rfl
  | seq left right ihl ihr =>
      simp only [expansionFold, expansionScan, ordered, append]
      rw [ihl, ihr]
  | par left right ihl ihr =>
      simp only [expansionFold, expansionScan, branch, Bool.false_eq_true, if_false]
      rw [ihl, ihr]

/-- A refused relay is still an output obligation when required is true.
    Its receipt chain contains only propagation-eligible actual messages. -/
theorem every_guarded_output_has_an_actual_prior_receipt (actors : Actors)
    (eligible required : Nat → Bool) (observer : Nat) (tree : Expansion) (seeds : Marks)
    (checked : (expansionFold (guardedAtom actors eligible required observer) tree seeds).valid = true) :
    ∀ event, event ∈ tree.occurrences → required event.origin = true →
      (actors event.origin).1 = observer → Ahead tree actors eligible seeds observer event := by
  induction tree generalizing seeds with
  | empty => intro event present; simp [Expansion.occurrences] at present
  | atom occurrence =>
      intro event present requiredAt sends
      have same := List.mem_singleton.mp present
      subst event
      have known : seeds observer = true := by
        simpa [expansionFold, guardedAtom, requiredAt, sends] using checked
      exact .inl known
  | seq left right ihl ihr =>
      let middle := (expansionFold (guardedAtom actors eligible required observer) left seeds).facts
      have prior : ∀ actor, middle actor = true → Reach left actors eligible seeds actor := by
        intro actor known
        have exactFacts := guarded_expansion_retains_exact_forward_facts actors eligible required observer left seeds
        have found : (expansionScan ⟨.forward, observer, eligible⟩ actors left seeds).facts actor = true := by
          simpa only [middle, exactFacts] using known
        exact (forward_scan_has_actual_receipts actors eligible observer left seeds).1 actor found
      have both := Bool.and_eq_true_iff.mp checked
      intro event present requiredAt sends
      rcases List.mem_append.mp present with inLeft | inRight
      · exact ahead_lifts _ _ _ _ (left_seq_member left right) (left_seq_order left right)
          (ihl seeds both.1 event inLeft requiredAt sends)
      · exact ahead_after_sequence left right actors eligible seeds middle prior inRight
          (ihr middle both.2 event inRight requiredAt sends)
  | par left right ihl ihr =>
      have lm : ∀ event, event ∈ left.occurrences → event ∈ (Expansion.par left right).occurrences :=
        fun _ h => List.mem_append_left _ h
      have rm : ∀ event, event ∈ right.occurrences → event ∈ (Expansion.par left right).occurrences :=
        fun _ h => List.mem_append_right _ h
      have lo : ∀ first last, left.Before first last → (Expansion.par left right).Before first last :=
        fun _ _ h => .inl h
      have ro : ∀ first last, right.Before first last → (Expansion.par left right).Before first last :=
        fun _ _ h => .inr h
      have both := Bool.and_eq_true_iff.mp checked
      intro event present requiredAt sends
      rcases List.mem_append.mp present with inLeft | inRight
      · exact ahead_lifts _ _ _ _ lm lo (ihl seeds both.1 event inLeft requiredAt sends)
      · exact ahead_lifts _ _ _ _ rm ro (ihr seeds both.2 event inRight requiredAt sends)

theorem checked_guarded_source_gives_each_required_output_its_selected_receipt
    (actors : Actors) (eligible required : Nat → Bool) (choices : Choices)
    (controller observer : Nat) (different : observer ≠ controller)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (checked : (guardedScan actors eligible required observer nullable source site start
      (fun actor => decide (actor = controller))).valid = true)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences)
    (requiredAt : required event.origin = true) (sends : (actors event.origin).1 = observer) :
    ∃ first last, ReceiptChain (tree.erase choices) actors eligible controller observer first last ∧
      (tree.erase choices).Before last.identity event.identity := by
  let seeds : Marks := fun actor => decide (actor = controller)
  have selectedValid := (every_actual_derivation_preserves_a_checked_leaf_analysis
    (guardedAtom actors eligible required observer) (guarded_atom_well_behaved actors eligible required observer)
    choices derived seeds).2 checked
  rw [selected_fold_is_its_actual_erasure] at selectedValid
  have safety := every_guarded_output_has_an_actual_prior_receipt actors eligible required observer
    (tree.erase choices) seeds selectedValid event selected requiredAt sends
  rcases safety with direct | ⟨initial, first, last, seeded, path, before⟩
  · exact False.elim (different (of_decide_eq_true direct))
  · have same : initial = controller := of_decide_eq_true seeded
    subst initial
    exact ⟨first, last, path, before⟩

#print axioms source_fold_well_behaved
#print axioms selected_fold_well_behaved
#print axioms every_actual_derivation_preserves_a_checked_leaf_analysis
#print axioms selected_fold_is_its_actual_erasure
#print axioms guarded_atom_well_behaved
#print axioms guarded_expansion_retains_exact_forward_facts
#print axioms every_guarded_output_has_an_actual_prior_receipt
#print axioms checked_guarded_source_gives_each_required_output_its_selected_receipt

end Hibana.ReceiptFrontier
