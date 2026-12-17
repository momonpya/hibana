import Hibana.ReceiptPaths

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion

def mirror : Expansion → Expansion
  | .empty scope => .empty scope
  | .atom event => .atom event
  | .seq left right => .seq (mirror right) (mirror left)
  | .par left right => .par (mirror left) (mirror right)

def swapped (actors : Actors) : Actors := fun event =>
  ((actors event).2, (actors event).1)

theorem mirrored_membership (tree : Expansion) (event : Occurrence) :
    event ∈ (mirror tree).occurrences ↔ event ∈ tree.occurrences := by
  induction tree with
  | empty => rfl
  | atom => rfl
  | seq left right ihl ihr =>
      simp only [mirror, Expansion.occurrences, List.mem_append, ihl, ihr, or_comm]
  | par left right ihl ihr =>
      simp only [mirror, Expansion.occurrences, List.mem_append, ihl, ihr]

theorem mirrored_identity_membership (tree : Expansion) (identity : Instance) :
    identity ∈ (mirror tree).identities ↔ identity ∈ tree.identities := by
  simp only [Expansion.identities, List.mem_map]
  constructor <;> rintro ⟨event, present, same⟩
  · exact ⟨event, (mirrored_membership tree event).mp present, same⟩
  · exact ⟨event, (mirrored_membership tree event).mpr present, same⟩

theorem mirrored_order (tree : Expansion) (first last : Instance) :
    (mirror tree).Before first last ↔ tree.Before last first := by
  induction tree with
  | empty => rfl
  | atom => rfl
  | seq left right ihl ihr =>
      simp only [mirror, Expansion.Before, ihl, ihr, mirrored_identity_membership]
      simp only [or_left_comm, and_comm]
  | par left right ihl ihr => simp only [mirror, Expansion.Before, ihl, ihr]

theorem chain_first_is_a_real_cross_actor_receipt (tree : Expansion) (actors : Actors)
    (eligible : Nat → Bool) {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain tree actors eligible initial final first last) :
    (actors first.origin).1 ≠ (actors first.origin).2 := by
  induction chain with
  | single present allowed different => exact different
  | tail prior present allowed different sameActor ordered ih => exact ih

theorem reversing_a_selected_chain_preserves_its_actual_messages
    (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain (mirror tree) (swapped actors) eligible initial final first last) :
    ReceiptChain tree actors eligible final initial last first := by
  induction chain with
  | @single event present allowed different =>
      exact .single ((mirrored_membership tree event).mp present) allowed (Ne.symm different)
  | @tail initial middle first last event prior present allowed different sameActor ordered ih =>
      have new := ReceiptChain.single (tree := tree) (actors := actors)
        ((mirrored_membership tree event).mp present) allowed (Ne.symm different)
      have same : (actors event.origin).2 = middle := sameActor.symm
      rw [same] at new
      exact chains_compose tree actors eligible new ih ((mirrored_order tree _ _).mp ordered)

def AtOrAhead (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (seeds : Marks) (actor : Nat) (event : Occurrence) : Prop :=
  seeds actor = true ∨ ∃ initial first last, seeds initial = true ∧
    ReceiptChain tree actors eligible initial actor first last ∧
      (tree.Before last.identity event.identity ∨ last = event)

theorem at_or_ahead_lifts (before after : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (members : ∀ event, event ∈ before.occurrences → event ∈ after.occurrences)
    (orders : ∀ first last, before.Before first last → after.Before first last)
    {seeds : Marks} {actor : Nat} {event : Occurrence}
    (known : AtOrAhead before actors eligible seeds actor event) :
    AtOrAhead after actors eligible seeds actor event := by
  rcases known with seeded | ⟨initial, first, last, seeded, path, position⟩
  · exact .inl seeded
  · exact .inr ⟨initial, first, last, seeded, chain_lifts _ _ _ _ members orders path,
      position.imp (orders _ _) id⟩

theorem at_or_ahead_after_sequence (left right : Expansion) (actors : Actors)
    (eligible : Nat → Bool) (seeds middle : Marks)
    (earlierFacts : ∀ actor, middle actor = true → Reach left actors eligible seeds actor)
    {actor : Nat} {event : Occurrence} (present : event ∈ right.occurrences)
    (known : AtOrAhead right actors eligible middle actor event) :
    AtOrAhead (.seq left right) actors eligible seeds actor event := by
  rcases known with direct | ⟨initial, first, last, seeded, path, position⟩
  · rcases earlierFacts actor direct with original | ⟨origin, start, finish, originSeed, earlier⟩
    · exact .inl original
    · have one := chain_endpoints_are_actual _ _ _ earlier
      exact .inr ⟨origin, start, finish, originSeed,
        chain_lifts _ _ _ _ (left_seq_member left right) (left_seq_order left right) earlier,
        .inl (seq_cross_order _ _ _ _ one.2.1 present)⟩
  · have later := chain_lifts _ _ _ _ (right_seq_member left right)
      (right_seq_order left right) path
    have lastPosition := position.imp (right_seq_order left right _ _) id
    rcases earlierFacts initial seeded with original | ⟨origin, start, finish, originSeed, earlier⟩
    · exact .inr ⟨initial, first, last, original, later, lastPosition⟩
    · have one := chain_endpoints_are_actual _ _ _ earlier
      have two := chain_endpoints_are_actual _ _ _ path
      have previous := chain_lifts _ _ _ _ (left_seq_member left right)
        (left_seq_order left right) earlier
      exact .inr ⟨origin, start, last, originSeed,
        chains_compose _ _ _ previous later (seq_cross_order _ _ _ _ one.2.1 two.1), lastPosition⟩

theorem backward_facts_are_forward_facts_on_the_reversed_selected_source
    (actors : Actors) (eligible : Nat → Bool) (observer : Nat) (tree : Expansion) (seeds : Marks) :
    (expansionScan ⟨.backward, observer, eligible⟩ actors tree seeds).facts =
      (expansionScan ⟨.forward, observer, eligible⟩ (swapped actors) (mirror tree) seeds).facts := by
  induction tree generalizing seeds with
  | empty => rfl
  | atom => rfl
  | seq left right ihl ihr =>
      simp only [expansionScan, mirror, ordered, append]
      rw [ihr, ihl]
  | par left right ihl ihr =>
      simp only [expansionScan, mirror, branch, Bool.false_eq_true, if_false]
      rw [ihl, ihr]

theorem backward_scan_has_actual_return_chains (actors : Actors) (eligible : Nat → Bool)
    (observer : Nat) (tree : Expansion) (seeds : Marks) :
    (∀ actor, (expansionScan ⟨.backward, observer, eligible⟩ actors tree seeds).facts actor = true →
      Reach (mirror tree) (swapped actors) eligible seeds actor) ∧
    ((expansionScan ⟨.backward, observer, eligible⟩ actors tree seeds).valid = true →
      ∀ event, event ∈ tree.occurrences → eligible event.origin = true →
        ((actors event.origin).1 = observer ∨ (actors event.origin).2 = observer) →
        AtOrAhead (mirror tree) (swapped actors) eligible seeds observer event) := by
  induction tree generalizing seeds with
  | empty invocation =>
      exact ⟨fun _ found => .inl found, fun _ _ present => False.elim (List.not_mem_nil present)⟩
  | atom occurrence =>
      have reaches : ∀ actor,
          (expansionScan ⟨.backward, observer, eligible⟩ actors (.atom occurrence) seeds).facts actor = true →
          Reach (mirror (.atom occurrence)) (swapped actors) eligible seeds actor := by
        intro actor found
        rw [backward_facts_are_forward_facts_on_the_reversed_selected_source] at found
        exact (forward_scan_has_actual_receipts (swapped actors) eligible observer _ seeds).1 actor found
      refine ⟨reaches, ?_⟩
      intro valid event present allowed involved
      have same := List.mem_singleton.mp present
      subst event
      have known :
          (expansionScan ⟨.backward, observer, eligible⟩ actors (.atom occurrence) seeds).facts observer = true := by
        simpa [expansionScan, atom, allowed, involved] using valid
      rcases reaches observer known with seeded | ⟨initial, first, last, seeded, path⟩
      · exact .inl seeded
      · have member := (chain_endpoints_are_actual _ _ _ path).2.1
        have lastAt : last = occurrence := List.mem_singleton.mp member
        exact .inr ⟨initial, first, last, seeded, path, .inr lastAt⟩
  | seq left right ihl ihr =>
      let middle := (expansionScan ⟨.backward, observer, eligible⟩ actors right seeds).facts
      have first := ihr seeds
      have second := ihl middle
      constructor
      · intro actor found
        exact reach_after_sequence (mirror right) (mirror left) (swapped actors) eligible
          seeds middle first.1 (second.1 actor found)
      · intro valid event present allowed involved
        have both := Bool.and_eq_true_iff.mp valid
        rcases List.mem_append.mp present with inLeft | inRight
        · exact at_or_ahead_after_sequence (mirror right) (mirror left) (swapped actors) eligible
            seeds middle first.1 ((mirrored_membership left event).mpr inLeft)
            (second.2 both.2 event inLeft allowed involved)
        · exact at_or_ahead_lifts _ _ _ _ (left_seq_member (mirror right) (mirror left))
            (left_seq_order (mirror right) (mirror left)) (first.2 both.1 event inRight allowed involved)
  | par left right ihl ihr =>
      have first := ihl seeds
      have second := ihr seeds
      have lm : ∀ event, event ∈ (mirror left).occurrences → event ∈ (mirror (.par left right)).occurrences :=
        fun _ h => List.mem_append_left _ h
      have rm : ∀ event, event ∈ (mirror right).occurrences → event ∈ (mirror (.par left right)).occurrences :=
        fun _ h => List.mem_append_right _ h
      have lo : ∀ first last, (mirror left).Before first last → (mirror (.par left right)).Before first last :=
        fun _ _ h => .inl h
      have ro : ∀ first last, (mirror right).Before first last → (mirror (.par left right)).Before first last :=
        fun _ _ h => .inr h
      constructor
      · intro actor found
        rcases Bool.or_eq_true_iff.mp found with known | known
        · exact reach_lifts _ _ _ _ lm lo (first.1 actor known)
        · exact reach_lifts _ _ _ _ rm ro (second.1 actor known)
      · intro valid event present allowed involved
        have both := Bool.and_eq_true_iff.mp valid
        rcases List.mem_append.mp present with inLeft | inRight
        · exact at_or_ahead_lifts _ _ _ _ lm lo (first.2 both.1 event inLeft allowed involved)
        · exact at_or_ahead_lifts _ _ _ _ rm ro (second.2 both.2 event inRight allowed involved)

/-- A branch-dependent acknowledgement frontier constructs the selected
    return path. No one original acknowledgement must be in every route. -/
theorem every_selected_observer_action_has_its_actual_controller_return
    (actors : Actors) (choices : Choices) (controller observer : Nat)
    (different : observer ≠ controller)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (checked : (scan ⟨.backward, observer, fun _ => true⟩ actors nullable source site start
      (fun actor => decide (actor = controller))).valid = true)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences)
    (involved : (actors event.origin).1 = observer ∨ (actors event.origin).2 = observer) :
    ∃ first last, ReceiptChain (tree.erase choices) actors (fun _ => true)
      observer controller first last ∧
        ((tree.erase choices).Before event.identity first.identity ∨ first = event) := by
  let seeds : Marks := fun actor => decide (actor = controller)
  have selectedValid := (every_derived_selected_source_preserves_the_checked_frontier
    ⟨.backward, observer, fun _ => true⟩ actors choices derived seeds).2 checked
  rw [selected_scan_is_the_actual_erased_source] at selectedValid
  have safe := (backward_scan_has_actual_return_chains actors (fun _ => true) observer
    (tree.erase choices) seeds).2 selectedValid event selected rfl involved
  rcases safe with direct | ⟨initial, first, last, seeded, path, position⟩
  · have same : observer = controller := of_decide_eq_true direct
    exact False.elim (different same)
  · have same : initial = controller := of_decide_eq_true seeded
    subst initial
    exact ⟨last, first, reversing_a_selected_chain_preserves_its_actual_messages _ _ _ path,
      position.imp ((mirrored_order _ _ _).mp) id⟩

#print axioms mirrored_membership
#print axioms mirrored_identity_membership
#print axioms mirrored_order
#print axioms chain_first_is_a_real_cross_actor_receipt
#print axioms reversing_a_selected_chain_preserves_its_actual_messages
#print axioms at_or_ahead_lifts
#print axioms at_or_ahead_after_sequence
#print axioms backward_facts_are_forward_facts_on_the_reversed_selected_source
#print axioms backward_scan_has_actual_return_chains
#print axioms every_selected_observer_action_has_its_actual_controller_return

end Hibana.ReceiptFrontier
