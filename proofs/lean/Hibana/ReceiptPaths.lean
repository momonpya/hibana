import Hibana.ReceiptFrontier

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding

def expansionScan (query : Query) (actors : Actors) : Expansion → Transform
  | .empty _ => identity
  | .atom occurrence => atom query actors occurrence.origin
  | .seq left right => ordered query.direction (expansionScan query actors left)
      (expansionScan query actors right)
  | .par left right => branch false (expansionScan query actors left)
      (expansionScan query actors right)

theorem selected_scan_is_the_actual_erased_source (query : Query) (actors : Actors)
    (choices : Choices) (tree : Padded) :
    selectedScan query actors choices tree = expansionScan query actors (tree.erase choices) := by
  induction tree with
  | dormant => rfl
  | atom => rfl
  | seq left right ihl ihr | par left right ihl ihr | more left right ihl ihr =>
      simp only [selectedScan, Padded.erase, expansionScan, ihl, ihr]
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation <;> simp only [selectedScan, Padded.erase, chosen, ihl, ihr]
  | visit invocation ordinal body ih => exact ih

/-- Every step retains the full selected Occurrence. No raw origin number
    may stand in for another visit, an omitted arm or an unselected body. -/
inductive ReceiptChain (tree : Expansion) (actors : Actors) (eligible : Nat → Bool) :
    Nat → Nat → Occurrence → Occurrence → Prop where
  | single {event : Occurrence}
      (present : event ∈ tree.occurrences) (allowed : eligible event.origin = true)
      (different : (actors event.origin).1 ≠ (actors event.origin).2) :
      ReceiptChain tree actors eligible (actors event.origin).1 (actors event.origin).2 event event
  | tail {initial middle : Nat} {first last event : Occurrence}
      (prior : ReceiptChain tree actors eligible initial middle first last)
      (present : event ∈ tree.occurrences) (allowed : eligible event.origin = true)
      (different : (actors event.origin).1 ≠ (actors event.origin).2)
      (sameActor : middle = (actors event.origin).1)
      (ordered : tree.Before last.identity event.identity) :
      ReceiptChain tree actors eligible initial (actors event.origin).2 first event

theorem chain_endpoints_are_actual (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain tree actors eligible initial final first last) :
    first ∈ tree.occurrences ∧ last ∈ tree.occurrences ∧
      initial = (actors first.origin).1 ∧ final = (actors last.origin).2 := by
  induction chain with
  | single present allowed different => exact ⟨present, present, rfl, rfl⟩
  | tail prior present allowed different sameActor ordered ih => exact ⟨ih.1, present, ih.2.2.1, rfl⟩

theorem chain_lifts (before after : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (members : ∀ event, event ∈ before.occurrences → event ∈ after.occurrences)
    (orders : ∀ first last, before.Before first last → after.Before first last)
    {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain before actors eligible initial final first last) :
    ReceiptChain after actors eligible initial final first last := by
  induction chain with
  | single present allowed different => exact .single (members _ present) allowed different
  | tail prior present allowed different sameActor ordered ih =>
      exact .tail ih (members _ present) allowed different sameActor (orders _ _ ordered)

theorem chains_compose (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    {initial middle final : Nat} {first last next finish : Occurrence}
    (one : ReceiptChain tree actors eligible initial middle first last)
    (two : ReceiptChain tree actors eligible middle final next finish)
    (between : tree.Before last.identity next.identity) :
    ReceiptChain tree actors eligible initial final first finish := by
  induction two with
  | single present allowed different => exact .tail one present allowed different rfl between
  | tail prior present allowed different sameActor ordered ih =>
      exact .tail (ih one between) present allowed different sameActor ordered

def Reach (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (seeds : Marks) (actor : Nat) : Prop :=
  seeds actor = true ∨ ∃ initial first last, seeds initial = true ∧
    ReceiptChain tree actors eligible initial actor first last

def Ahead (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (seeds : Marks) (actor : Nat) (event : Occurrence) : Prop :=
  seeds actor = true ∨ ∃ initial first last, seeds initial = true ∧
    ReceiptChain tree actors eligible initial actor first last ∧
      tree.Before last.identity event.identity

def Safe (tree : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (seeds : Marks) (observer : Nat) : Prop :=
  ∀ event, event ∈ tree.occurrences → eligible event.origin = true →
    (actors event.origin).1 = observer → Ahead tree actors eligible seeds observer event

theorem reach_lifts (before after : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (members : ∀ event, event ∈ before.occurrences → event ∈ after.occurrences)
    (orders : ∀ first last, before.Before first last → after.Before first last)
    {seeds : Marks} {actor : Nat} (known : Reach before actors eligible seeds actor) :
    Reach after actors eligible seeds actor := by
  rcases known with seeded | ⟨initial, first, last, seeded, path⟩
  · exact .inl seeded
  · exact .inr ⟨initial, first, last, seeded, chain_lifts _ _ _ _ members orders path⟩

theorem ahead_lifts (before after : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (members : ∀ event, event ∈ before.occurrences → event ∈ after.occurrences)
    (orders : ∀ first last, before.Before first last → after.Before first last)
    {seeds : Marks} {actor : Nat} {event : Occurrence}
    (known : Ahead before actors eligible seeds actor event) :
    Ahead after actors eligible seeds actor event := by
  rcases known with seeded | ⟨initial, first, last, seeded, path, before⟩
  · exact .inl seeded
  · exact .inr ⟨initial, first, last, seeded,
      chain_lifts _ _ _ _ members orders path, orders _ _ before⟩

theorem left_seq_member (left right : Expansion) (event : Occurrence)
    (present : event ∈ left.occurrences) : event ∈ (Expansion.seq left right).occurrences :=
  List.mem_append_left _ present

theorem right_seq_member (left right : Expansion) (event : Occurrence)
    (present : event ∈ right.occurrences) : event ∈ (Expansion.seq left right).occurrences :=
  List.mem_append_right _ present

theorem left_seq_order (left right : Expansion) (first last : Instance)
    (ordered : left.Before first last) : (Expansion.seq left right).Before first last :=
  .inl ordered

theorem right_seq_order (left right : Expansion) (first last : Instance)
    (ordered : right.Before first last) : (Expansion.seq left right).Before first last :=
  .inr (.inl ordered)

theorem seq_cross_order (left right : Expansion) (first last : Occurrence)
    (one : first ∈ left.occurrences) (two : last ∈ right.occurrences) :
    (Expansion.seq left right).Before first.identity last.identity :=
  .inr (.inr ⟨List.mem_map.mpr ⟨first, one, rfl⟩, List.mem_map.mpr ⟨last, two, rfl⟩⟩)

theorem reach_after_sequence (left right : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (seeds middle : Marks)
    (earlierFacts : ∀ actor, middle actor = true → Reach left actors eligible seeds actor)
    {actor : Nat} (known : Reach right actors eligible middle actor) :
    Reach (.seq left right) actors eligible seeds actor := by
  rcases known with direct | ⟨initial, first, last, seeded, path⟩
  · exact reach_lifts _ _ _ _ (left_seq_member left right) (left_seq_order left right)
      (earlierFacts actor direct)
  · have later := chain_lifts _ _ _ _ (right_seq_member left right)
      (right_seq_order left right) path
    rcases earlierFacts initial seeded with original | ⟨origin, start, finish, originSeed, earlier⟩
    · exact .inr ⟨initial, first, last, original, later⟩
    · have one := chain_endpoints_are_actual _ _ _ earlier
      have two := chain_endpoints_are_actual _ _ _ path
      have previous := chain_lifts _ _ _ _ (left_seq_member left right)
        (left_seq_order left right) earlier
      exact .inr ⟨origin, start, last, originSeed,
        chains_compose _ _ _ previous later (seq_cross_order _ _ _ _ one.2.1 two.1)⟩

theorem ahead_after_sequence (left right : Expansion) (actors : Actors) (eligible : Nat → Bool)
    (seeds middle : Marks)
    (earlierFacts : ∀ actor, middle actor = true → Reach left actors eligible seeds actor)
    {actor : Nat} {event : Occurrence} (present : event ∈ right.occurrences)
    (known : Ahead right actors eligible middle actor event) :
    Ahead (.seq left right) actors eligible seeds actor event := by
  rcases known with direct | ⟨initial, first, last, seeded, path, before⟩
  · rcases earlierFacts actor direct with original | ⟨origin, start, finish, originSeed, earlier⟩
    · exact .inl original
    · have one := chain_endpoints_are_actual _ _ _ earlier
      exact .inr ⟨origin, start, finish, originSeed,
        chain_lifts _ _ _ _ (left_seq_member left right) (left_seq_order left right) earlier,
        seq_cross_order _ _ _ _ one.2.1 present⟩
  · have later := chain_lifts _ _ _ _ (right_seq_member left right)
      (right_seq_order left right) path
    have lastBefore := right_seq_order left right _ _ before
    rcases earlierFacts initial seeded with original | ⟨origin, start, finish, originSeed, earlier⟩
    · exact .inr ⟨initial, first, last, original, later, lastBefore⟩
    · have one := chain_endpoints_are_actual _ _ _ earlier
      have two := chain_endpoints_are_actual _ _ _ path
      have previous := chain_lifts _ _ _ _ (left_seq_member left right)
        (left_seq_order left right) earlier
      exact .inr ⟨origin, start, last, originSeed,
        chains_compose _ _ _ previous later (seq_cross_order _ _ _ _ one.2.1 two.1), lastBefore⟩

/-- Forward propagation yields actual selected receipt chains. In particular
    a self message cannot create knowledge without an already informed sender. -/
theorem forward_scan_has_actual_receipts (actors : Actors) (eligible : Nat → Bool)
    (observer : Nat) (tree : Expansion) (seeds : Marks) :
    (∀ actor, (expansionScan ⟨.forward, observer, eligible⟩ actors tree seeds).facts actor = true →
      Reach tree actors eligible seeds actor) ∧
    ((expansionScan ⟨.forward, observer, eligible⟩ actors tree seeds).valid = true →
      Safe tree actors eligible seeds observer) := by
  induction tree generalizing seeds with
  | empty invocation =>
      exact ⟨fun _ found => .inl found, fun _ _ present => False.elim (List.not_mem_nil present)⟩
  | atom occurrence =>
      constructor
      · intro actor found
        cases allowed : eligible occurrence.origin with
        | false =>
            exact .inl (by simpa [expansionScan, atom, transfer, allowed] using found)
        | true =>
            cases known : seeds (actors occurrence.origin).1 with
            | false =>
                exact .inl (by simpa [expansionScan, atom, transfer, propagate, allowed, known] using found)
            | true =>
                have alternatives : seeds actor = true ∨ actor = (actors occurrence.origin).2 := by
                  simpa [expansionScan, atom, transfer, propagate, allowed, known, Marks.insert] using found
                rcases alternatives with direct | same
                · exact .inl direct
                · subst actor
                  by_cases self : (actors occurrence.origin).1 = (actors occurrence.origin).2
                  · exact .inl (by simpa only [← self] using known)
                  · exact .inr ⟨(actors occurrence.origin).1, occurrence, occurrence, known,
                      .single (List.mem_singleton_self occurrence) allowed self⟩
      · intro valid event present allowed sends
        have same := List.mem_singleton.mp present
        subst event
        have known : seeds observer = true := by
          simpa [expansionScan, atom, allowed, sends] using valid
        exact .inl known
  | seq left right ihl ihr =>
      let middle := (expansionScan ⟨.forward, observer, eligible⟩ actors left seeds).facts
      have first := ihl seeds
      have second := ihr middle
      constructor
      · intro actor found
        exact reach_after_sequence left right actors eligible seeds middle first.1 (second.1 actor found)
      · intro valid event present allowed sends
        have both := Bool.and_eq_true_iff.mp valid
        rcases List.mem_append.mp present with inLeft | inRight
        · exact ahead_lifts _ _ _ _ (left_seq_member left right) (left_seq_order left right)
            (first.2 both.1 event inLeft allowed sends)
        · exact ahead_after_sequence left right actors eligible seeds middle first.1 inRight
            (second.2 both.2 event inRight allowed sends)
  | par left right ihl ihr =>
      have first := ihl seeds
      have second := ihr seeds
      have lm : ∀ event, event ∈ left.occurrences → event ∈ (Expansion.par left right).occurrences :=
        fun _ h => List.mem_append_left _ h
      have rm : ∀ event, event ∈ right.occurrences → event ∈ (Expansion.par left right).occurrences :=
        fun _ h => List.mem_append_right _ h
      have lo : ∀ first last, left.Before first last → (Expansion.par left right).Before first last :=
        fun _ _ h => .inl h
      have ro : ∀ first last, right.Before first last → (Expansion.par left right).Before first last :=
        fun _ _ h => .inr h
      constructor
      · intro actor found
        rcases Bool.or_eq_true_iff.mp found with known | known
        · exact reach_lifts _ _ _ _ lm lo (first.1 actor known)
        · exact reach_lifts _ _ _ _ rm ro (second.1 actor known)
      · intro valid event present allowed sends
        have both := Bool.and_eq_true_iff.mp valid
        rcases List.mem_append.mp present with inLeft | inRight
        · exact ahead_lifts _ _ _ _ lm lo (first.2 both.1 event inLeft allowed sends)
        · exact ahead_lifts _ _ _ _ rm ro (second.2 both.2 event inRight allowed sends)

/-- No fixed-arm legacy assumption is used: this is the additional
    zero-preserving ActiveForward check over this exact selected derivation. -/
theorem active_observer_send_has_an_actual_current_receipt
    (actors : Actors) (choices : Choices) (controller observer : Nat)
    (different : observer ≠ controller)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (checked : (scan ⟨.forward, observer, fun _ => true⟩ actors nullable source site start
      (fun actor => decide (actor = controller))).valid = true)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences)
    (sends : (actors event.origin).1 = observer) :
    ∃ first last, ReceiptChain (tree.erase choices) actors (fun _ => true)
      controller observer first last ∧ (tree.erase choices).Before last.identity event.identity := by
  let seeds : Marks := fun actor => decide (actor = controller)
  have selectedValid := (every_derived_selected_source_preserves_the_checked_frontier
    ⟨.forward, observer, fun _ => true⟩ actors choices derived seeds).2 checked
  rw [selected_scan_is_the_actual_erased_source] at selectedValid
  have safe := (forward_scan_has_actual_receipts actors (fun _ => true) observer
    (tree.erase choices) seeds).2 selectedValid
  rcases safe event selected rfl sends with direct | ⟨initial, first, last, seeded, path, before⟩
  · have same : observer = controller := of_decide_eq_true direct
    exact False.elim (different same)
  · have same : initial = controller := of_decide_eq_true seeded
    subst initial
    exact ⟨first, last, path, before⟩

#print axioms selected_scan_is_the_actual_erased_source
#print axioms chain_endpoints_are_actual
#print axioms chain_lifts
#print axioms chains_compose
#print axioms reach_lifts
#print axioms ahead_lifts
#print axioms left_seq_member
#print axioms right_seq_member
#print axioms left_seq_order
#print axioms right_seq_order
#print axioms seq_cross_order
#print axioms reach_after_sequence
#print axioms ahead_after_sequence
#print axioms forward_scan_has_actual_receipts
#print axioms active_observer_send_has_an_actual_current_receipt

end Hibana.ReceiptFrontier
