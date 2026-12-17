import Hibana.NullableTerminalSearch

set_option autoImplicit false

namespace Hibana.NullableTerminalTarget
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullablePredecessors NullableHardOrigins NullableTerminalCut
open NullableTerminalSearch

/- A forward origin search must not replace a useful actor frontier with an
unrelated parallel sibling of its target. This is a search restriction only:
every retained update still constructs the original checked witness. The
source order, nullable hard-edge condition, actor binding and actual terminal
receipt requirements are unchanged. No general search-completeness claim is
made for a single cached frontier per actor. -/

theorem source_before_is_transitive (source : Source) {first middle last : Nat}
    (prior : source.before first middle = true)
    (following : source.before middle last = true) : source.before first last = true := by
  induction source generalizing first middle last with
  | send message => simp [Source.before] at prior
  | seq left right ihLeft ihRight =>
      by_cases a : first < left.eventCount <;>
        by_cases b : middle < left.eventCount <;>
        by_cases c : last < left.eventCount
      all_goals simp [Source.before, ← Nat.not_lt, a, b, c] at prior following ⊢
      all_goals first | exact ihLeft prior following | exact ihRight prior following
  | par left right ihLeft ihRight =>
      by_cases a : first < left.eventCount <;>
        by_cases b : middle < left.eventCount <;>
        by_cases c : last < left.eventCount
      all_goals simp [Source.before, ← Nat.not_lt, a, b, c] at prior following ⊢
      all_goals first | exact ihLeft prior following | exact ihRight prior following
  | route controller left right ihLeft ihRight =>
      by_cases a : first < left.eventCount <;>
        by_cases b : middle < left.eventCount <;>
        by_cases c : last < left.eventCount
      all_goals simp [Source.before, ← Nat.not_lt, a, b, c] at prior following ⊢
      all_goals first | exact ihLeft prior following | exact ihRight prior following
  | roll body ih => exact ih prior following

theorem same_nullable_context_is_transitive
    {source : Source} {nullable : Address → Bool} {first middle last : Nat}
    (prior : sameNullableContext source nullable first middle = true)
    (following : sameNullableContext source nullable middle last = true) :
    sameNullableContext source nullable first last = true := by
  apply List.all_eq_true.mpr
  intro scope member
  have left := List.all_eq_true.mp prior scope member
  have right := List.all_eq_true.mp following scope member
  cases minimum : nullable scope.site with
  | false => rfl
  | true =>
      cases inside : contains scope first with
      | false => rfl
      | true =>
          have middleInside : contains scope middle = true := by
            simpa [minimum, inside] using left
          have lastInside : contains scope last = true := by
            simpa [minimum, middleInside] using right
          exact lastInside

def hardBefore (source : Source) (nullable : Address → Bool) (first last : Nat) : Bool :=
  source.before first last && sameNullableContext source nullable first last

theorem hard_before_is_transitive
    {source : Source} {nullable : Address → Bool} {first middle last : Nat}
    (prior : hardBefore source nullable first middle = true)
    (following : hardBefore source nullable middle last = true) :
    hardBefore source nullable first last = true := by
  have left := Bool.and_eq_true_iff.mp prior
  have right := Bool.and_eq_true_iff.mp following
  exact Bool.and_eq_true_iff.mpr ⟨source_before_is_transitive source left.1 right.1,
    same_nullable_context_is_transitive left.2 right.2⟩

theorem bounded_filter_edge_is_the_original_checked_hard_edge
    {source : Source} {nullable : Address → Bool} {first last : Nat}
    (firstBound : first < source.eventCount) (lastBound : last < source.eventCount)
    (checked : hardBefore source nullable first last = true) :
    hardEdge source nullable first last = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  exact source_before_with_checked_context_is_a_hard_edge
    (by simp [originalEdge, firstBound, lastBound, fields.1]) fields.2

def keep (source : Source) (nullable : Address → Bool) (event target : Nat) : Bool :=
  decide (event = target) || hardBefore source nullable event target

theorem keep_is_transitive
    {source : Source} {nullable : Address → Bool} {first middle last : Nat}
    (prior : keep source nullable first middle = true)
    (following : keep source nullable middle last = true) :
    keep source nullable first last = true := by
  rcases Bool.or_eq_true_iff.mp prior with same | earlier
  · have equal : first = middle := of_decide_eq_true same
    simpa only [equal] using following
  · rcases Bool.or_eq_true_iff.mp following with same | later
    · have equal : middle = last := of_decide_eq_true same
      exact Bool.or_eq_true_iff.mpr (.inr (by simpa only [equal] using earlier))
    · exact Bool.or_eq_true_iff.mpr (.inr (hard_before_is_transitive earlier later))

theorem actual_hard_dependency_satisfies_the_target_filter
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {first last : Point}
    (checked : hardDepends source nullable bindings first last = true) :
    keep source nullable first.event last.event = true := by
  have edge := (Bool.and_eq_true_iff.mp checked).2
  rcases Bool.or_eq_true_iff.mp edge with same | ordered
  · exact Bool.or_eq_true_iff.mpr (.inl same)
  · have parts := Bool.and_eq_true_iff.mp ordered
    have sourceEdge := (Bool.and_eq_true_iff.mp (hard_edges_are_original parts.1)).2
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨sourceEdge, parts.2⟩))

theorem checked_path_start_is_kept
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {target current : Point} {rest : List Point}
    (checked : hardPath source nullable bindings body target current rest = true) :
    keep source nullable current.event target.event = true := by
  induction rest generalizing current with
  | nil =>
      have equal : current = target := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
      simp [equal, keep]
  | cons next rest ih =>
      have fields := Bool.and_eq_true_iff.mp checked
      have step := (Bool.and_eq_true_iff.mp fields.1).2
      exact keep_is_transitive (actual_hard_dependency_satisfies_the_target_filter step)
        (ih fields.2)

theorem no_point_of_an_actual_checked_path_is_pruned
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {target current : Point} {rest : List Point}
    (checked : hardPath source nullable bindings body target current rest = true) :
    ((current :: rest).all fun point => keep source nullable point.event target.event) = true := by
  induction rest generalizing current with
  | nil => simpa using checked_path_start_is_kept checked
  | cons next rest ih =>
      have tail := ih (Bool.and_eq_true_iff.mp checked).2
      have head := checked_path_start_is_kept checked
      simp only [List.all_cons, head, Bool.true_and]
      exact tail

def targetedPut (source : Source) (nullable : Address → Bool) (target : Nat)
    (cache : OriginCache) (actor : Nat) (entry : Point × Witness) : OriginCache :=
  if keep source nullable entry.1.event target then put cache actor entry else cache

theorem a_filtered_update_preserves_every_constructed_origin_witness
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner actor target : Nat} {cache : OriginCache} {point : Point} {witness : Witness}
    (prior : originCacheValid source nullable bindings body owner cache)
    (binding : actor? bindings point = some actor)
    (checked : checkedWitness witness source nullable bindings body owner point = true) :
    originCacheValid source nullable bindings body owner
      (targetedPut source nullable target cache actor (point, witness)) := by
  unfold targetedPut
  split
  · exact replacing_one_origin_frontier_preserves_every_checked_witness prior binding checked
  · exact prior

theorem erased_filter_keeps_the_same_scalar_source_frontier
    (source : Source) (nullable : Address → Bool) (target : Nat)
    (cache : OriginCache) (actor : Nat) (entry : Point × Witness) :
    erase (targetedPut source nullable target cache actor entry) =
      if keep source nullable entry.1.event target
      then put (erase cache) actor entry.1.event else erase cache := by
  unfold targetedPut
  split
  · exact erasing_a_cache_update_keeps_exactly_the_original_source_row cache actor entry
  · rfl

theorem an_unordered_distinct_sibling_never_supplies_a_target_update
    {source : Source} {nullable : Address → Bool} {event target : Nat}
    (different : event ≠ target) (unordered : source.before event target = false) :
    keep source nullable event target = false := by
  simp [keep, hardBefore, different, unordered]

/- Literal finite scan control. These scalar updates mirror the Rust forward
origin loop for the route-free fixture. The source and actor Bindings below
are the original normalized program, not invented local ownership. -/
abbrev ScalarCache := Nat → Option Nat

def sourceHead (source : Source) (first event : Nat) : Bool :=
  (List.range (event - first)).all fun offset => !source.before (first + offset) event

def scan (filtered : Bool) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (first owner target : Nat) : List Nat → ScalarCache → Bool
  | [], _ => false
  | event :: rest, cache =>
      if filtered && !keep source nullable event target then
        scan filtered source nullable bindings first owner target rest cache
      else match row? bindings event with
      | none => scan filtered source nullable bindings first owner target rest cache
      | some row =>
          let seed := row.senderActor == owner && sourceHead source first event
          let reached := seed || (cache row.senderActor).any
            (fun prior => hardBefore source nullable prior event)
          let withSeed := if seed then put cache row.senderActor event else cache
          let next := if reached then put withSeed row.receiverActor event else withSeed
          if event == target then reached
          else scan filtered source nullable bindings first owner target rest next

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver role : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key role)⟩

def fixtureBody : Source :=
  .seq (.send (wire 14 32 60))
    (.par (.send (wire 32 78 194)) (.send (wire 14 32 101)))

def fixtureSource : Source :=
  .seq (.seq (.send (loan 15 67 14))
    (.seq (.send (loan 15 67 32))
      (.seq (.send (loan 11 67 78))
        (.seq (.send (loan 11 67 65)) (.send (loan 45 67 44))))))
    (.seq (.roll fixtureBody)
      (.par (.send (loan 67 15 14))
        (.par (.send (loan 67 15 32))
          (.par (.send (loan 67 11 78))
            (.par (.send (loan 67 11 65)) (.send (loan 67 45 44)))))))

def fixtureRows : Rows := [
  (0, ⟨loan 15 67 14, 15, 67⟩), (1, ⟨loan 15 67 32, 15, 67⟩),
  (2, ⟨loan 11 67 78, 11, 67⟩), (3, ⟨loan 11 67 65, 11, 67⟩),
  (4, ⟨loan 45 67 44, 45, 67⟩), (5, ⟨wire 14 32 60, 67, 67⟩),
  (6, ⟨wire 32 78 194, 67, 67⟩), (7, ⟨wire 14 32 101, 67, 67⟩),
  (8, ⟨loan 67 15 14, 67, 15⟩), (9, ⟨loan 67 15 32, 67, 15⟩),
  (10, ⟨loan 67 11 78, 67, 11⟩), (11, ⟨loan 67 11 65, 67, 11⟩),
  (12, ⟨loan 67 45 44, 67, 45⟩)]

def fixtureNullable (site : Address) : Bool := site == [0, 1]

theorem fixture_bindings_have_the_original_unique_issuance :
    (normalize fixtureSource).map (fun normalized => normalized.paths.map (·.bindings)) =
      some [fixtureRows] := by decide

theorem the_actual_parallel_sibling_is_not_a_predecessor :
    hardBefore fixtureSource fixtureNullable 5 7 = true ∧
    hardBefore fixtureSource fixtureNullable 6 7 = false ∧
    keep fixtureSource fixtureNullable 6 7 = false := by decide

theorem the_original_single_frontier_loses_the_root_for_the_sibling :
    scan false fixtureSource fixtureNullable fixtureRows 5 67 7 [5, 6, 7]
      (fun _ => none) = false := by decide

theorem target_filter_recovers_the_real_root_without_serializing_the_siblings :
    scan true fixtureSource fixtureNullable fixtureRows 5 67 7 [5, 6, 7]
      (fun _ => none) = true ∧
    fixtureSource.before 6 7 = false ∧ fixtureSource.before 7 6 = false := by decide

theorem optional_inner_parent_is_still_rejected :
    keep nestedSource nestedNullable 1 2 = false := by decide

end Hibana.NullableTerminalTarget
