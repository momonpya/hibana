import Hibana.NullableTerminalCut

set_option autoImplicit false

namespace Hibana.NullableTerminalSearch
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableHardOrigins NullableTerminalCut

/- The Rust terminal catalogue uses temporary actor-indexed search scratch.
This module proves the witness constructors behind that search. Erasing the
proof-only path leaves only the cached original source point; no runtime
owner, progress, observation or completion table is introduced. Every edge
must still pass the literal source/actor/route/min-zero-context checks.
-/

theorem extend_checked_hard_path
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {initial current next : Point} {rest : List Point}
    (path : hardPath source nullable bindings body current initial rest = true)
    (edge : hardDepends source nullable bindings current next = true)
    (inside : body.contains bindings next = true) :
    hardPath source nullable bindings body next initial (rest ++ [next]) = true := by
  induction rest generalizing initial with
  | nil =>
      have checked := Bool.and_eq_true_iff.mp path
      have same : initial = current := of_decide_eq_true checked.2
      subst initial
      simp [hardPath, checked.1, edge, inside]
  | cons middle rest ih =>
      have checked := Bool.and_eq_true_iff.mp path
      have step := Bool.and_eq_true_iff.mp checked.1
      have tail := ih checked.2
      simp only [List.cons_append, hardPath, step.1, step.2, Bool.true_and]
      exact tail

def extendOrigin (witness : Witness) (next : Point) : Witness :=
  { witness with rest := witness.rest ++ [next] }

theorem extend_origin_keeps_the_real_original_owner_seed
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {witness : Witness} {current next : Point}
    (checked : checkedWitness witness source nullable bindings body owner current = true)
    (edge : hardDepends source nullable bindings current next = true)
    (inside : body.contains bindings next = true) :
    checkedWitness (extendOrigin witness next) source nullable bindings body owner next = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have path := extend_checked_hard_path fields.2 edge inside
  exact Bool.and_eq_true_iff.mpr ⟨fields.1, path⟩

theorem an_actual_owner_point_initializes_an_origin_witness
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {point : Point}
    (actor : actor? bindings point = some owner)
    (inside : body.contains bindings point = true) :
    checkedWitness ⟨body.identity, point, []⟩ source nullable bindings body owner point = true := by
  simp [checkedWitness, hardPath, actor, inside]

def prependFinish (witness : FinishWitness) (current : Point) : FinishWitness :=
  { witness with rest := current :: witness.rest }

theorem prepend_finish_keeps_the_same_actual_terminal_sink
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {witness : FinishWitness} {current prior : Point}
    (checked : witness.check source nullable bindings body owner current = true)
    (edge : hardDepends source nullable bindings prior current = true)
    (inside : body.contains bindings prior = true) :
    (prependFinish witness current).check source nullable bindings body owner prior = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have path : hardPath source nullable bindings body (.committed witness.sink) prior
      (current :: witness.rest) = true := by
    simp only [hardPath, inside, edge, Bool.true_and]
    exact fields.2
  exact Bool.and_eq_true_iff.mpr ⟨fields.1, path⟩

theorem a_real_owner_commit_initializes_a_terminal_witness
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {sink : ActionId}
    (actor : actor? bindings (.committed sink) = some owner)
    (inside : body.contains bindings (.committed sink) = true) :
    (FinishWitness.mk body.identity sink []).check source nullable bindings body owner
      (.committed sink) = true := by
  simp [FinishWitness.check, hardPath, actor, inside]

abbrev OriginCache := Nat → Option (Point × Witness)
abbrev FinishCache := Nat → Option (Point × FinishWitness)

def originCacheValid (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (cache : OriginCache) : Prop :=
  ∀ actor entry, cache actor = some entry →
    actor? bindings entry.1 = some actor ∧
    checkedWitness entry.2 source nullable bindings body owner entry.1 = true

def finishCacheValid (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (visible : Point → Bool) (cache : FinishCache) : Prop :=
  ∀ actor entry, cache actor = some entry →
    actor? bindings entry.1 = some actor ∧
    entry.2.check source nullable bindings body owner entry.1 = true ∧
    visible (.committed entry.2.sink) = true

def put {α : Type} (cache : Nat → Option α) (actor : Nat) (entry : α) : Nat → Option α :=
  fun candidate => if candidate = actor then some entry else cache candidate

def erase {α : Type} (cache : Nat → Option (Point × α)) : Nat → Option Nat :=
  fun actor => (cache actor).map (fun entry => entry.1.event)

theorem erasing_a_cache_update_keeps_exactly_the_original_source_row
    {α : Type} (cache : Nat → Option (Point × α)) (actor : Nat) (entry : Point × α) :
    erase (put cache actor entry) = put (erase cache) actor entry.1.event := by
  funext candidate
  by_cases same : candidate = actor <;> simp [erase, put, same]

theorem empty_origin_search_has_no_invented_knowledge
    (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) :
    originCacheValid source nullable bindings body owner (fun _ => none) := by
  intro actor entry found
  cases found

theorem empty_terminal_search_has_no_invented_receipt
    (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (visible : Point → Bool) :
    finishCacheValid source nullable bindings body owner visible (fun _ => none) := by
  intro actor entry found
  cases found

theorem replacing_one_origin_frontier_preserves_every_checked_witness
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner actor : Nat} {cache : OriginCache} {point : Point} {witness : Witness}
    (prior : originCacheValid source nullable bindings body owner cache)
    (binding : actor? bindings point = some actor)
    (checked : checkedWitness witness source nullable bindings body owner point = true) :
    originCacheValid source nullable bindings body owner (put cache actor (point, witness)) := by
  intro candidate entry found
  by_cases same : candidate = actor
  · have equal : entry = (point, witness) := by simpa [put, same] using found.symm
    subst entry
    simpa only [same] using And.intro binding checked
  · exact prior candidate entry (by simpa [put, same] using found)

theorem replacing_one_terminal_frontier_preserves_actual_sink_evidence
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner actor : Nat} {visible : Point → Bool} {cache : FinishCache}
    {point : Point} {witness : FinishWitness}
    (prior : finishCacheValid source nullable bindings body owner visible cache)
    (binding : actor? bindings point = some actor)
    (checked : witness.check source nullable bindings body owner point = true)
    (actual : visible (.committed witness.sink) = true) :
    finishCacheValid source nullable bindings body owner visible (put cache actor (point, witness)) := by
  intro candidate entry found
  by_cases same : candidate = actor
  · have equal : entry = (point, witness) := by simpa [put, same] using found.symm
    subst entry
    simpa only [same] using And.intro binding (And.intro checked actual)
  · exact prior candidate entry (by simpa [put, same] using found)

end Hibana.NullableTerminalSearch
