import Hibana.NullableFieldProjection

set_option autoImplicit false

/-!
Candidate 242. This initial source is a draft until adjacent strict receipts
establish actual acceptance. The frozen Rust patch is a separate input.

The generic memo model admits every pure Result Bool query, every finite slot
function, arbitrary collisions, and every cache reachable from empty by normal
answers. Faults are not installed. The source model calls the unchanged bounds,
full-atom, scope-kind, raw-marker and tag getters; those calls can fault.
In particular, bounds returning None is distinct from ScopeId::none causing
the original local_ordinal invariant fault.

This proves returned results and fault identity, not immutable load traces,
panic diagnostics/unwind hooks, machine time, or allocator success. The actor
cache consumes resident bytes. The original exact-size slab allocation domain
is not claimed unchanged; these statements apply after successful allocation.
-/
namespace Hibana.SourceQueryMemo

abbrev Cache (Key : Type) (capacity : Nat) :=
  Fin capacity → Option (Key × Bool)

def empty {Key : Type} {capacity : Nat} : Cache Key capacity := fun _ => none

def Coherent {Key Error : Type} {capacity : Nat}
    (query : Key → Except Error Bool) (cache : Cache Key capacity) : Prop :=
  ∀ index key answer, cache index = some (key, answer) → query key = .ok answer

def install {Key : Type} {capacity : Nat}
    (cache : Cache Key capacity) (index : Fin capacity) (key : Key) (answer : Bool) :
    Cache Key capacity :=
  fun observed => if observed = index then some (key, answer) else cache observed

def miss {Key Error : Type} {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key : Key) :
    Except Error Bool × Cache Key capacity :=
  match query key with
  | .error error => (.error error, cache)
  | .ok answer => (.ok answer, install cache (slot key) key answer)

def memo {Key Error : Type} [DecidableEq Key] {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key : Key) :
    Except Error Bool × Cache Key capacity :=
  match cache (slot key) with
  | none => miss query slot cache key
  | some (oldKey, answer) =>
      if oldKey = key then (.ok answer, cache) else miss query slot cache key

theorem empty_cache_coherent {Key Error : Type} {capacity : Nat}
    (query : Key → Except Error Bool) :
    Coherent query (empty : Cache Key capacity) := by
  intro index key answer found
  simp [empty] at found

theorem install_normal_answer_preserves_coherence
    {Key Error : Type} {capacity : Nat}
    (query : Key → Except Error Bool) (cache : Cache Key capacity)
    (index : Fin capacity) (key : Key) (answer : Bool)
    (coherent : Coherent query cache) (returned : query key = .ok answer) :
    Coherent query (install cache index key answer) := by
  intro observed seenKey seenAnswer found
  by_cases same : observed = index
  · have pairEq : (key, answer) = (seenKey, seenAnswer) := by
      exact Option.some.inj (by simpa [install, same] using found)
    cases pairEq
    exact returned
  · exact coherent observed seenKey seenAnswer (by simpa [install, same] using found)

private theorem miss_refines
    {Key Error : Type} {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key : Key) (coherent : Coherent query cache) :
    (miss query slot cache key).1 = query key ∧
      Coherent query (miss query slot cache key).2 ∧
      (∀ error, query key = .error error → (miss query slot cache key).2 = cache) := by
  cases returned : query key with
  | error error => simp [miss, returned, coherent]
  | ok answer =>
      refine ⟨?_, ?_, ?_⟩
      · simp [miss, returned]
      · simpa [miss, returned] using
          install_normal_answer_preserves_coherence query cache (slot key) key answer
            coherent returned
      · intro error failed
        cases failed

theorem memo_refines_original_query
    {Key Error : Type} [DecidableEq Key] {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key : Key) (coherent : Coherent query cache) :
    (memo query slot cache key).1 = query key ∧
      Coherent query (memo query slot cache key).2 ∧
      (∀ error, query key = .error error → (memo query slot cache key).2 = cache) := by
  cases stored : cache (slot key) with
  | none => simpa [memo, stored] using miss_refines query slot cache key coherent
  | some entry =>
      rcases entry with ⟨oldKey, answer⟩
      by_cases same : oldKey = key
      · subst oldKey
        have returned := coherent (slot key) key answer stored
        refine ⟨?_, ?_, ?_⟩
        · simp [memo, stored, returned]
        · simpa [memo, stored] using coherent
        · intro error failed
          rw [returned] at failed
          cases failed
      · simpa [memo, stored, same] using miss_refines query slot cache key coherent

theorem full_key_hit_returns_stored_answer
    {Key Error : Type} [DecidableEq Key] {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key : Key) (answer : Bool)
    (stored : cache (slot key) = some (key, answer)) :
    memo query slot cache key = (.ok answer, cache) := by
  simp [memo, stored]

theorem colliding_different_key_recomputes
    {Key Error : Type} [DecidableEq Key] {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key oldKey : Key) (answer : Bool)
    (stored : cache (slot key) = some (oldKey, answer)) (different : oldKey ≠ key) :
    memo query slot cache key = miss query slot cache key := by
  simp [memo, stored, different]

theorem query_fault_is_preserved_without_cache_write
    {Key Error : Type} [DecidableEq Key] {capacity : Nat}
    (query : Key → Except Error Bool) (slot : Key → Fin capacity)
    (cache : Cache Key capacity) (key : Key) (error : Error)
    (coherent : Coherent query cache) (failed : query key = .error error) :
    memo query slot cache key = (.error error, cache) := by
  have spec := memo_refines_original_query query slot cache key coherent
  apply Prod.ext
  · exact spec.1.trans failed
  · exact spec.2.2 error failed

theorem reset_is_coherent_for_any_new_program
    {Key Error : Type} {capacity : Nat}
    (newQuery : Key → Except Error Bool) :
    Coherent newQuery (empty : Cache Key capacity) :=
  empty_cache_coherent newQuery

abbrev Scope := UInt16
abbrev Role := UInt8
abbrev Fault := NullableFieldProjection.Fault
abbrev Result (Value : Type) := Except Fault Value
abbrev Atom := NullableFieldProjection.Atom
abbrev ScopeRole := Scope × Role

/-- Result includes faults from the original getter, including sentinel scope
local_ordinal failure. No row uniqueness, density, or nonempty bound is assumed. -/
structure Program where
  bounds : Scope → Result (Option (Nat × Nat × Nat))
  fullAtom : Nat → Result Atom
  isRoll : Scope → Result Bool
  markerCount : Nat
  markerScope : Nat → Result Scope
  markerTag : Nat → Result UInt8

def atomUses (role : Role) (atom : Atom) : Bool :=
  decide (atom.fromRole = role) || decide (atom.toRole = role) ||
    decide (atom.payload = NullableFieldProjection.Payload.endpoint role)

/-- The full existing atom getter is called before any field predicate.
A true predicate ends the original .any scan without touching the suffix. -/
def scanAtoms (program : Program) (role : Role) : List Nat → Result Bool
  | [] => .ok false
  | event :: rest =>
      match program.fullAtom event with
      | .error error => .error error
      | .ok atom =>
          if atomUses role atom = true then .ok true else scanAtoms program role rest

def scopeUses (program : Program) (key : ScopeRole) : Result Bool :=
  match program.bounds key.1 with
  | .error error => .error error
  | .ok none => .ok true
  | .ok (some (first, _, stop)) =>
      scanAtoms program key.2 (List.range' first (stop - first))

/-- Matches the original raw-scope read followed by a conditional tag read.
Only the first matching enter supplies its exact nullable bit. -/
def scanFirstEnter (program : Program) (scope : Scope) : List Nat → Result Bool
  | [] => .error .invariant
  | marker :: rest =>
      match program.markerScope marker with
      | .error error => .error error
      | .ok rawScope =>
          if rawScope = scope then
            match program.markerTag marker with
            | .error error => .error error
            | .ok tag =>
                if tag &&& (3 : UInt8) = 0 then .ok ((tag &&& (8 : UInt8)) != 0)
                else scanFirstEnter program scope rest
          else scanFirstEnter program scope rest

def rollAllowsEmpty (program : Program) (scope : Scope) : Result Bool :=
  match program.isRoll scope with
  | .error error => .error error
  | .ok false => .ok false
  | .ok true => scanFirstEnter program scope (List.range program.markerCount)

theorem bounds_fault_is_not_missing_scope
    (program : Program) (key : ScopeRole) (error : Fault)
    (failed : program.bounds key.1 = .error error) :
    scopeUses program key = .error error := by
  simp [scopeUses, failed]

theorem normal_missing_bounds_remain_conservative
    (program : Program) (key : ScopeRole)
    (missing : program.bounds key.1 = .ok none) :
    scopeUses program key = .ok true := by
  simp [scopeUses, missing]

theorem first_matching_atom_keeps_short_circuit
    (program : Program) (role : Role) (event : Nat) (rest : List Nat) (atom : Atom)
    (read : program.fullAtom event = .ok atom) (uses : atomUses role atom = true) :
    scanAtoms program role (event :: rest) = .ok true := by
  simp [scanAtoms, read, uses]

theorem full_atom_fault_before_a_match_is_preserved
    (program : Program) (role : Role) (event : Nat) (rest : List Nat) (error : Fault)
    (failed : program.fullAtom event = .error error) :
    scanAtoms program role (event :: rest) = .error error := by
  simp [scanAtoms, failed]

theorem non_roll_kind_returns_false_before_marker_reads
    (program : Program) (scope : Scope) (notRoll : program.isRoll scope = .ok false) :
    rollAllowsEmpty program scope = .ok false := by
  simp [rollAllowsEmpty, notRoll]

theorem first_matching_enter_keeps_its_bit_and_ignores_suffix
    (program : Program) (scope : Scope) (marker : Nat) (rest : List Nat) (tag : UInt8)
    (same : program.markerScope marker = .ok scope)
    (read : program.markerTag marker = .ok tag) (enter : tag &&& (3 : UInt8) = 0) :
    scanFirstEnter program scope (marker :: rest) = .ok ((tag &&& (8 : UInt8)) != 0) := by
  simp [scanFirstEnter, same, read, enter]

theorem unrelated_marker_does_not_read_its_tag
    (program : Program) (scope rawScope : Scope) (marker : Nat) (rest : List Nat)
    (read : program.markerScope marker = .ok rawScope) (different : rawScope ≠ scope) :
    scanFirstEnter program scope (marker :: rest) = scanFirstEnter program scope rest := by
  simp [scanFirstEnter, read, different]

theorem missing_matching_enter_remains_fault
    (program : Program) (scope : Scope) :
    scanFirstEnter program scope [] = .error .invariant := rfl

def roleSlot (key : ScopeRole) : Fin 32 :=
  ⟨(Nat.xor key.1.toNat (key.2.toNat * 17)) % 32, Nat.mod_lt _ (by decide)⟩

def rollSlot (scope : Scope) : Fin 16 :=
  ⟨scope.toNat % 16, Nat.mod_lt _ (by decide)⟩

theorem role_hash_multiplication_fits_sixteen_bits
    (role : Role) : role.toNat * 17 < 65536 := by
  have bound := role.toNat_lt
  omega

structure ContextCache where
  roles : Cache ScopeRole 32
  rolls : Cache Scope 16

def newContextCache : ContextCache := { roles := empty, rolls := empty }

def ContextCoherent (program : Program) (cache : ContextCache) : Prop :=
  Coherent (scopeUses program) cache.roles ∧ Coherent (rollAllowsEmpty program) cache.rolls

def cachedScopeUses (program : Program) (cache : ContextCache) (scope : Scope) (role : Role) :
    Result Bool × ContextCache :=
  let step := memo (scopeUses program) roleSlot cache.roles (scope, role)
  (step.1, { cache with roles := step.2 })

def cachedRollAllowsEmpty (program : Program) (cache : ContextCache) (scope : Scope) :
    Result Bool × ContextCache :=
  let step := memo (rollAllowsEmpty program) rollSlot cache.rolls scope
  (step.1, { cache with rolls := step.2 })

theorem new_context_cache_is_coherent (program : Program) :
    ContextCoherent program newContextCache :=
  ⟨empty_cache_coherent _, empty_cache_coherent _⟩

theorem cached_scope_query_refines_and_keeps_roll_cache
    (program : Program) (cache : ContextCache) (scope : Scope) (role : Role)
    (coherent : ContextCoherent program cache) :
    (cachedScopeUses program cache scope role).1 = scopeUses program (scope, role) ∧
      ContextCoherent program (cachedScopeUses program cache scope role).2 ∧
      (cachedScopeUses program cache scope role).2.rolls = cache.rolls := by
  have spec := memo_refines_original_query (scopeUses program) roleSlot cache.roles
    (scope, role) coherent.1
  exact ⟨spec.1, ⟨spec.2.1, coherent.2⟩, rfl⟩

theorem cached_roll_query_refines_and_keeps_role_cache
    (program : Program) (cache : ContextCache) (scope : Scope)
    (coherent : ContextCoherent program cache) :
    (cachedRollAllowsEmpty program cache scope).1 = rollAllowsEmpty program scope ∧
      ContextCoherent program (cachedRollAllowsEmpty program cache scope).2 ∧
      (cachedRollAllowsEmpty program cache scope).2.roles = cache.roles := by
  have spec := memo_refines_original_query (rollAllowsEmpty program) rollSlot cache.rolls
    scope coherent.2
  exact ⟨spec.1, ⟨coherent.1, spec.2.1⟩, rfl⟩

/-- Progress includes arbitrary cursor, I/O, pending, custody and authority
state. A progress action can replace all of it, without altering the program.
Reset is a fresh initialization for the same program; new-program coherence
is already universal in new_context_cache_is_coherent. -/
inductive Action (Progress : Type) where
  | scope (scope : Scope) (role : Role)
  | roll (scope : Scope)
  | progress (next : Progress)
  | reset (next : Progress)

def plainTrace {Progress : Type} (program : Program) :
    Progress → List (Action Progress) → List (Result Bool) × Progress
  | progress, [] => ([], progress)
  | progress, .scope scope role :: rest =>
      let tail := plainTrace program progress rest
      (scopeUses program (scope, role) :: tail.1, tail.2)
  | progress, .roll scope :: rest =>
      let tail := plainTrace program progress rest
      (rollAllowsEmpty program scope :: tail.1, tail.2)
  | _, .progress next :: rest => plainTrace program next rest
  | _, .reset next :: rest => plainTrace program next rest

def cachedTrace {Progress : Type} (program : Program) :
    ContextCache → Progress → List (Action Progress) →
      List (Result Bool) × Progress × ContextCache
  | cache, progress, [] => ([], progress, cache)
  | cache, progress, .scope scope role :: rest =>
      let step := cachedScopeUses program cache scope role
      let tail := cachedTrace program step.2 progress rest
      (step.1 :: tail.1, tail.2.1, tail.2.2)
  | cache, progress, .roll scope :: rest =>
      let step := cachedRollAllowsEmpty program cache scope
      let tail := cachedTrace program step.2 progress rest
      (step.1 :: tail.1, tail.2.1, tail.2.2)
  | cache, _, .progress next :: rest => cachedTrace program cache next rest
  | _, _, .reset next :: rest => cachedTrace program newContextCache next rest

theorem arbitrary_query_progress_and_reset_trace_refines
    {Progress : Type} (program : Program) (cache : ContextCache)
    (progress : Progress) (actions : List (Action Progress))
    (coherent : ContextCoherent program cache) :
    (cachedTrace program cache progress actions).1 = (plainTrace program progress actions).1 ∧
      (cachedTrace program cache progress actions).2.1 = (plainTrace program progress actions).2 ∧
      ContextCoherent program (cachedTrace program cache progress actions).2.2 := by
  induction actions generalizing cache progress with
  | nil => exact ⟨rfl, rfl, coherent⟩
  | cons action rest ih =>
      cases action with
      | scope scope role =>
          have step := cached_scope_query_refines_and_keeps_roll_cache
            program cache scope role coherent
          have tail := ih (cache := (cachedScopeUses program cache scope role).2)
            (progress := progress) step.2.1
          refine ⟨?_, tail.2.1, tail.2.2⟩
          change _ :: _ = _ :: _
          rw [step.1, tail.1]
      | roll scope =>
          have step := cached_roll_query_refines_and_keeps_role_cache program cache scope coherent
          have tail := ih (cache := (cachedRollAllowsEmpty program cache scope).2)
            (progress := progress) step.2.1
          refine ⟨?_, tail.2.1, tail.2.2⟩
          change _ :: _ = _ :: _
          rw [step.1, tail.1]
      | progress next => exact ih (cache := cache) (progress := next) coherent
      | reset next =>
          exact ih (cache := newContextCache) (progress := next)
            (new_context_cache_is_coherent program)

theorem initialized_context_preserves_every_query_trace
    {Progress : Type} (program : Program) (progress : Progress)
    (actions : List (Action Progress)) :
    (cachedTrace program newContextCache progress actions).1 =
      (plainTrace program progress actions).1 ∧
      (cachedTrace program newContextCache progress actions).2.1 =
        (plainTrace program progress actions).2 := by
  have result := arbitrary_query_progress_and_reset_trace_refines
    program newContextCache progress actions (new_context_cache_is_coherent program)
  exact ⟨result.1, result.2.1⟩

end Hibana.SourceQueryMemo
