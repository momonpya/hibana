import Hibana.ResidentRollQuery

set_option autoImplicit false

/-!
D253 uncached resident-query composition over the accepted C251 theorem.
The exact source and accepted dependency bindings are recorded with this model.

The Rust layer uses only the unchanged C251 resident hint and immutable source
query. It never touches ActorContext caches. None falls back to the complete
original raw nullable_roll_precedes, keeping its existing minimum guard first.
Some true runs the byte-identical shared bounds/order tail; Some false returns.

The C251 complete constructor is the only image premise. Scope presence,
uniqueness, a successful lookup and an independent source-answer oracle are not
premises. Source identities represent exact immutable program pointers.

The Action model preserves full arbitrary progress/cache state and ordered
callback trace. It models invariant outcomes, not native unwind hooks, instruction
counts, immutable-load traces, allocation cost or elapsed time.
-/
namespace Hibana.NullableRollPrecedes

abbrev QueryResult (Value : Type) := ResidentRollQuery.Result Value
abbrev Source := ResidentRollQuery.Source
abbrev Resident := ResidentRollQuery.Resident
abbrev ContextCache := ResidentRollQuery.ContextCache
abbrev Action (State Trace Value : Type) :=
  NullableFieldProjection.Action State Trace Value

/-- A pure source result leaves every state field and the callback log alone. -/
def queryAction {State Trace : Type} (result : QueryResult Bool) :
    Action State Trace Bool :=
  NullableFieldProjection.pureRead (ResidentRollQuery.actionResult result)

/-- The original minimum guard, before any bounds/count/source-order tail. -/
def minimumThen {State Trace : Type} (result : QueryResult Bool)
    (tail : Action State Trace Bool) : Action State Trace Bool :=
  NullableFieldProjection.bindAction (queryAction result) fun allowsEmpty =>
    if allowsEmpty then tail else NullableFieldProjection.pureRead (.ok false)

/-- Literal D253 match: None calls the complete original raw entry; no hint
branch reads or writes a memo cell. -/
def hintedThen {State Trace : Type} (hint : QueryResult (Option Bool))
    (raw : QueryResult Bool) (tail : Action State Trace Bool) :
    Action State Trace Bool :=
  match hint with
  | .error error => queryAction (.error error)
  | .ok none => minimumThen raw tail
  | .ok (some false) => NullableFieldProjection.pureRead (.ok false)
  | .ok (some true) => tail

private def resolveHint (hint : QueryResult (Option Bool))
    (raw : QueryResult Bool) : QueryResult Bool :=
  match hint with
  | .error error => .error error
  | .ok none => raw
  | .ok (some answer) => .ok answer

private theorem literal_hint_split_is_the_same_lazy_minimum
    {State Trace : Type} (hint : QueryResult (Option Bool))
    (raw : QueryResult Bool) (tail : Action State Trace Bool) :
    hintedThen hint raw tail = minimumThen (resolveHint hint raw) tail := by
  cases hint with
  | error error => rfl
  | ok option =>
      cases option with
      | none => rfl
      | some answer =>
          cases answer with
          | false => rfl
          | true => rfl

/-- The extracted Rust tail retains this exact lazy order. The access actions
are arbitrary: a missing bound, an invariant failure, or a later callback are
not silently removed or moved before an earlier guard. Natural ordinals model
the unchanged usize comparisons; no new arithmetic is introduced by D253. -/
structure Bounds where
  first : Nat
  middle : Nat
  stop : Nat

def literalPrecedesTail {State Trace : Type}
    (bounds : Action State Trace (Option Bounds))
    (atomCount : Action State Trace Nat)
    (precedes : Nat → Nat → Action State Trace Bool)
    (after : Nat) : Action State Trace Bool :=
  NullableFieldProjection.bindAction bounds fun found =>
    match found with
    | none => NullableFieldProjection.pureRead (.ok false)
    | some range =>
        if range.first < range.stop then
          if range.stop ≤ after then
            NullableFieldProjection.bindAction atomCount fun count =>
              if after < count then precedes (range.stop - 1) after
              else NullableFieldProjection.pureRead (.ok false)
          else NullableFieldProjection.pureRead (.ok false)
        else NullableFieldProjection.pureRead (.ok false)

private theorem original_first_guard_protects_the_same_subtraction
    (first stop : Nat) (before : first < stop) : 0 < stop := by
  exact Nat.lt_of_le_of_lt (Nat.zero_le first) before

/-- Explicit full-state/cache framing for every result, including faults.
No cache coherence or successful-return premise is used. -/
theorem direct_query_never_changes_state_cache_or_callback_trace
    {State Trace : Type} (result : QueryResult Bool)
    (state : State × ContextCache) :
    (queryAction (State := State × ContextCache) (Trace := Trace) result state).2 =
      (state, []) := by
  rfl

/-- The two cursor minimum guards use the existing C251 exact-query theorem,
without the cached wrapper and without an extra constructor premise. -/
theorem direct_minimum_keeps_the_entire_result_and_state
    {Identity State Trace : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident)
    (checked : ResidentRollQuery.accepted (sources residentProgram) resident = true)
    (scope : UInt16) :
    queryAction (State := State × ContextCache) (Trace := Trace)
      (ResidentRollQuery.queryWithResident sources wanted residentProgram resident scope) =
    queryAction (ResidentRollQuery.sourceQuery (sources wanted) scope) := by
  rw [ResidentRollQuery.exact_program_binding_and_lazy_fallback_keep_the_whole_query
    sources wanted residentProgram resident checked]

/-- Covers the kernel ten and cursor two precedes call positions. The arbitrary
tail includes the literalPrecedesTail above, as well as any allowed subsequent
fault/state/trace behavior. None remains the whole raw query plus that tail. -/
theorem nullable_precedes_keeps_the_whole_arbitrary_tail_action
    {Identity State Trace : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident)
    (checked : ResidentRollQuery.accepted (sources residentProgram) resident = true)
    (scope : UInt16) (tail : Action (State × ContextCache) Trace Bool) :
    hintedThen (ResidentRollQuery.boundHint wanted residentProgram resident scope)
      (ResidentRollQuery.sourceQuery (sources wanted) scope) tail =
    minimumThen (ResidentRollQuery.sourceQuery (sources wanted) scope) tail := by
  rw [literal_hint_split_is_the_same_lazy_minimum]
  change minimumThen
    (ResidentRollQuery.queryWithResident sources wanted residentProgram resident scope) tail = _
  rw [ResidentRollQuery.exact_program_binding_and_lazy_fallback_keep_the_whole_query
    sources wanted residentProgram resident checked]

/-- Same existing bindAction semantics, with an arbitrary whole query action.
The guard can skip or fail, and the continuation can mutate every state field. -/
def surrounded {State Trace Value : Type}
    (guard : Action State Trace Bool) (query : Action State Trace Bool)
    (next : Bool → Action State Trace Value)
    (skipped : Action State Trace Value) : Action State Trace Value :=
  NullableFieldProjection.bindAction guard fun proceed =>
    if proceed then NullableFieldProjection.bindAction query next else skipped

/-- The original positions of every required/selected/actor/completion callback
are preserved for both the two direct guards and the twelve precedes consumers.
No statement claims those live callbacks can be cached across progress changes. -/
theorem arbitrary_outer_guards_and_callbacks_preserve_both_query_forms
    {Identity State Trace Value : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident)
    (checked : ResidentRollQuery.accepted (sources residentProgram) resident = true)
    (scope : UInt16)
    (guard : Action (State × ContextCache) Trace Bool)
    (tail : Action (State × ContextCache) Trace Bool)
    (next : Bool → Action (State × ContextCache) Trace Value)
    (skipped : Action (State × ContextCache) Trace Value) :
    surrounded guard
      (queryAction
        (ResidentRollQuery.queryWithResident sources wanted residentProgram resident scope))
      next skipped =
      surrounded guard
        (queryAction (ResidentRollQuery.sourceQuery (sources wanted) scope)) next skipped ∧
    surrounded guard
      (hintedThen (ResidentRollQuery.boundHint wanted residentProgram resident scope)
        (ResidentRollQuery.sourceQuery (sources wanted) scope) tail) next skipped =
      surrounded guard
        (minimumThen (ResidentRollQuery.sourceQuery (sources wanted) scope) tail) next skipped := by
  constructor
  · rw [direct_minimum_keeps_the_entire_result_and_state
      sources wanted residentProgram resident checked scope]
  · rw [nullable_precedes_keeps_the_whole_arbitrary_tail_action
      sources wanted residentProgram resident checked scope tail]

end Hibana.NullableRollPrecedes
