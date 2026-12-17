import Hibana.SourceQueryMemo

set_option autoImplicit false

/-!
Candidate 257. This isolated composition is unaccepted until actual strict
receipts exist. It uses the accepted 233 byte/count/fault projection equations
and the unchanged 242 source query/cache definitions. It adds no constructor,
cache, program-identity, row-validity or scope-density assumption.

The same immutable image supplies both existing field getters. Bounds remain
an arbitrary Result: a fault is not normal missing bounds. The scan keeps its
first true result and does not inspect the suffix. Equality of the complete
cached pair holds for arbitrary preexisting cache contents, including hits,
collisions and the untouched Roll cache used by current C251.

Immutable byte-load traces, panic diagnostic text/unwind hooks, allocation,
machine time and whole-program liveness are outside the accepted source model.
-/
namespace Hibana.ScopeQueryFieldProjection

open NullableFieldProjection (Image Result acceptedImage mapResult fullEvent
  oldRoles newRoles oldEndpoint newEndpoint)
open SourceQueryMemo (Program Role Scope ScopeRole ContextCache)

/-- The same source program with its actual immutable image getter made
explicit. Every unrelated getter and bounds Result is retained. -/
def withImage (program : Program) (image : Image) : Program :=
  { program with fullAtom := fullEvent image }

def oldEventUses (image : Image) (event : Nat) (role : Role) : Result Bool :=
  mapResult (SourceQueryMemo.atomUses role) (fullEvent image event)

/-- Rust's existing roles getter executes first. Endpoint is read only when
both role comparisons are false, preserving the exact third-party resource. -/
def projectedEventUses (image : Image) (event : Nat) (role : Role) : Result Bool :=
  match newRoles image event with
  | .error error => .error error
  | .ok roles =>
      if decide (roles.1 = role) || decide (roles.2 = role) then .ok true
      else mapResult (fun endpoint => decide (endpoint = some role))
        (newEndpoint image event)

theorem lazy_field_predicate_preserves_result_and_fault
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (event : Nat) (role : Role) :
    oldEventUses image event role = projectedEventUses image event role := by
  unfold oldEventUses projectedEventUses
  rw [← NullableFieldProjection.existing_roles_getter_is_exact
    image remainingChecks accepted event]
  rw [← NullableFieldProjection.existing_endpoint_getter_is_exact
    image remainingChecks accepted event]
  unfold oldRoles oldEndpoint
  cases read : fullEvent image event with
  | error error => rfl
  | ok atom =>
      simp only [mapResult, SourceQueryMemo.atomUses]
      rw [NullableFieldProjection.endpoint_enum_equality_is_option_equality
        atom.payload role]
      cases rolesMatch :
          (decide (atom.fromRole = role) || decide (atom.toRole = role)) <;> rfl

def scanFields (image : Image) (role : Role) : List Nat → Result Bool
  | [] => .ok false
  | event :: rest =>
      match projectedEventUses image event role with
      | .error error => .error error
      | .ok «matches» => if «matches» = true then .ok true else scanFields image role rest

theorem ordered_scan_preserves_first_match_and_fault
    (program : Program) (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (role : Role) (events : List Nat) :
    SourceQueryMemo.scanAtoms (withImage program image) role events =
      scanFields image role events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
      simp only [SourceQueryMemo.scanAtoms, withImage, scanFields]
      rw [← lazy_field_predicate_preserves_result_and_fault
        image remainingChecks accepted event role]
      unfold oldEventUses
      cases read : fullEvent image event with
      | error error => rfl
      | ok atom =>
          simp only [mapResult]
          by_cases «matches» : SourceQueryMemo.atomUses role atom = true
          · simp [«matches»]
          · simpa [«matches»] using ih

def projectedScopeUses (program : Program) (image : Image) (key : ScopeRole) :
    Result Bool :=
  match program.bounds key.1 with
  | .error error => .error error
  | .ok none => .ok true
  | .ok (some (first, _, stop)) =>
      scanFields image key.2 (List.range' first (stop - first))

theorem original_bounds_and_scope_query_are_preserved
    (program : Program) (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (key : ScopeRole) :
    SourceQueryMemo.scopeUses (withImage program image) key =
      projectedScopeUses program image key := by
  cases bounds : program.bounds key.1 with
  | error error =>
      simp [SourceQueryMemo.scopeUses, projectedScopeUses, withImage, bounds]
  | ok available =>
      cases available with
      | none =>
          simp [SourceQueryMemo.scopeUses, projectedScopeUses, withImage, bounds]
      | some interval =>
          rcases interval with ⟨first, split, stop⟩
          simpa only [SourceQueryMemo.scopeUses, projectedScopeUses, withImage, bounds]
            using ordered_scan_preserves_first_match_and_fault
              program image remainingChecks accepted key.2
              (List.range' first (stop - first))

def cachedProjectedScopeUses (program : Program) (image : Image)
    (cache : ContextCache) (scope : Scope) (role : Role) : Result Bool × ContextCache :=
  let step := SourceQueryMemo.memo (projectedScopeUses program image)
    SourceQueryMemo.roleSlot cache.roles (scope, role)
  (step.1, { cache with roles := step.2 })

/-- No coherence hypothesis is needed for equivalence to the old memoized
implementation. Both sides retain every existing cache hit and collision. -/
theorem complete_cached_result_and_all_cache_contents_are_preserved
    (program : Program) (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (cache : ContextCache) (scope : Scope) (role : Role) :
    SourceQueryMemo.cachedScopeUses (withImage program image) cache scope role =
      cachedProjectedScopeUses program image cache scope role := by
  have queries : SourceQueryMemo.scopeUses (withImage program image) =
      projectedScopeUses program image := by
    funext key
    exact original_bounds_and_scope_query_are_preserved
      program image remainingChecks accepted key
  unfold SourceQueryMemo.cachedScopeUses cachedProjectedScopeUses
  rw [queries]

/-- An unchanged consumer may contain arbitrary other state, C251 Roll
queries, callbacks, ordered traces, resets, or further calls. Equal complete
query functions retain that consumer's exact result without adding a trace
or scheduling oracle. -/
theorem every_unchanged_caller_preserves_state_order_and_result
    {Output : Type} (program : Program) (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (consume : (ContextCache → Scope → Role → Result Bool × ContextCache) → Output) :
    consume (SourceQueryMemo.cachedScopeUses (withImage program image)) =
      consume (cachedProjectedScopeUses program image) := by
  have calls : SourceQueryMemo.cachedScopeUses (withImage program image) =
      cachedProjectedScopeUses program image := by
    funext cache scope role
    exact complete_cached_result_and_all_cache_contents_are_preserved
      program image remainingChecks accepted cache scope role
  rw [calls]

#print axioms lazy_field_predicate_preserves_result_and_fault
#print axioms ordered_scan_preserves_first_match_and_fault
#print axioms original_bounds_and_scope_query_are_preserved
#print axioms complete_cached_result_and_all_cache_contents_are_preserved
#print axioms every_unchanged_caller_preserves_state_order_and_result

end Hibana.ScopeQueryFieldProjection
