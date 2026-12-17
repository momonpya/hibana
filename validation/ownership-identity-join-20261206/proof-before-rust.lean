import Std

/-!
An ownership-query route may leave a resource unchanged in one arm and
restore its already known entry owner in the other. Such a route has the
same owner in both arms. The Rust query tries this positive identity only;
an unresolved or different prefix keeps the original choice diagnostic.

This is a semantic proof of that join rule. It does not assert general Rust
refinement or introduce an independent owner table or protocol authority.
-/

namespace Hibana.OwnershipIdentityJoin

structure ResourceKey where
  component : Nat
  role : Fin 256
  deriving DecidableEq

inductive Atom where
  | actor (value : Fin 256)
  | initial (key : ResourceKey)
  deriving DecidableEq

inductive Update (Owner : Type) where
  | unchanged
  | written (owner : Owner)

def applyUpdate {Owner : Type} (entry : Owner) : Update Owner → Owner
  | .unchanged => entry
  | .written owner => owner

def selectedOwner {Owner : Type} (entry : Owner) (left right : Update Owner)
    (chooseRight : Bool) : Owner :=
  applyUpdate entry (if chooseRight then right else left)

theorem an_unchanged_arm_and_a_restoring_arm_have_one_owner
    {Owner : Type} (entry : Owner) (chooseRight : Bool) :
    selectedOwner entry .unchanged (.written entry) chooseRight = entry := by
  cases chooseRight <;> rfl

theorem either_order_of_the_restoring_arm_has_one_owner
    {Owner : Type} (entry : Owner) (chooseRight : Bool) :
    selectedOwner entry (.written entry) .unchanged chooseRight = entry := by
  cases chooseRight <;> rfl

def identityJoin {Owner : Type} [DecidableEq Owner]
    (knownEntry : Option Owner) (returned : Owner) : Option Owner :=
  match knownEntry with
  | some entry => if entry = returned then some returned else none
  | none => none

theorem a_successful_identity_join_knows_the_exact_prefix_owner
    {Owner : Type} [DecidableEq Owner] (knownEntry : Option Owner)
    (returned result : Owner)
    (accepted : identityJoin knownEntry returned = some result) :
    knownEntry = some result ∧ returned = result := by
  cases knownEntry with
  | none => simp [identityJoin] at accepted
  | some entry =>
      simp only [identityJoin] at accepted
      split at accepted
      · rename_i same
        simp only [Option.some.injEq] at accepted
        subst result
        exact ⟨congrArg some same, rfl⟩
      · simp at accepted

/-- A prefix atom denotes one owner under every remaining path refinement.
The join therefore does not need to select this route or any unrelated one. -/
theorem identity_join_preserves_every_complete_source_path
    {Owner Path : Type} [DecidableEq Owner]
    (entryAt : Path → Owner) (knownEntry : Option Owner)
    (sound : ∀ owner, knownEntry = some owner → ∀ path, entryAt path = owner)
    (returned result : Owner)
    (accepted : identityJoin knownEntry returned = some result)
    (path : Path) (chooseRight : Bool) :
    selectedOwner (entryAt path) .unchanged (.written returned) chooseRight = result ∧
      selectedOwner (entryAt path) (.written returned) .unchanged chooseRight = result := by
  obtain ⟨known, same⟩ :=
    a_successful_identity_join_knows_the_exact_prefix_owner knownEntry returned result accepted
  have entry := sound result known path
  subst returned
  simp only [entry]
  exact ⟨an_unchanged_arm_and_a_restoring_arm_have_one_owner result chooseRight,
    either_order_of_the_restoring_arm_has_one_owner result chooseRight⟩

theorem an_unresolved_prefix_does_not_justify_the_join
    {Owner : Type} [DecidableEq Owner] (returned : Owner) :
    identityJoin none returned = none := rfl

theorem different_entry_and_returned_owners_do_not_join
    {Owner : Type} [DecidableEq Owner] (entry returned : Owner)
    (different : entry ≠ returned) :
    identityJoin (some entry) returned = none := by
  simp [identityJoin, different]

theorem initial_atom_equality_preserves_the_complete_resource_key
    (left right : ResourceKey) (same : Atom.initial left = Atom.initial right) :
    left.component = right.component ∧ left.role = right.role := by
  cases same
  exact ⟨rfl, rfl⟩

/-- The retry asks only for ownership at the route's entry, strictly before
the full route cut that caused the join query. It cannot recurse at this cut. -/
theorem a_prefix_retry_strictly_decreases_the_query_cut
    (start stop cut : Nat) (nonempty : start < stop) (after : stop ≤ cut) :
    start < cut := Nat.lt_of_lt_of_le nonempty after

#print axioms an_unchanged_arm_and_a_restoring_arm_have_one_owner
#print axioms either_order_of_the_restoring_arm_has_one_owner
#print axioms a_successful_identity_join_knows_the_exact_prefix_owner
#print axioms identity_join_preserves_every_complete_source_path
#print axioms an_unresolved_prefix_does_not_justify_the_join
#print axioms different_entry_and_returned_owners_do_not_join
#print axioms initial_atom_equality_preserves_the_complete_resource_key
#print axioms a_prefix_retry_strictly_decreases_the_query_cut

end Hibana.OwnershipIdentityJoin
