import Hibana.OwnedRetirement

set_option autoImplicit false

namespace Hibana.RetiredViewCustody
open EndpointTransfer

/- Proof-only observation of a published resident view and one physical
binding. Retiring denotes the actual queued or draining destructor, not a
proposed runtime field. Boundaries are observed under a drained actor lease.
Every published candidate view starts with a session guard. Transfer retires
a nonce but preserves the guard; an actual value Drop queues cleanup.
The finite Rust/source correspondence is a separate obligation, not supplied
merely by this inductive model. -/
structure Resident (View Frame : Type) where
  nonce : Nat
  sessionGuard : Bool
  published : Bool
  fault : Bool
  retiring : Bool
  authority : Observation View Frame

def initialResident {View Frame : Type} (issued : Bool) (value : View) : Resident View Frame :=
  { nonce := if issued then 1 else 0
    sessionGuard := true
    published := true
    fault := false
    retiring := false
    authority := initial value }

/- Global transfer steps may occur at another resident actor. Reissue and
attachment cannot manufacture a value. An even nonce alone is not a Drop:
beginValueDrop requires the existing affine dropValue transition. -/
inductive Boundary {View Frame : Type} : Resident View Frame → Resident View Frame → Prop where
  | transfer (resident : Resident View Frame) {action : Action}
      {following : Observation View Frame}
      (actual : Step action resident.authority following) :
      Boundary resident { resident with authority := following }
  | issueNonce (resident : Resident View Frame) (nonce : Nat)
      (bound : resident.sessionGuard = true) :
      Boundary resident { resident with nonce := nonce }
  | beginValueDrop (resident : Resident View Frame)
      {following : Observation View Frame}
      (actual : Step .dropValue resident.authority following) :
      Boundary resident
        { resident with nonce := resident.nonce + 1, retiring := true, authority := following }
  | beginPreparationAbandonment (resident : Resident View Frame)
      {following : Observation View Frame}
      (actual : Step .abandonPreparation resident.authority following) :
      Boundary resident
        { resident with nonce := resident.nonce + 1, retiring := true, authority := following }
  | finishValueDrop (resident : Resident View Frame) (faulted : Bool)
      (draining : resident.retiring = true) :
      Boundary resident
        { resident with sessionGuard := false, retiring := false, fault := (resident.fault || faulted) }
  | failSession (resident : Resident View Frame) :
      Boundary resident { resident with fault := true }
  | closeActor (resident : Resident View Frame) :
      Boundary resident
        { resident with published := false, sessionGuard := false, retiring := false }
  | attachFreshStorage (resident : Resident View Frame) :
      Boundary resident
        { resident with nonce := 0, sessionGuard := true, published := true, retiring := false }

inductive History {View Frame : Type} (first : Resident View Frame) : Resident View Frame → Prop where
  | refl : History first first
  | tail {middle last : Resident View Frame}
      (prior : History first middle) (boundary : Boundary middle last) : History first last

def invariant {View Frame : Type} (resident : Resident View Frame) : Prop :=
  resident.authority.authorityCount ≤ 1 ∧
    (resident.published = true →
      resident.retiring = true ∨ resident.sessionGuard = false →
      resident.authority.authorityCount = 0)

theorem initial_storage_has_bound_guards_and_unique_authority
    {View Frame : Type} (issued : Bool) (value : View) :
    invariant (initialResident (Frame := Frame) issued value) := by
  simp [invariant, initialResident, initial, Observation.authorityCount]

theorem each_resident_boundary_preserves_the_discard_certificate_invariant
    {View Frame : Type} {before after : Resident View Frame}
    (sound : invariant before) (boundary : Boundary before after) : invariant after := by
  cases boundary with
  | @transfer action following actual =>
      have bounded := transfer_step_cannot_duplicate_authority actual
      refine ⟨Nat.le_trans bounded sound.1, ?_⟩
      intro published closed
      have empty := sound.2 published closed
      change following.authorityCount = 0
      omega
  | issueNonce nonce bound => exact sound
  | @beginValueDrop following actual =>
      have consumed := retirement_step_consumes_one_authority actual (Or.inr (Or.inl rfl))
      have bounded := sound.1
      have empty : following.authorityCount = 0 := by omega
      exact ⟨by change following.authorityCount ≤ 1; omega, fun _ _ => empty⟩
  | @beginPreparationAbandonment following actual =>
      have consumed := retirement_step_consumes_one_authority actual (Or.inl rfl)
      have bounded := sound.1
      have empty : following.authorityCount = 0 := by omega
      exact ⟨by change following.authorityCount ≤ 1; omega, fun _ _ => empty⟩
  | finishValueDrop faulted draining =>
      exact ⟨sound.1, fun published _ => sound.2 published (Or.inl draining)⟩
  | failSession => exact sound
  | closeActor =>
      refine ⟨sound.1, ?_⟩
      intro published
      simp at published
  | attachFreshStorage =>
      refine ⟨sound.1, ?_⟩
      intro _ closed
      rcases closed with pending | absent <;> simp at *

theorem reachable_resident_preserves_the_discard_certificate_invariant
    {View Frame : Type} {issued : Bool} {value : View} {resident : Resident View Frame}
    (history : History (initialResident issued value) resident) : invariant resident := by
  induction history with
  | refl => exact initial_storage_has_bound_guards_and_unique_authority issued value
  | tail prior boundary ih =>
      exact each_resident_boundary_preserves_the_discard_certificate_invariant ih boundary

theorem live_authority_requires_bound_guards_and_no_destructor
    {View Frame : Type} {resident : Resident View Frame}
    (sound : invariant resident) (published : resident.published = true)
    (present : 0 < resident.authority.authorityCount) :
    resident.sessionGuard = true ∧ resident.retiring = false := by
  constructor
  · cases guard : resident.sessionGuard with
    | true => rfl
    | false =>
        have empty := sound.2 published (Or.inr guard)
        omega
  · cases dropping : resident.retiring with
    | false => rfl
    | true =>
        have empty := sound.2 published (Or.inl dropping)
        omega

theorem an_actual_receive_requires_positive_affine_authority
    {View Frame : Type} {before after : Observation View Frame}
    (actual : Step .receive before after) : 0 < before.authorityCount := by
  cases actual
  simp only [Observation.authorityCount, List.length_cons]
  omega

theorem an_authentic_reissue_supplies_its_bound_guard_premise
    {View Frame : Type} {issued : Bool} {value : View} {resident : Resident View Frame}
    {following : Observation View Frame}
    (history : History (initialResident issued value) resident)
    (published : resident.published = true)
    (actual : Step .receive resident.authority following) :
    resident.sessionGuard = true ∧ resident.retiring = false :=
  live_authority_requires_bound_guards_and_no_destructor
    (reachable_resident_preserves_the_discard_certificate_invariant history) published
    (an_actual_receive_requires_positive_affine_authority actual)

/- Never-issued, transferred, queued, faulted and unpublished views are all
excluded. The guard is existing physical storage, not an added owner bit. -/
def discardedCertificate {View Frame : Type} (resident : Resident View Frame) : Bool :=
  resident.published && !resident.fault && decide (resident.nonce ≠ 0) &&
    decide (resident.nonce % 2 = 0) && !resident.sessionGuard && !resident.retiring

theorem a_checked_live_discard_has_zero_affine_authority
    {View Frame : Type} {issued : Bool} {value : View} {resident : Resident View Frame}
    (history : History (initialResident issued value) resident)
    (checked : discardedCertificate resident = true) : resident.authority.authorityCount = 0 := by
  have published : resident.published = true := by
    cases hp : resident.published <;> simp_all [discardedCertificate]
  have absent : resident.sessionGuard = false := by
    cases hg : resident.sessionGuard <;> simp_all [discardedCertificate]
  exact (reachable_resident_preserves_the_discard_certificate_invariant history).2
    published (Or.inr absent)

theorem zero_affine_authority_is_absorbing
    {View Frame : Type} {before after : Observation View Frame}
    (empty : before.authorityCount = 0) (future : Execution before after) :
    after.authorityCount = 0 := by
  have bounded := transfer_execution_cannot_duplicate_authority future
  omega

theorem zero_affine_authority_has_no_usable_preparing_or_inflight_value
    {View Frame : Type} {state : Observation View Frame}
    (empty : state.authorityCount = 0) :
    state.usable = [] ∧ state.preparing = [] ∧ state.inFlight = [] := by
  have lengths : state.usable.length = 0 ∧ state.preparing.length = 0 ∧ state.inFlight.length = 0 := by
    simp only [Observation.authorityCount] at empty
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨List.length_eq_zero_iff.mp lengths.1, List.length_eq_zero_iff.mp lengths.2.1,
    List.length_eq_zero_iff.mp lengths.2.2⟩

theorem a_checked_discard_cannot_restore_a_foreign_head_carrier
    {View Frame : Type} {issued : Bool} {value : View} {resident : Resident View Frame}
    {futureState : Observation View Frame}
    (history : History (initialResident issued value) resident)
    (checked : discardedCertificate resident = true)
    (future : Execution resident.authority futureState) :
    futureState.usable = [] ∧ futureState.preparing = [] ∧ futureState.inFlight = [] :=
  zero_affine_authority_has_no_usable_preparing_or_inflight_value
    (zero_affine_authority_is_absorbing
      (a_checked_live_discard_has_zero_affine_authority history checked) future)

theorem retained_accepted_future_witnesses_cannot_invalidate_the_certificate
    {View Frame : Type} {issued : Bool} {value : View} {resident : Resident View Frame}
    {after : Observation View Frame}
    (history : History (initialResident issued value) resident)
    (checked : discardedCertificate resident = true)
    (retirement : Step .retireAcceptedFuture resident.authority after) :
    after.authorityCount = 0 :=
  zero_affine_authority_is_absorbing
    (a_checked_live_discard_has_zero_affine_authority history checked)
    (.tail (.refl _) retirement)

theorem never_issued_bound_storage_is_not_discard_evidence :
    discardedCertificate (initialResident (Frame := Unit) false (0 : Nat)) = false := by decide

theorem an_even_transferred_nonce_with_bound_guard_is_not_discard_evidence :
    discardedCertificate
      { initialResident (Frame := Unit) true (0 : Nat) with nonce := 2 } = false := by decide

theorem faulted_or_unpublished_cleanup_is_not_discard_evidence :
    discardedCertificate
      { initialResident (Frame := Unit) true (0 : Nat) with
        nonce := 2, sessionGuard := false, fault := true } = false ∧
    discardedCertificate
      { initialResident (Frame := Unit) true (0 : Nat) with
        nonce := 2, sessionGuard := false, published := false } = false := by decide

theorem queued_cleanup_is_not_a_drained_discard_certificate :
    discardedCertificate
      { initialResident (Frame := Unit) true (0 : Nat) with
        nonce := 2, sessionGuard := false, retiring := true } = false := by decide

#print axioms each_resident_boundary_preserves_the_discard_certificate_invariant
#print axioms reachable_resident_preserves_the_discard_certificate_invariant
#print axioms a_checked_live_discard_has_zero_affine_authority
#print axioms zero_affine_authority_is_absorbing
#print axioms a_checked_discard_cannot_restore_a_foreign_head_carrier
#print axioms retained_accepted_future_witnesses_cannot_invalidate_the_certificate

end Hibana.RetiredViewCustody
