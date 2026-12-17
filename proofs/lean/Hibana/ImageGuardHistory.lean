import Hibana.ImageGuardReset

namespace Hibana.PositiveEntrySelector

/-- Proof-only histories of the existing actor state. Compared with the
earlier generic barrier history, both reset constructors name actual decoded
image ranges and existing checked body preparation; neither constructor
assumes receipt preservation or NoGuardAcquisition. Ordinary non-owned
updates retain their preexisting header/monotonic-progress obligation. -/
inductive ImageGuardHistory (image : RustDescriptorImage) (choreo : Choreo)
    (role actor : Nat) : ActorProgressObservation → ActorProgressObservation → Prop where
  | refl (snapshot) : ImageGuardHistory image choreo role actor snapshot snapshot
  | owned {first} (sample : ActorCommitObservation) (wire : OwnedWireObservation)
      (session : Nat) (facts : OwnedCommitFacts)
      (prior : ImageGuardHistory image choreo role actor first sample.before)
      (checked : sample.ownedCheck image choreo wire session = true)
      (decoded : sample.ownedFacts? image choreo = some facts) :
      ImageGuardHistory image choreo role actor first sample.after
  | preserve {first before after}
      (prior : ImageGuardHistory image choreo role actor first before)
      (headers : observedResourceTag? after role = observedResourceTag? before role)
      (progress : ∀ receipt ∈ allGuardReceiveRows image choreo role,
        before.doneState.done receipt = true → after.doneState.done receipt = true) :
      ImageGuardHistory image choreo role actor first after
  | retire {first before after}
      (prior : ImageGuardHistory image choreo role actor first before)
      (retired : observedResourceTag? after role = none)
      (progress : ∀ receipt ∈ allGuardReceiveRows image choreo role,
        before.doneState.done receipt = true → after.doneState.done receipt = true) :
      ImageGuardHistory image choreo role actor first after
  | body {first} (sample : ActorReentryCommitObservation)
      (range : DecodedRollRow) (step : ActorCommitObservation)
      (prior : ImageGuardHistory image choreo role actor first sample.before)
      (sameActor : sample.before.actor = actor)
      (checked : sample.check image choreo = true)
      (prepared : sample.prepared? image choreo = some (range, step)) :
      ImageGuardHistory image choreo role actor first step.before
  | route {first before} (slot : Nat) (range : DecodedRollRow)
      (choices : List (Nat × Option RouteArm))
      (prior : ImageGuardHistory image choreo role actor first before)
      (slotBound : slot < image.routeScopeCount)
      (rolled : guardRouteReentry? image slot = some .rolled)
      (rangeAt : guardRouteResetRange? image slot = some (some range)) :
      ImageGuardHistory image choreo role actor first
        (resetObservedActor before range choices)

theorem complete_image_reset_checks_preserve_the_guard_barrier_through_every_reset_kind
    {image : RustDescriptorImage} {choreo : Choreo} {receipts : List Nat}
    {role actor oldScope : Nat} {first last : ActorProgressObservation}
    (bodyChecked : guardLinearRollResetCertificate image receipts oldScope role actor = true)
    (routeChecked : guardRouteResetCertificate image receipts = true)
    (complete : ∀ event ∈ allGuardReceiveRows image choreo role, event ∈ receipts)
    (fixedActor : actor < 256)
    (history : ImageGuardHistory image choreo role actor first last)
    (initial : receiptBarrier role (allGuardReceiveRows image choreo role) first) :
    receiptBarrier role (allGuardReceiveRows image choreo role) last ∧
      NoGuardAcquisition role first last := by
  have bodyCertificate :=
    complete_catalog_and_linear_image_checks_supply_the_body_reset_certificate
      bodyChecked complete
  induction history with
  | refl => exact ⟨initial, .refl _⟩
  | owned sample wire session facts prior checked decoded ih =>
    have next := checked_owned_commit_preserves_the_complete_receive_barrier checked decoded ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | preserve prior headers progress ih =>
    exact ⟨⟨headers.trans ih.1.1, fun receipt member => progress receipt member (ih.1.2 receipt member)⟩,
      .preserve ih.2 headers⟩
  | retire prior retired progress ih =>
    exact ⟨⟨retired, fun receipt member => progress receipt member (ih.1.2 receipt member)⟩,
      .retire ih.2 retired⟩
  | body sample range step prior sameActor checked prepared ih =>
    have next := a_certified_actual_reentry_preserves_the_barrier_before_its_commit
      (sameActor.symm ▸ bodyCertificate) (sameActor.symm ▸ fixedActor) checked prepared ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | route slot range choices prior slotBound rolled rangeAt ih =>
    have next := every_checked_route_reset_preserves_the_complete_source_barrier choices
      routeChecked complete slotBound rolled rangeAt ih.1
    exact ⟨next, .retire ih.2 next.1⟩

/-- A live check of the complete existing receipt slice and the immutable
image reset certificate suffices. The complete source-receive population is
derived from ordinary ownership/row/catalog validation, not a supplied
subset or an assumed no-acquisition suffix. -/
theorem complete_existing_image_certificate_derives_no_future_guard_acquisition
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role actor oldScope first length : Nat}
    {expected : List (Nat × Nat)} {actual : List Nat}
    {before after : ActorProgressObservation}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount) (fixedActor : actor < 256)
    (bodyChecked : guardLinearRollResetCertificate image ((actual.drop first).take length)
      oldScope role actor = true)
    (routeChecked : guardRouteResetCertificate image ((actual.drop first).take length) = true)
    (absent : observedResourceTag? before role = none)
    (done : ((actual.drop first).take length).all before.doneState.done = true)
    (history : ImageGuardHistory image choreo role actor before after) :
    receiptBarrier role (allGuardReceiveRows image choreo role) after ∧
      NoGuardAcquisition role before after := by
  have complete : ∀ event ∈ allGuardReceiveRows image choreo role,
      event ∈ (actual.drop first).take length := by
    intro event member
    exact the_existing_guard_slice_covers_all_normalized_source_receipts sourceChecked
      catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound member
  have initial := the_live_complete_catalog_check_establishes_the_source_barrier
    sourceChecked catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound absent done
  exact complete_image_reset_checks_preserve_the_guard_barrier_through_every_reset_kind
    bodyChecked routeChecked complete fixedActor history initial

end Hibana.PositiveEntrySelector
