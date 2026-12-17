import Hibana.EndpointTransfer
import Init.Data.List.Count

/-! Counts below are erased measurements of the existing affine transfer
boundaries. In particular a send is counted at transport acceptance, not at
the later publication of its sender future. No clock, visit identifier, owner
table or additional runtime state is introduced. This module supplies the
custody half of a source-word/physical-boundary correspondence; the finite
source catalogue and that correspondence must be checked separately.
-/

namespace Hibana.RestorationCustodyBalance
open EndpointTransfer

def held (atActor : View → Bool) (state : Observation View Frame) : Nat :=
  state.usable.countP atActor + state.preparing.countP atActor

def receipts (atActor : View → Bool) (action : Action)
    (before after : Observation View Frame) : Nat :=
  match action with
  | .receive => held atActor after - held atActor before
  | _ => 0

def departures (atActor : View → Bool) (action : Action)
    (before after : Observation View Frame) : Nat :=
  match action with
  | .accept => held atActor before - held atActor after
  | _ => 0

def retirements (atActor : View → Bool) (action : Action)
    (before after : Observation View Frame) : Nat :=
  match action with
  | .abandonPreparation | .dropValue => held atActor before - held atActor after
  | _ => 0

theorem each_actual_transfer_boundary_has_exact_local_custody_balance
    (atActor : View → Bool) {action : Action} {before after : Observation View Frame}
    (step : Step action before after) :
    held atActor before + receipts atActor action before after =
      held atActor after + departures atActor action before after +
        retirements atActor action before after := by
  cases step <;>
    simp only [held, receipts, departures, retirements, List.countP_append,
      List.countP_cons, Nat.add_zero]
  all_goals omega

inductive MeasuredExecution (atActor : View → Bool) :
    Observation View Frame → Observation View Frame → Nat → Nat → Nat → Prop where
  | refl (state) : MeasuredExecution atActor state state 0 0 0
  | tail {first middle last received accepted retired action} :
      MeasuredExecution atActor first middle received accepted retired →
      Step action middle last →
      MeasuredExecution atActor first last
        (received + receipts atActor action middle last)
        (accepted + departures atActor action middle last)
        (retired + retirements atActor action middle last)

theorem measured_boundaries_are_an_actual_affine_execution
    {atActor : View → Bool} {first last : Observation View Frame}
    {received accepted retired : Nat}
    (history : MeasuredExecution atActor first last received accepted retired) :
    Execution first last := by
  induction history with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih step

theorem every_actual_affine_execution_has_exact_boundary_measurements
    (atActor : View → Bool) {first last : Observation View Frame}
    (history : Execution first last) :
    ∃ received accepted retired,
      MeasuredExecution atActor first last received accepted retired := by
  induction history with
  | refl => exact ⟨0, 0, 0, .refl _⟩
  | tail _ step ih =>
      obtain ⟨received, accepted, retired, earlier⟩ := ih
      exact ⟨_, _, _, .tail earlier step⟩

theorem an_arbitrary_transfer_history_preserves_local_custody_balance
    {atActor : View → Bool} {first last : Observation View Frame}
    {received accepted retired : Nat}
    (history : MeasuredExecution atActor first last received accepted retired) :
    held atActor first + received = held atActor last + accepted + retired := by
  induction history with
  | refl => omega
  | tail _ step ih =>
      have boundary := each_actual_transfer_boundary_has_exact_local_custody_balance atActor step
      omega

theorem an_unreturned_real_receipt_has_local_custody_or_actual_retirement
    {atActor : View → Bool} {first last : Observation View Frame}
    {received accepted retired : Nat}
    (history : MeasuredExecution atActor first last received accepted retired)
    (outstanding : accepted < received) :
    0 < held atActor last ∨ 0 < retired := by
  have balance := an_arbitrary_transfer_history_preserves_local_custody_balance history
  omega

theorem a_live_unretired_receipt_cannot_have_no_local_authority
    {atActor : View → Bool} {first last : Observation View Frame}
    {received accepted : Nat}
    (history : MeasuredExecution atActor first last received accepted 0)
    (outstanding : accepted < received) :
    ∃ view, atActor view = true ∧ (view ∈ last.usable ∨ view ∈ last.preparing) := by
  have present : 0 < held atActor last := by
    have balance := an_arbitrary_transfer_history_preserves_local_custody_balance history
    omega
  unfold held at present
  by_cases usable : 0 < last.usable.countP atActor
  · obtain ⟨view, member, selected⟩ := List.countP_pos_iff.mp usable
    exact ⟨view, selected, .inl member⟩
  · have preparing : 0 < last.preparing.countP atActor := by omega
    obtain ⟨view, member, selected⟩ := List.countP_pos_iff.mp preparing
    exact ⟨view, selected, .inr member⟩

theorem sender_publication_does_not_count_as_another_return
    {atActor : View → Bool} {before after : Observation View Frame}
    (step : Step .retireAcceptedFuture before after) :
    receipts atActor .retireAcceptedFuture before after = 0 ∧
      departures atActor .retireAcceptedFuture before after = 0 ∧
      retirements atActor .retireAcceptedFuture before after = 0 ∧
      held atActor after = held atActor before := by
  obtain ⟨usable, preparing, _⟩ := accepted_future_retirement_cannot_restore_an_application_value step
  exact ⟨rfl, rfl, rfl, by simp only [held, usable, preparing]⟩

theorem a_sealed_payload_remains_local_custody_before_acceptance
    {atActor : View → Bool} {before after : Observation View Frame}
    (step : Step .seal before after) : held atActor after = held atActor before := by
  have balance := each_actual_transfer_boundary_has_exact_local_custody_balance atActor step
  simpa only [receipts, departures, retirements, Nat.add_zero] using balance.symm

theorem nonnegative_group_balances_have_a_nonnegative_total
    (groups : List (Nat × Nat))
    (ordered : ∀ group ∈ groups, group.2 ≤ group.1) :
    (groups.map Prod.snd).sum ≤ (groups.map Prod.fst).sum := by
  revert ordered
  induction groups with
  | nil => intro _; simp
  | cons group rest ih =>
      intro ordered
      have first := ordered group List.mem_cons_self
      have remaining := ih (fun row inside => ordered row (List.mem_cons_of_mem group inside))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem a_complete_restoration_catalogue_combines_nonnegative_excursions
    {groups : List (Nat × Nat)}
    (ordered : ∀ group ∈ groups, group.2 ≤ group.1)
    {current : Nat × Nat} (member : current ∈ groups)
    (outstanding : current.2 < current.1) :
    (groups.map Prod.snd).sum < (groups.map Prod.fst).sum := by
  induction groups with
  | nil => simp at member
  | cons group rest ih =>
      have one := ordered group List.mem_cons_self
      have others : ∀ row ∈ rest, row.2 ≤ row.1 :=
        fun row inside => ordered row (List.mem_cons_of_mem group inside)
      have remaining := nonnegative_group_balances_have_a_nonnegative_total rest others
      rcases List.mem_cons.mp member with same | inside
      · subst current
        simp only [List.map_cons, List.sum_cons]
        omega
      · have strict := ih others inside
        simp only [List.map_cons, List.sum_cons]
        omega

theorem catalogue_outstanding_receipt_derives_real_custody
    {atActor : View → Bool} {first last : Observation View Frame}
    {groups : List (Nat × Nat)} {current : Nat × Nat}
    (history : MeasuredExecution atActor first last
      (groups.map Prod.fst).sum (groups.map Prod.snd).sum 0)
    (ordered : ∀ group ∈ groups, group.2 ≤ group.1)
    (member : current ∈ groups) (outstanding : current.2 < current.1) :
    ∃ view, atActor view = true ∧ (view ∈ last.usable ∨ view ∈ last.preparing) :=
  a_live_unretired_receipt_cannot_have_no_local_authority history
    (a_complete_restoration_catalogue_combines_nonnegative_excursions ordered member outstanding)

end Hibana.RestorationCustodyBalance
