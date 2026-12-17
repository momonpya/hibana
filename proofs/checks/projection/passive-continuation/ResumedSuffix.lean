import Hibana.SourceResumptionProgress

/-! The existing actual source-resumption guard supplies the missing current-
visit obligation. No total ordering of unrelated/parallel visits is assumed.
The operation and entry below are exact occurrence IDs in one unfolding, as
used by the original production admission/source-history correspondence. -/
namespace Hibana.PassiveContinuationResumption
open EndpointDelegation

structure CurrentReturnContext (plan : SourceOccurrenceCut source)
    (controller : Nat) (returned : ActionId) (following : Nat) where
  scope : SourceResumption
  scopePresent : scope ∈ plan.unfolding.resumptions 0
  returnMember : SourcePoint.committed returned ∈ sourceVisitPoints plan.path.bindings
  returnActor : occurrenceActor? plan (.committed returned) = some controller
  followingActor : occurrenceActor? plan (.accepted following) = some controller
  returnBody : scope.body.contains returned.event = true
  returnBeforeTail : scope.tail.all (returned.event < ·) = true
  followingTail : scope.tail.contains following = true
  entry : ActionId
  entryMember : SourcePoint.committed entry ∈ occurrenceLocalDomain plan controller
  entryBody : scope.body.contains entry.event = true
  entryBeforeTail : scope.tail.all (entry.event < ·) = true
  entryObserved : plan.observed (.committed entry) = true

theorem a_committed_current_entry_requires_its_actual_return
    {plan : SourceOccurrenceCut source} {controller following : Nat} {returned : ActionId}
    (context : CurrentReturnContext plan controller returned following) :
    plan.resumptionDepends plan.observed (.committed returned) (.accepted following) = true := by
  simp only [SourceOccurrenceCut.resumptionDepends, context.followingActor,
    context.returnActor, beq_self_eq_true, Bool.true_and]
  apply List.any_eq_true.mpr
  refine ⟨context.scope, context.scopePresent, ?_⟩
  change ((context.scope.body.contains returned.event &&
    context.scope.tail.all (returned.event < ·)) &&
    context.scope.tail.contains following &&
    (occurrenceLocalDomain plan controller).any (fun point =>
      (match point with
       | .accepted _ => false
       | .committed action => context.scope.body.contains action.event &&
           context.scope.tail.all (action.event < ·)) && plan.observed point)) = true
  simp only [context.returnBody, context.returnBeforeTail, context.followingTail, Bool.true_and]
  exact List.any_eq_true.mpr ⟨.committed context.entry, context.entryMember, by
    simp only [context.entryBody, context.entryBeforeTail, context.entryObserved, Bool.true_and]⟩

theorem the_original_resumption_guard_retires_the_current_return_before_suffix_send
    {plan : SourceOccurrenceCut source} {controller following : Nat} {returned : ActionId}
    (context : CurrentReturnContext plan controller returned following)
    (accepted : plan.resumptionReady (.accepted following) = true) :
    plan.observed (.committed returned) = true := by
  have required := a_committed_current_entry_requires_its_actual_return context
  have row := List.all_eq_true.mp accepted (.committed returned) context.returnMember
  simpa only [required, Bool.not_true, Bool.false_or] using row

theorem an_unfinished_permitted_visit_refuses_a_parallel_or_retained_suffix
    {plan : SourceOccurrenceCut source} {controller following : Nat} {returned : ActionId}
    (context : CurrentReturnContext plan controller returned following)
    (pending : plan.observed (.committed returned) = false) :
    plan.resumptionReady (.accepted following) = false := by
  cases accepted : plan.resumptionReady (.accepted following) with
  | false => rfl
  | true =>
    have done := the_original_resumption_guard_retires_the_current_return_before_suffix_send
      context accepted
    simp [pending] at done

theorem another_completed_occurrence_does_not_replace_the_current_return
    {plan : SourceOccurrenceCut source} {controller following : Nat} {returned old : ActionId}
    (context : CurrentReturnContext plan controller returned following)
    (_oldCompleted : plan.observed (.committed old) = true)
    (pending : plan.observed (.committed returned) = false) :
    plan.resumptionReady (.accepted following) = false :=
  an_unfinished_permitted_visit_refuses_a_parallel_or_retained_suffix context pending

end Hibana.PassiveContinuationResumption
