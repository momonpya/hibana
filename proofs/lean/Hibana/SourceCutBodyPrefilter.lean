import Hibana.SourceInactiveCutFrontier
import Hibana.NullableExpansionWeaveMany

set_option autoImplicit false

/-!
A negative-only prefilter for the existing cut discharge. Both searches use
the same cut list and the same optional binding of each original anchor.
The first/body test is the head of the exact discharge; its remaining tests
are an arbitrary Boolean tail. No true body test supplies discharge or credit.
The domain includes every literal, independently of selected/Dormant status.
-/
namespace Hibana.SourceCutBodyPrefilter
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave

universe u v w

def bodyEligible {Cut : Type u} {Bound : Type v} {Event : Type w}
    (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Event → Bool) (first : Event) : Bool :=
  cuts.any fun cut => match bind cut with
    | none => false
    | some bound => body bound first

def discharged {Cut : Type u} {Bound : Type v} {Event : Type w}
    (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Event → Bool) (tail : Bound → Event → Event → Bool)
    (first second : Event) : Bool :=
  cuts.any fun cut => match bind cut with
    | none => false
    | some bound => body bound first && tail bound first second

private theorem an_exact_discharge_requires_an_eligible_body
    {Cut : Type u} {Bound : Type v} {Event : Type w}
    (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Event → Bool) (tail : Bound → Event → Event → Bool)
    (first second : Event)
    (checked : discharged cuts bind body tail first second = true) :
    bodyEligible cuts bind body first = true := by
  obtain ⟨cut, member, witness⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨cut, member, ?_⟩
  cases found : bind cut with
  | none => simp [found] at witness
  | some bound =>
      have matched : (body bound first && tail bound first second) = true := by
        simpa only [found] using witness
      simpa only [found] using (Bool.and_eq_true_iff.mp matched).1

private theorem a_negative_body_prefilter_preserves_the_exact_pair_decision
    {Cut : Type u} {Bound : Type v} {Event : Type w}
    (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Event → Bool) (tail : Bound → Event → Event → Bool)
    (first second : Event) :
    (!bodyEligible cuts bind body first || !discharged cuts bind body tail first second) =
      !discharged cuts bind body tail first second := by
  cases checked : discharged cuts bind body tail first second with
  | false => simp
  | true =>
      have eligible := an_exact_discharge_requires_an_eligible_body
        cuts bind body tail first second checked
      simp [eligible]

def siteTail {nullable : Address → Bool} {original : Source}
    {choices : Choices} {oldTree : Padded}
    (cut : CutSite nullable original choices oldTree)
    (first second : Occurrence) : Bool :=
  (!cut.key.contains second &&
    decide (cut.key.scope.enclosing.IsSuffix second.identity.enclosing)) &&
  (NullablePredecessors.contains cut.roll first.origin &&
    NullablePredecessors.prefixBefore original cut.roll second.origin)

theorem the_existing_cut_catalogue_has_the_exact_body_guarded_form
    {nullable : Address → Bool} {original : Source}
    {choices : Choices} {oldTree : Padded}
    (cuts : List (CutSite nullable original choices oldTree))
    (first second : Occurrence) :
    NullableExpansionWeaveMany.discharged cuts first second =
      discharged cuts (fun cut => some cut) (fun cut event => cut.key.contains event)
        siteTail first second := by
  simp only [NullableExpansionWeaveMany.discharged, discharged, CutSite.discharges,
    siteTail, Bool.and_assoc]

private theorem the_existing_frontier_required_relation_is_unchanged
    {Cut : Type u} {Bound : Type v}
    (source : Source) (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Nat → Bool) (tail : Bound → Nat → Nat → Bool)
    (first second : Nat) :
    (source.before first second = true ∧
      (!bodyEligible cuts bind body first || !discharged cuts bind body tail first second) = true) ↔
    SourceInactiveCutFrontier.Required source (discharged cuts bind body tail) first second := by
  rw [a_negative_body_prefilter_preserves_the_exact_pair_decision]
  unfold SourceInactiveCutFrontier.Required
  cases discharged cuts bind body tail first second <;> simp

-- Public native interfaces instantiate the retained universe-polymorphic
-- private proofs. They do not change any generic proof or model definition.
theorem discharge_requires_body
    {Cut : Type} {Bound : Type} {Event : Type}
    (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Event → Bool) (tail : Bound → Event → Event → Bool)
    (first second : Event)
    (checked : discharged cuts bind body tail first second = true) :
    bodyEligible cuts bind body first = true := by
  exact an_exact_discharge_requires_an_eligible_body cuts bind body tail first second checked

theorem negative_prefilter_is_exact
    {Cut : Type} {Bound : Type} {Event : Type}
    (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Event → Bool) (tail : Bound → Event → Event → Bool)
    (first second : Event) :
    (!bodyEligible cuts bind body first || !discharged cuts bind body tail first second) =
      !discharged cuts bind body tail first second := by
  exact a_negative_body_prefilter_preserves_the_exact_pair_decision
    cuts bind body tail first second

theorem frontier_required_unchanged
    {Cut : Type} {Bound : Type}
    (source : Source) (cuts : List Cut) (bind : Cut → Option Bound)
    (body : Bound → Nat → Bool) (tail : Bound → Nat → Nat → Bool)
    (first second : Nat) :
    (source.before first second = true ∧
      (!bodyEligible cuts bind body first || !discharged cuts bind body tail first second) = true) ↔
    SourceInactiveCutFrontier.Required source (discharged cuts bind body tail) first second := by
  exact the_existing_frontier_required_relation_is_unchanged source cuts bind body tail first second

end Hibana.SourceCutBodyPrefilter
