import Hibana.NullableExpansionBinding
import Hibana.ActorSourceProgress

set_option autoImplicit false

/-!
The compiler's receipt-frontier calculation is interpreted on the imported
EndpointDelegation.Source and on actual NullableExpansion.Derives.  A zero
visit cannot export a receipt fact.  Every extra visit is checked against the
same entry facts, so an earlier iteration cannot invent first-visit knowledge.

This file first proves the must-analysis boundary.  The point/receipt bridge
below is a separate obligation: actor bits alone are not Endpoint admission.
-/
namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding

abbrev Marks := Nat → Bool
abbrev Actors := Nat → Nat × Nat

def Marks.Subset (lower upper : Marks) : Prop :=
  ∀ actor, lower actor = true → upper actor = true

def Marks.insert (facts : Marks) (actor : Nat) : Marks :=
  fun wanted => facts wanted || decide (wanted = actor)

def propagate (sender receiver : Nat) (facts : Marks) : Marks :=
  if facts sender then facts.insert receiver else facts

inductive Direction where
  | forward
  | backward
  deriving DecidableEq

structure Query where
  direction : Direction
  observer : Nat
  eligible : Nat → Bool

structure Result where
  facts : Marks
  valid : Bool

abbrev Transform := Marks → Result

def Below (lower upper : Result) : Prop :=
  lower.facts.Subset upper.facts ∧ (lower.valid = true → upper.valid = true)

def Dominates (lower upper : Transform) : Prop :=
  ∀ facts, Below (lower facts) (upper facts)

structure WellBehaved (run : Transform) : Prop where
  extensive : ∀ facts : Marks, facts.Subset (run facts).facts
  monotone : ∀ {lower upper : Marks}, lower.Subset upper → Below (run lower) (run upper)

def identity : Transform := fun facts => ⟨facts, true⟩

def append (first second : Transform) : Transform := fun facts =>
  let middle := first facts
  let last := second middle.facts
  ⟨last.facts, middle.valid && last.valid⟩

def branch (choice : Bool) (left right : Transform) : Transform := fun facts =>
  let first := left facts
  let last := right facts
  ⟨(fun actor => if choice then first.facts actor && last.facts actor
      else first.facts actor || last.facts actor), first.valid && last.valid⟩

def optional (body : Transform) : Transform := fun facts =>
  ⟨facts, (body facts).valid⟩

def repeated (nullable : Bool) (body : Transform) : Transform :=
  if nullable then optional body else body

def transfer (query : Query) (actors : Actors) (event : Nat) (facts : Marks) : Marks :=
  if query.eligible event then
    match query.direction with
    | .forward => propagate (actors event).1 (actors event).2 facts
    | .backward => propagate (actors event).2 (actors event).1 facts
  else facts

def atom (query : Query) (actors : Actors) (event : Nat) : Transform := fun facts =>
  let after := transfer query actors event facts
  let valid := if query.eligible event then
    match query.direction with
    | .forward => if (actors event).1 = query.observer then facts query.observer else true
    | .backward =>
        if (actors event).1 = query.observer ∨ (actors event).2 = query.observer
        then after query.observer else true
    else true
  ⟨after, valid⟩

def ordered (direction : Direction) (left right : Transform) : Transform :=
  match direction with
  | .forward => append left right
  | .backward => append right left

/-- Original immutable source offsets and original structural nullability.
    Full Message values stay in Source; only its checked actor image is read. -/
def scan (query : Query) (actors : Actors) (nullable : Address → Bool) :
    Source → Address → Nat → Transform
  | .send _, _, start => atom query actors start
  | .seq left right, site, start =>
      ordered query.direction (scan query actors nullable left (0 :: site) start)
        (scan query actors nullable right (1 :: site) (start + left.eventCount))
  | .par left right, site, start =>
      branch false (scan query actors nullable left (0 :: site) start)
        (scan query actors nullable right (1 :: site) (start + left.eventCount))
  | .route _ left right, site, start =>
      branch true (scan query actors nullable left (0 :: site) start)
        (scan query actors nullable right (1 :: site) (start + left.eventCount))
  | .roll body, site, start =>
      repeated (nullable site) (scan query actors nullable body (2 :: site) start)

/-- A real finite selected derivation, not a flattened arbitrary word.
    Par keeps independent inputs. More is an actual additional visit. -/
def selectedScan (query : Query) (actors : Actors) (choices : Choices) :
    Padded → Transform
  | .dormant _ _ _ => identity
  | .atom occurrence => atom query actors occurrence.origin
  | .seq left right | .more left right =>
      ordered query.direction (selectedScan query actors choices left)
        (selectedScan query actors choices right)
  | .par left right =>
      branch false (selectedScan query actors choices left)
        (selectedScan query actors choices right)
  | .route invocation _ left right => match choices invocation with
      | .left => selectedScan query actors choices left
      | .right => selectedScan query actors choices right
  | .visit _ _ body => selectedScan query actors choices body

theorem subset_refl (facts : Marks) : facts.Subset facts := fun _ h => h

theorem subset_trans {first middle last : Marks}
    (one : first.Subset middle) (two : middle.Subset last) : first.Subset last :=
  fun actor found => two actor (one actor found)

theorem below_refl (result : Result) : Below result result :=
  ⟨subset_refl _, fun h => h⟩

theorem below_trans {first middle last : Result}
    (one : Below first middle) (two : Below middle last) : Below first last :=
  ⟨subset_trans one.1 two.1, fun h => two.2 (one.2 h)⟩

theorem identity_well_behaved : WellBehaved identity :=
  ⟨subset_refl, fun inclusion => ⟨inclusion, fun h => h⟩⟩

theorem propagate_extensive (sender receiver : Nat) (facts : Marks) :
    facts.Subset (propagate sender receiver facts) := by
  intro actor found
  cases known : facts sender <;> simp [propagate, known, Marks.insert, found]

theorem propagate_monotone (sender receiver : Nat) {lower upper : Marks}
    (inclusion : lower.Subset upper) :
    (propagate sender receiver lower).Subset (propagate sender receiver upper) := by
  intro actor found
  cases known : lower sender with
  | false =>
      have kept : upper actor = true := inclusion actor (by simpa [propagate, known] using found)
      exact propagate_extensive sender receiver upper actor kept
  | true =>
      have upperKnown := inclusion sender known
      have options : lower actor = true ∨ actor = receiver := by
        simpa [propagate, known, Marks.insert] using found
      have upgraded : upper actor = true ∨ actor = receiver := options.imp (inclusion actor) id
      simpa [propagate, upperKnown, Marks.insert] using upgraded

theorem transfer_extensive (query : Query) (actors : Actors) (event : Nat) (facts : Marks) :
    facts.Subset (transfer query actors event facts) := by
  cases allowed : query.eligible event
  · simpa [transfer, allowed] using subset_refl facts
  · cases direction : query.direction <;>
      simpa [transfer, allowed, direction] using propagate_extensive _ _ facts

theorem transfer_monotone (query : Query) (actors : Actors) (event : Nat)
    {lower upper : Marks} (inclusion : lower.Subset upper) :
    (transfer query actors event lower).Subset (transfer query actors event upper) := by
  cases allowed : query.eligible event
  · simpa [transfer, allowed] using inclusion
  · cases direction : query.direction <;>
      simpa [transfer, allowed, direction] using propagate_monotone _ _ inclusion

theorem atom_well_behaved (query : Query) (actors : Actors) (event : Nat) :
    WellBehaved (atom query actors event) := by
  constructor
  · intro facts
    exact transfer_extensive query actors event facts
  · intro lower upper inclusion
    have after := transfer_monotone query actors event inclusion
    refine ⟨after, ?_⟩
    intro valid
    unfold atom at valid ⊢
    cases allowed : query.eligible event <;> simp only [allowed] at valid ⊢
    · exact valid
    · cases direction : query.direction <;> simp only [direction] at valid ⊢
      · by_cases involved : (actors event).1 = query.observer
        · simp only [involved, if_pos] at valid ⊢
          exact inclusion query.observer valid
        · simpa only [involved, if_false] using valid
      · by_cases involved : (actors event).1 = query.observer ∨ (actors event).2 = query.observer
        · simp only [involved, if_pos] at valid ⊢
          exact after query.observer valid
        · simpa only [involved, if_false] using valid

theorem append_well_behaved (first second : Transform)
    (a : WellBehaved first) (b : WellBehaved second) :
    WellBehaved (append first second) := by
  constructor
  · intro facts
    exact subset_trans (a.extensive facts) (b.extensive (first facts).facts)
  · intro lower upper inclusion
    have firstBelow := a.monotone inclusion
    have secondBelow := b.monotone firstBelow.1
    refine ⟨secondBelow.1, ?_⟩
    intro valid
    have both := Bool.and_eq_true_iff.mp valid
    exact Bool.and_eq_true_iff.mpr ⟨firstBelow.2 both.1, secondBelow.2 both.2⟩

theorem branch_well_behaved (choice : Bool) (left right : Transform)
    (a : WellBehaved left) (b : WellBehaved right) :
    WellBehaved (branch choice left right) := by
  constructor
  · intro facts actor found
    cases choice <;> simp [branch, a.extensive facts actor found, b.extensive facts actor found]
  · intro lower upper inclusion
    have l := a.monotone inclusion
    have r := b.monotone inclusion
    constructor
    · intro actor found
      cases choice with
      | false =>
          exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp found).imp (l.1 actor) (r.1 actor))
      | true =>
          have both := Bool.and_eq_true_iff.mp found
          exact Bool.and_eq_true_iff.mpr ⟨l.1 actor both.1, r.1 actor both.2⟩
    · intro valid
      have both := Bool.and_eq_true_iff.mp valid
      exact Bool.and_eq_true_iff.mpr ⟨l.2 both.1, r.2 both.2⟩

theorem optional_well_behaved (body : Transform) (well : WellBehaved body) :
    WellBehaved (optional body) :=
  ⟨subset_refl, fun inclusion => ⟨inclusion, (well.monotone inclusion).2⟩⟩

theorem repeated_well_behaved (nullable : Bool) (body : Transform) (well : WellBehaved body) :
    WellBehaved (repeated nullable body) := by
  cases nullable
  · exact well
  · exact optional_well_behaved body well

theorem ordered_well_behaved (direction : Direction) (left right : Transform)
    (a : WellBehaved left) (b : WellBehaved right) :
    WellBehaved (ordered direction left right) := by
  cases direction
  · exact append_well_behaved left right a b
  · exact append_well_behaved right left b a

theorem scan_well_behaved (query : Query) (actors : Actors) (nullable : Address → Bool)
    (source : Source) (site : Address) (start : Nat) :
    WellBehaved (scan query actors nullable source site start) := by
  induction source generalizing site start with
  | send => exact atom_well_behaved query actors start
  | seq left right ihl ihr =>
      exact ordered_well_behaved query.direction _ _ (ihl _ _) (ihr _ _)
  | par left right ihl ihr =>
      exact branch_well_behaved false _ _ (ihl _ _) (ihr _ _)
  | route resolver left right ihl ihr =>
      exact branch_well_behaved true _ _ (ihl _ _) (ihr _ _)
  | roll body ih => exact repeated_well_behaved _ _ (ih _ _)

theorem selected_scan_well_behaved (query : Query) (actors : Actors)
    (choices : Choices) (tree : Padded) : WellBehaved (selectedScan query actors choices tree) := by
  induction tree with
  | dormant => exact identity_well_behaved
  | atom occurrence => exact atom_well_behaved query actors occurrence.origin
  | seq left right ihl ihr | more left right ihl ihr =>
      exact ordered_well_behaved query.direction _ _ ihl ihr
  | par left right ihl ihr => exact branch_well_behaved false _ _ ihl ihr
  | route invocation resolver left right ihl ihr =>
      cases chosen : choices invocation
      · simpa only [selectedScan, chosen] using ihl
      · simpa only [selectedScan, chosen] using ihr
  | visit invocation ordinal body ih => exact ih

theorem append_dominates (left right actualLeft actualRight : Transform)
    (one : Dominates left actualLeft) (two : Dominates right actualRight)
    (well : WellBehaved actualRight) :
    Dominates (append left right) (append actualLeft actualRight) := by
  intro facts
  have first := one facts
  have second := below_trans (two (left facts).facts) (well.monotone first.1)
  refine ⟨second.1, ?_⟩
  intro valid
  have both := Bool.and_eq_true_iff.mp valid
  exact Bool.and_eq_true_iff.mpr ⟨first.2 both.1, second.2 both.2⟩

theorem parallel_dominates (left right actualLeft actualRight : Transform)
    (one : Dominates left actualLeft) (two : Dominates right actualRight) :
    Dominates (branch false left right) (branch false actualLeft actualRight) := by
  intro facts
  refine ⟨?_, ?_⟩
  · intro actor found
    exact Bool.or_eq_true_iff.mpr
      ((Bool.or_eq_true_iff.mp found).imp ((one facts).1 actor) ((two facts).1 actor))
  · intro valid
    have both := Bool.and_eq_true_iff.mp valid
    exact Bool.and_eq_true_iff.mpr ⟨(one facts).2 both.1, (two facts).2 both.2⟩

theorem left_choice_dominates (left right actual : Transform)
    (one : Dominates left actual) : Dominates (branch true left right) actual := by
  intro facts
  exact ⟨fun actor found => (one facts).1 actor (Bool.and_eq_true_iff.mp found).1,
    fun valid => (one facts).2 (Bool.and_eq_true_iff.mp valid).1⟩

theorem right_choice_dominates (left right actual : Transform)
    (one : Dominates right actual) : Dominates (branch true left right) actual := by
  intro facts
  exact ⟨fun actor found => (one facts).1 actor (Bool.and_eq_true_iff.mp found).2,
    fun valid => (one facts).2 (Bool.and_eq_true_iff.mp valid).2⟩

theorem optional_dominates_zero (body : Transform) : Dominates (optional body) identity :=
  fun facts => ⟨subset_refl facts, fun _ => rfl⟩

theorem repeated_dominates_once (nullable : Bool) (body actual : Transform)
    (one : Dominates body actual) (well : WellBehaved actual) :
    Dominates (repeated nullable body) actual := by
  intro facts
  cases nullable
  · exact one facts
  · exact ⟨well.extensive facts, (one facts).2⟩

theorem repeated_dominates_more (direction : Direction) (nullable : Bool)
    (body earlier next : Transform)
    (bodyWell : WellBehaved body) (earlierWell : WellBehaved earlier)
    (nextWell : WellBehaved next)
    (prior : Dominates (repeated nullable body) earlier)
    (another : Dominates body next) :
    Dominates (repeated nullable body) (ordered direction earlier next) := by
  intro facts
  have repeatWell := repeated_well_behaved nullable body bodyWell
  have sameValidity : (repeated nullable body facts).valid = (body facts).valid := by
    cases nullable <;> rfl
  cases direction with
  | forward =>
      refine ⟨subset_trans (prior facts).1 (nextWell.extensive (earlier facts).facts), ?_⟩
      intro valid
      have nextValid := (another facts).2 (sameValidity ▸ valid)
      have laterValid := (nextWell.monotone (earlierWell.extensive facts)).2 nextValid
      exact Bool.and_eq_true_iff.mpr ⟨(prior facts).2 valid, laterValid⟩
  | backward =>
      have nextBelow := repeated_dominates_once nullable body next another nextWell facts
      refine ⟨subset_trans nextBelow.1 (earlierWell.extensive (next facts).facts), ?_⟩
      intro valid
      have nextValid := (another facts).2 (sameValidity ▸ valid)
      have repeatedValid := (repeatWell.monotone (nextWell.extensive facts)).2 valid
      have priorValid := (prior (next facts).facts).2 repeatedValid
      exact Bool.and_eq_true_iff.mpr ⟨nextValid, priorValid⟩

/-- The boolean certificate is a must analysis over the actual imported
    Source derivation. This includes arbitrary finite repetitions, dormant
    nullable subtrees, exact route selections, and independent parallel arms. -/
theorem every_derived_selected_source_preserves_the_checked_frontier
    (query : Query) (actors : Actors) (choices : Choices)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree) :
    Dominates (scan query actors nullable source site start)
      (selectedScan query actors choices tree) := by
  induction derived with
  | send => exact fun facts => below_refl _
  | @seq left right site context start first second a b ihl ihr =>
      cases direction : query.direction
      · simpa only [scan, selectedScan, ordered, direction] using
          append_dominates _ _ _ _ ihl ihr
            (selected_scan_well_behaved query actors choices second)
      · simpa only [scan, selectedScan, ordered, direction] using
          append_dominates _ _ _ _ ihr ihl
            (selected_scan_well_behaved query actors choices first)
  | par a b ihl ihr => exact parallel_dominates _ _ _ _ ihl ihr
  | @route resolver left right site context start first second a b ihl ihr =>
      cases chosen : choices ⟨site, context⟩ with
      | left =>
          simpa only [scan, selectedScan, chosen] using left_choice_dominates _ _ _ ihl
      | right =>
          simpa only [scan, selectedScan, chosen] using right_choice_dominates _ _ _ ihr
  | @zero body site context start allowed =>
      simpa only [scan, selectedScan, repeated, allowed, if_pos] using
        optional_dominates_zero (scan query actors nullable body (2 :: site) start)
  | @once body site context start expanded inner ih =>
      exact repeated_dominates_once _ _ _ ih
        (selected_scan_well_behaved query actors choices expanded)
  | @more body site context start earlier next prior inner ihl ihr =>
      exact repeated_dominates_more query.direction (nullable site) _ _ _
        (scan_well_behaved query actors nullable body (2 :: site) start)
        (selected_scan_well_behaved query actors choices earlier)
        (selected_scan_well_behaved query actors choices next) ihl ihr

#print axioms subset_refl
#print axioms subset_trans
#print axioms below_refl
#print axioms below_trans
#print axioms identity_well_behaved
#print axioms propagate_extensive
#print axioms propagate_monotone
#print axioms transfer_extensive
#print axioms transfer_monotone
#print axioms atom_well_behaved
#print axioms append_well_behaved
#print axioms branch_well_behaved
#print axioms optional_well_behaved
#print axioms repeated_well_behaved
#print axioms ordered_well_behaved
#print axioms scan_well_behaved
#print axioms selected_scan_well_behaved
#print axioms append_dominates
#print axioms parallel_dominates
#print axioms left_choice_dominates
#print axioms right_choice_dominates
#print axioms optional_dominates_zero
#print axioms repeated_dominates_once
#print axioms repeated_dominates_more
#print axioms every_derived_selected_source_preserves_the_checked_frontier

end Hibana.ReceiptFrontier
