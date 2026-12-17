/-
  Pure equivalence for the immutable positive-entry receipt certificate.

  The lists are the complete receipt slice, all other roll reset ranges, and
  all reentrant-route reset ranges.  No row is removed or approximated.  The
  functions read one fixed immutable image.  The result certificate is the
  original full receipt range and guard, abstracted as an arbitrary value.

  This proves the loop transformation and sharing of a pure query, not a
  refinement theorem for arbitrary Rust executions or descriptor decoding.
-/
namespace Hibana.EntryReceiptTranspose

variable {R C L T A B Result : Type}

theorem all_and (xs : List A) (p q : A → Bool) :
    xs.all (fun x => p x && q x) = (xs.all p && xs.all q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, ih]
    cases p x <;> cases q x <;> cases xs.all p <;> cases xs.all q <;> rfl

theorem all_true (xs : List A) : xs.all (fun _ => true) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.all_cons, ih, Bool.true_and]

theorem all_transpose (xs : List A) (ys : List B) (p : A → B → Bool) :
    xs.all (fun x => ys.all (p x)) =
      ys.all (fun y => xs.all (fun x => p x y)) := by
  induction xs with
  | nil =>
    simp only [List.all_nil]
    exact (all_true ys).symm
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [all_and, ih]

theorem not_any_eq_all_not (xs : List A) (p : A → Bool) :
    (!(xs.any p)) = xs.all (fun x => !p x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, List.all_cons]
    rw [← ih]
    cases p x <;> cases xs.any p <;> rfl

def permanentOrUnexcluded (query : R → Option C) (permanent : C → Bool)
    (receipt : R) : Bool :=
  match query receipt with
  | none => true
  | some choice => permanent choice

/-- The three original complete passes, including both reset catalogs. -/
def originalCheck (receipts : List R) (rolls : List L) (routes : List T)
    (query : R → Option C) (permanent : C → Bool)
    (insideRoll : L → R → Bool) (insideRoute : T → R → Bool) : Bool :=
  (receipts.all (permanentOrUnexcluded query permanent) &&
    rolls.all (fun roll =>
      !(receipts.any (fun receipt => insideRoll roll receipt && (query receipt).isNone)))) &&
    routes.all (fun route =>
      !(receipts.any (fun receipt => insideRoute route receipt && (query receipt).isNone)))

/-- Query once per receipt and keep every original reset-range comparison. -/
def transposedCheck (receipts : List R) (rolls : List L) (routes : List T)
    (query : R → Option C) (permanent : C → Bool)
    (insideRoll : L → R → Bool) (insideRoute : T → R → Bool) : Bool :=
  receipts.all (fun receipt =>
    match query receipt with
    | some choice => permanent choice
    | none =>
      rolls.all (fun roll => !insideRoll roll receipt) &&
      routes.all (fun route => !insideRoute route receipt))

theorem certificate_check_eq
    (receipts : List R) (rolls : List L) (routes : List T)
    (query : R → Option C) (permanent : C → Bool)
    (insideRoll : L → R → Bool) (insideRoute : T → R → Bool) :
    originalCheck receipts rolls routes query permanent insideRoll insideRoute =
      transposedCheck receipts rolls routes query permanent insideRoll insideRoute := by
  unfold originalCheck transposedCheck
  simp only [not_any_eq_all_not]
  rw [all_transpose rolls receipts
        (fun roll receipt => !(insideRoll roll receipt && (query receipt).isNone)),
      all_transpose routes receipts
        (fun route receipt => !(insideRoute route receipt && (query receipt).isNone))]
  rw [← all_and, ← all_and]
  apply List.all_congr rfl
  intro receipt
  cases h : query receipt with
  | none => simp [permanentOrUnexcluded, h]
  | some choice => simp [permanentOrUnexcluded, h, all_true]

def originalResult (certificate : Result)
    (receipts : List R) (rolls : List L) (routes : List T)
    (query : R → Option C) (permanent : C → Bool)
    (insideRoll : L → R → Bool) (insideRoute : T → R → Bool) : Option Result :=
  if originalCheck receipts rolls routes query permanent insideRoll insideRoute
  then some certificate else none

def transposedResult (certificate : Result)
    (receipts : List R) (rolls : List L) (routes : List T)
    (query : R → Option C) (permanent : C → Bool)
    (insideRoll : L → R → Bool) (insideRoute : T → R → Bool) : Option Result :=
  if transposedCheck receipts rolls routes query permanent insideRoll insideRoute
  then some certificate else none

theorem full_certificate_result_eq (certificate : Result)
    (receipts : List R) (rolls : List L) (routes : List T)
    (query : R → Option C) (permanent : C → Bool)
    (insideRoll : L → R → Bool) (insideRoute : T → R → Bool) :
    originalResult certificate receipts rolls routes query permanent insideRoll insideRoute =
      transposedResult certificate receipts rolls routes query permanent insideRoll insideRoute := by
  simp only [originalResult, transposedResult, certificate_check_eq]

end Hibana.EntryReceiptTranspose

#print axioms Hibana.EntryReceiptTranspose.all_and
#print axioms Hibana.EntryReceiptTranspose.all_true
#print axioms Hibana.EntryReceiptTranspose.all_transpose
#print axioms Hibana.EntryReceiptTranspose.not_any_eq_all_not
#print axioms Hibana.EntryReceiptTranspose.certificate_check_eq
#print axioms Hibana.EntryReceiptTranspose.full_certificate_result_eq
