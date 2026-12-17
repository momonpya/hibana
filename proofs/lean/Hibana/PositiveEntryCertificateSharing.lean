namespace Hibana.PositiveEntryCertificateSharing
variable {S R W C : Type} (query : S → R → Option W)
  (check : S → R → W → Option C) (snapshot : S) (request : R)

def receipts : Option C :=
  (query snapshot request).bind (check snapshot request)

def repeatedInvalid : Bool :=
  (query snapshot request).isSome &&
    (receipts query check snapshot request).isNone

def sharedInvalid : Bool :=
  match query snapshot request with
  | none => false
  | some witness => (check snapshot request witness).isNone

theorem receipt_query_factoring :
    receipts query check snapshot request =
      (match query snapshot request with
       | none => none
       | some witness => check snapshot request witness) := by
  cases h : query snapshot request <;> simp [receipts, h]

theorem validation_query_sharing :
    repeatedInvalid query check snapshot request =
      sharedInvalid query check snapshot request := by
  cases h : query snapshot request <;> simp [repeatedInvalid, sharedInvalid, receipts, h]

theorem supplied_witness_keeps_receipts (witness : W)
    (fromSameSource : query snapshot request = some witness) :
    receipts query check snapshot request = check snapshot request witness := by
  simp [receipts, fromSameSource]

theorem complete_rejection_fold_preserved (requests : List R) :
    requests.any (repeatedInvalid query check snapshot) =
      requests.any (sharedInvalid query check snapshot) := by
  induction requests with
  | nil => rfl
  | cons request rest ih =>
    simp only [List.any_cons, validation_query_sharing, ih]
end Hibana.PositiveEntryCertificateSharing

#print axioms Hibana.PositiveEntryCertificateSharing.receipt_query_factoring
#print axioms Hibana.PositiveEntryCertificateSharing.validation_query_sharing
#print axioms Hibana.PositiveEntryCertificateSharing.supplied_witness_keeps_receipts
#print axioms Hibana.PositiveEntryCertificateSharing.complete_rejection_fold_preserved
