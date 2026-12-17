/-
  Hoist the immutable head-only rejection out of the complete later-row scan.
  `head` is the exact optional result of linear_roll_at on the same source.
  `pair` contains every preceding pair-specific rejection. `rest` contains
  every remaining witness check. No candidate row or receipt check is changed.
-/
namespace Hibana.PositiveEntryHeadFilter

variable {R H W : Type}

def witness (head : Option H) (pair : R → Bool)
    (rest : H → R → Option W) (request : R) : Option W :=
  if pair request then head.bind (fun h => rest h request) else none

def rejects (head : Option H) (pair : R → Bool)
    (rest : H → R → Option W) (invalid : R → W → Bool) (request : R) : Bool :=
  match witness head pair rest request with
  | none => false
  | some guard => invalid request guard

theorem no_head_has_no_witness (pair : R → Bool)
    (rest : H → R → Option W) (request : R) :
    witness none pair rest request = none := by
  cases h : pair request <;> simp [witness, h]

theorem no_head_has_no_rejection (pair : R → Bool)
    (rest : H → R → Option W) (invalid : R → W → Bool) (request : R) :
    rejects none pair rest invalid request = false := by
  simp [rejects, no_head_has_no_witness]

theorem complete_candidate_fold_preserved
    (requests : List R) (head : Option H) (pair : R → Bool)
    (rest : H → R → Option W) (invalid : R → W → Bool) :
    requests.any (rejects head pair rest invalid) =
      (head.isSome && requests.any (rejects head pair rest invalid)) := by
  cases head with
  | some h => rfl
  | none =>
    induction requests with
    | nil => rfl
    | cons request restRequests ih =>
      simp only [List.any_cons, no_head_has_no_rejection, Bool.false_or]
      exact ih

end Hibana.PositiveEntryHeadFilter

#print axioms Hibana.PositiveEntryHeadFilter.no_head_has_no_witness
#print axioms Hibana.PositiveEntryHeadFilter.no_head_has_no_rejection
#print axioms Hibana.PositiveEntryHeadFilter.complete_candidate_fold_preserved
