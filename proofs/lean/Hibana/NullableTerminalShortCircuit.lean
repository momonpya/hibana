import Std

set_option autoImplicit false

namespace Hibana.NullableTerminalShortCircuit

/-!
A source-shaped reconstruction of nullable_terminal_cut_with_later, including
the original invariant and pending errors and the order of every lazy query.
Only the semantic result is equated: the internal read sequence deliberately
changes. Incomplete and nonquiet bodies no longer run the origin search.

The snapshot contains the results of pure, total queries. No lemma assumes
that quiet or complete implies valid origins, that receipts are dispensable,
or that rejection can be converted into success. Native source correspondence
and the actor-lease/valid-image boundary are documented beside this file.
-/

inductive AdmissionError where
  | invariant
  | otherViewPending
  deriving DecidableEq, Repr

abbrev Result := Except AdmissionError Unit

inductive Query where
  | bounds
  | pendingReset
  | pendingBody
  | stagedInput
  | fullOrigins
  | quiet
  | complete
  | receipts
  | foreignChildren
  deriving DecidableEq, Repr

structure Bounds where
  first : Nat
  split : Nat
  stop : Nat

structure Snapshot where
  bounds : Option Bounds
  pendingReset : Bool
  pendingBody : Bool
  stagedInput : Bool
  fullOrigins : Bool
  quiet : Bool
  complete : Bool
  receipts : Bool
  foreignChildren : Bool

structure Evaluation where
  result : Result
  reads : List Query

def finish (result : Result) : Evaluation := ⟨result, []⟩

def accept : Evaluation := finish (.ok ())

def reject : Evaluation := finish (.error .otherViewPending)

def invariant : Evaluation := finish (.error .invariant)

/-- A read-only query followed by exactly the selected continuation. The log
is diagnostic metadata; it never authorizes or updates protocol state. -/
def inspect {α : Type} (question : Query) (answer : α)
    (next : α → Evaluation) : Evaluation :=
  let evaluation := next answer
  ⟨evaluation.result, question :: evaluation.reads⟩

def receiptTail (snapshot : Snapshot) : Evaluation :=
  inspect .receipts snapshot.receipts fun receipts =>
    if receipts then
      inspect .foreignChildren snapshot.foreignChildren fun children =>
        if children then accept else reject
    else reject

/-- Original order after the three pending checks. -/
def originalTail (snapshot : Snapshot) : Evaluation :=
  inspect .fullOrigins snapshot.fullOrigins fun origins =>
    if !origins then reject
    else
      inspect .quiet snapshot.quiet fun quiet =>
        if quiet then accept
        else
          inspect .complete snapshot.complete fun complete =>
            if complete then receiptTail snapshot else reject

/-- The shared origin/receipt suffix after quiet or complete has been read.
Origins still precede every success, including the quiet case. -/
def reorderedOriginTail (snapshot : Snapshot) (quiet : Bool) : Evaluation :=
  inspect .fullOrigins snapshot.fullOrigins fun origins =>
    if !origins then reject
    else if quiet then accept
    else receiptTail snapshot

/-- Proposed order. Incomplete nonquiet bodies return the same pending error
before the origin search; complete and quiet cases retain that search. -/
def reorderedTail (snapshot : Snapshot) : Evaluation :=
  inspect .quiet snapshot.quiet fun quiet =>
    if quiet then reorderedOriginTail snapshot quiet
    else
      inspect .complete snapshot.complete fun complete =>
        if complete then reorderedOriginTail snapshot quiet else reject

/-- The unchanged prefix, including bounds failure and the left-to-right
short-circuit order of all three pending checks. -/
def pendingPrefix (snapshot : Snapshot) (tail : Unit → Evaluation) : Evaluation :=
  inspect .bounds snapshot.bounds fun bounds =>
    match bounds with
    | none => invariant
    | some _ =>
      inspect .pendingReset snapshot.pendingReset fun reset =>
        if reset then reject
        else
          inspect .pendingBody snapshot.pendingBody fun pending =>
            if pending then reject
            else
              inspect .stagedInput snapshot.stagedInput fun staged =>
                if staged then reject else tail ()

def originalCut (snapshot : Snapshot) : Evaluation :=
  pendingPrefix snapshot fun _ => originalTail snapshot

def reorderedCut (snapshot : Snapshot) : Evaluation :=
  pendingPrefix snapshot fun _ => reorderedTail snapshot

theorem tail_result_equal (snapshot : Snapshot) :
    (originalTail snapshot).result = (reorderedTail snapshot).result := by
  cases hOrigins : snapshot.fullOrigins <;>
    cases hQuiet : snapshot.quiet <;>
    cases hComplete : snapshot.complete <;>
    simp [originalTail, reorderedTail, reorderedOriginTail, inspect,
      hOrigins, hQuiet, hComplete]

theorem pending_prefix_result_congr (snapshot : Snapshot)
    (first second : Unit → Evaluation)
    (same : (first ()).result = (second ()).result) :
    (pendingPrefix snapshot first).result =
      (pendingPrefix snapshot second).result := by
  cases hBounds : snapshot.bounds with
  | none => simp [pendingPrefix, inspect, hBounds]
  | some bounds =>
    cases hReset : snapshot.pendingReset <;>
      cases hPending : snapshot.pendingBody <;>
      cases hStaged : snapshot.stagedInput <;>
      simp [pendingPrefix, inspect, hBounds, hReset, hPending, hStaged, same]

/-- Exact equality of every return value, including Invariant and
OtherViewPending; no positivity or implication among query answers is used. -/
theorem cut_result_equal (snapshot : Snapshot) :
    (originalCut snapshot).result = (reorderedCut snapshot).result := by
  exact pending_prefix_result_congr snapshot
    (fun _ => originalTail snapshot) (fun _ => reorderedTail snapshot)
    (tail_result_equal snapshot)

theorem incomplete_tail_rejects_without_origins (snapshot : Snapshot)
    (nonquiet : snapshot.quiet = false) (incomplete : snapshot.complete = false) :
    (reorderedTail snapshot).result = .error .otherViewPending ∧
      (reorderedTail snapshot).reads = [.quiet, .complete] := by
  simp [reorderedTail, inspect, nonquiet, incomplete, reject, finish]

theorem quiet_success_still_requires_origins (snapshot : Snapshot)
    (quiet : snapshot.quiet = true) (noOrigins : snapshot.fullOrigins = false) :
    (reorderedTail snapshot).result = .error .otherViewPending ∧
      (reorderedTail snapshot).reads = [.quiet, .fullOrigins] := by
  simp [reorderedTail, reorderedOriginTail, inspect, quiet, noOrigins, reject, finish]

theorem completed_success_still_checks_receipts (snapshot : Snapshot)
    (nonquiet : snapshot.quiet = false) (complete : snapshot.complete = true)
    (origins : snapshot.fullOrigins = true) :
    (reorderedTail snapshot).result = (receiptTail snapshot).result ∧
      (reorderedTail snapshot).reads =
        [.quiet, .complete, .fullOrigins] ++ (receiptTail snapshot).reads := by
  simp [reorderedTail, reorderedOriginTail, inspect, nonquiet, complete, origins]

theorem same_error_iff (snapshot : Snapshot) (error : AdmissionError) :
    (originalCut snapshot).result = .error error ↔
      (reorderedCut snapshot).result = .error error := by
  rw [cut_result_equal]

/-!
Native later-closure recursion has one bounded level: a true-mode receipt or
foreign-child query may call cut_with_later(later, false), while false mode
uses nullable_terminal_no_restore and never recurses through later closure.
The following result lifts the local theorem through every such pure query
composition. No equality of recursive answers is assumed: base answers are
equated using cut_result_equal, then substituted into the unchanged derivation.
-/

def originalBase {Scope : Type} (queries : Scope → Snapshot) : Scope → Result :=
  fun scope => (originalCut (queries scope)).result

def reorderedBase {Scope : Type} (queries : Scope → Snapshot) : Scope → Result :=
  fun scope => (reorderedCut (queries scope)).result

theorem base_function_equal {Scope : Type} (queries : Scope → Snapshot) :
    originalBase queries = reorderedBase queries := by
  funext scope
  exact cut_result_equal (queries scope)

def originalWithLater {Scope : Type} (base : Scope → Snapshot)
    (derive : (Scope → Result) → Scope → Snapshot) (scope : Scope) : Result :=
  (originalCut (derive (originalBase base) scope)).result

def reorderedWithLater {Scope : Type} (base : Scope → Snapshot)
    (derive : (Scope → Result) → Scope → Snapshot) (scope : Scope) : Result :=
  (reorderedCut (derive (reorderedBase base) scope)).result

theorem later_closure_result_equal {Scope : Type} (base : Scope → Snapshot)
    (derive : (Scope → Result) → Scope → Snapshot) (scope : Scope) :
    originalWithLater base derive scope = reorderedWithLater base derive scope := by
  unfold originalWithLater reorderedWithLater
  rw [base_function_equal]
  exact cut_result_equal (derive (reorderedBase base) scope)

#print axioms tail_result_equal
#print axioms pending_prefix_result_congr
#print axioms cut_result_equal
#print axioms incomplete_tail_rejects_without_origins
#print axioms quiet_success_still_requires_origins
#print axioms completed_success_still_checks_receipts
#print axioms same_error_iff
#print axioms base_function_equal
#print axioms later_closure_result_equal

end Hibana.NullableTerminalShortCircuit
