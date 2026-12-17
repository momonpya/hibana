import Hibana.ReceiveActorSelectionDispatch

/- Specialize exactly three Context.linear [] values. Preserve the decision
   image, event references and repeated body; no decision-count premise.
   Nonempty/non-Linear contexts remain Owned. The imported four-form Context
   model is unchanged. Expr models finite unfoldings of checked backward DAG
   rows; encoding/unfolding, borrowed storage and arbitrary Rust termination
   are implementation boundaries. No finite query bound is imposed. -/
namespace Hibana.ReceiveUnselectedActorMap
open Hibana.ReceiveActorSelectionDispatch

def emptyPaths : Paths := ⟨.linear [], .linear [], .linear []⟩

def isEmptyLinear : Context → Bool
  | .linear base => base.isEmpty
  | .indexed _ | .sourceSlots _ | .choice _ _ => false

def pathsEmpty (paths : Paths) : Bool :=
  isEmptyLinear paths.shared && isEmptyLinear paths.current && isEmptyLinear paths.next

theorem empty_linear_exact (context : Context) :
    isEmptyLinear context = true ↔ context = .linear [] := by
  cases context <;> simp [isEmptyLinear]

theorem empty_paths_exact (paths : Paths) :
    pathsEmpty paths = true ↔ paths = emptyPaths := by
  cases paths
  simp [pathsEmpty, emptyPaths, empty_linear_exact, and_assoc]

theorem empty_context_selection (repeated : Option Body) (scope : Scope) (iteration : Nat) :
    directSelection (.owned emptyPaths repeated) scope iteration = none := by
  cases repeated <;> simp [directSelection, emptyPaths, Context.get, linearGet]

theorem original_visit_ignores_paths (paths : Paths) (repeated : Option Body)
    (scope : Scope) (iteration : Nat) :
    visit (.owned paths repeated) scope iteration =
      visit (.owned emptyPaths repeated) scope iteration := by
  cases repeated <;> rfl

inductive Expr where
  | actor (role : Fin 256)
  | choice (scope : Scope) (left right : Expr)

inductive Reference where
  | actor (role : Fin 256)
  | decision (index : Nat)

structure Pair where
  sender : Reference
  receiver : Reference

structure Data where
  image : List Expr
  events : List Pair
  repeated : Option Body

inductive QueryMap where
  | logical
  | owned (data : Data) (paths : Paths)
  | unselected (data : Data)

def construct (data : Data) (paths : Paths) : QueryMap :=
  if pathsEmpty paths then .unselected data else .owned data paths

def metadata : QueryMap → Option Data
  | .logical => none
  | .owned data _ | .unselected data => some data

def selection (map : QueryMap) (scope : Scope) (iteration : Nat) : Option Arm :=
  match map with
  | .logical | .unselected _ => none
  | .owned data paths => directSelection (.owned paths data.repeated) scope iteration

def visitOf (map : QueryMap) (scope : Scope) (iteration : Nat) : Visit :=
  match metadata map with
  | none => .shared
  | some data => visit (.owned emptyPaths data.repeated) scope iteration

theorem constructed_metadata_preserved (data : Data) (paths : Paths) :
    metadata (construct data paths) = some data := by
  unfold construct
  split <;> rfl

theorem constructed_selection_preserved (data : Data) (paths : Paths)
    (scope : Scope) (iteration : Nat) :
    selection (construct data paths) scope iteration =
      selection (.owned data paths) scope iteration := by
  unfold construct
  split
  · rename_i empty
    have same := (empty_paths_exact paths).mp empty
    subst paths
    exact (empty_context_selection data.repeated scope iteration).symm
  · rfl

theorem constructed_visit_preserved (data : Data) (paths : Paths)
    (scope : Scope) (iteration : Nat) :
    visitOf (construct data paths) scope iteration =
      visitOf (.owned data paths) scope iteration := by
  unfold visitOf
  rw [constructed_metadata_preserved]
  rfl

theorem initial_empty_constructs_unselected (data : Data) :
    construct data emptyPaths = .unselected data := by
  rfl

theorem other_contexts_stay_owned (data : Data) (paths : Paths)
    (notEmpty : pathsEmpty paths = false) :
    construct data paths = .owned data paths := by
  simp [construct, notEmpty]

structure NeedChoice where
  scope : Scope
  visit : Visit

inductive Fault where
  | needChoice (choice : NeedChoice)
  | invalidReference

def decode (image : List Expr) : Reference → Option Expr
  | .actor role => some (.actor role)
  | .decision index => image[index]?

def receiverExpr (map : QueryMap) (iteration : Nat) : Expr → Except Fault (Fin 256)
  | .actor role => .ok role
  | .choice scope left right =>
      match selection map scope iteration with
      | some .left => receiverExpr map iteration left
      | some .right => receiverExpr map iteration right
      | none => .error (.needChoice ⟨scope, visitOf map scope iteration⟩)

def knownExpr (map : QueryMap) (iteration : Nat) (facts : Fin 256 → Bool) :
    Expr → Except Fault Bool
  | .actor role => .ok (facts role)
  | .choice scope left right =>
      match selection map scope iteration with
      | some .left => knownExpr map iteration facts left
      | some .right => knownExpr map iteration facts right
      | none =>
          let a := knownExpr map iteration facts left
          let b := knownExpr map iteration facts right
          match a, b with
          | .ok true, .ok true => .ok true
          | _, _ => .error (.needChoice ⟨scope, visitOf map scope iteration⟩)

theorem every_receiver_expression_preserved (data : Data) (paths : Paths)
    (iteration : Nat) (expression : Expr) :
    receiverExpr (construct data paths) iteration expression =
      receiverExpr (.owned data paths) iteration expression := by
  induction expression with
  | actor role => rfl
  | choice scope left right leftIH rightIH =>
      simp only [receiverExpr, constructed_selection_preserved,
        constructed_visit_preserved, leftIH, rightIH]

theorem every_known_expression_preserved (data : Data) (paths : Paths)
    (iteration : Nat) (facts : Fin 256 → Bool) (expression : Expr) :
    knownExpr (construct data paths) iteration facts expression =
      knownExpr (.owned data paths) iteration facts expression := by
  induction expression with
  | actor role => rfl
  | choice scope left right leftIH rightIH =>
      simp only [knownExpr, constructed_selection_preserved,
        constructed_visit_preserved, leftIH, rightIH]

def receiver (map : QueryMap) (event : Nat) (logicalReceiver : Fin 256)
    (iteration : Nat) : Except Fault (Fin 256) :=
  match metadata map with
  | none => .ok logicalReceiver
  | some data =>
      match data.events[event]? with
      | none => .error .invalidReference
      | some pair =>
          match decode data.image pair.receiver with
          | none => .error .invalidReference
          | some expression => receiverExpr map iteration expression

def senderKnown (map : QueryMap) (event : Nat) (logicalSender : Fin 256)
    (iteration : Nat) (facts : Fin 256 → Bool) : Except Fault Bool :=
  match metadata map with
  | none => .ok (facts logicalSender)
  | some data =>
      match data.events[event]? with
      | none => .error .invalidReference
      | some pair =>
          match decode data.image pair.sender with
          | none => .error .invalidReference
          | some expression => knownExpr map iteration facts expression

theorem event_receiver_preserved (data : Data) (paths : Paths) (event : Nat)
    (logicalReceiver : Fin 256) (iteration : Nat) :
    receiver (construct data paths) event logicalReceiver iteration =
      receiver (.owned data paths) event logicalReceiver iteration := by
  unfold receiver
  rw [constructed_metadata_preserved]
  simp only [metadata, every_receiver_expression_preserved]

theorem event_sender_known_preserved (data : Data) (paths : Paths) (event : Nat)
    (logicalSender : Fin 256) (iteration : Nat) (facts : Fin 256 → Bool) :
    senderKnown (construct data paths) event logicalSender iteration facts =
      senderKnown (.owned data paths) event logicalSender iteration facts := by
  unfold senderKnown
  rw [constructed_metadata_preserved]
  simp only [metadata, every_known_expression_preserved]

theorem unselected_receiver_keeps_need_choice (data : Data) (scope : Scope)
    (iteration : Nat) (left right : Expr) :
    receiverExpr (.unselected data) iteration (.choice scope left right) =
      .error (.needChoice ⟨scope, visit (.owned emptyPaths data.repeated) scope iteration⟩) := by
  rfl

theorem unselected_known_checks_both_then_reports_parent (data : Data) (scope : Scope)
    (iteration : Nat) (facts : Fin 256 → Bool) (left right : Expr) :
    knownExpr (.unselected data) iteration facts (.choice scope left right) =
      match knownExpr (.unselected data) iteration facts left,
          knownExpr (.unselected data) iteration facts right with
      | .ok true, .ok true => .ok true
      | _, _ => .error (.needChoice
          ⟨scope, visit (.owned emptyPaths data.repeated) scope iteration⟩) := by
  rfl

def selectAt (paths : Paths) (which : Visit) (selected : Selection) : Paths :=
  match which with
  | .shared => { paths with shared := .choice selected paths.shared }
  | .current => { paths with current := .choice selected paths.current }
  | .next => { paths with next := .choice selected paths.next }

theorem any_retry_choice_is_not_initial_empty (paths : Paths) (which : Visit)
    (selected : Selection) : pathsEmpty (selectAt paths which selected) = false := by
  cases which <;> simp [selectAt, pathsEmpty, isEmptyLinear]

theorem every_retry_reconstructs_owned (data : Data) (paths : Paths)
    (choice : NeedChoice) (arm : Arm) :
    construct data (selectAt paths choice.visit ⟨choice.scope, arm⟩) =
      .owned data (selectAt paths choice.visit ⟨choice.scope, arm⟩) := by
  exact other_contexts_stay_owned data _ (any_retry_choice_is_not_initial_empty _ _ _)

theorem exact_need_choice_is_preserved (data : Data) (paths : Paths) (iteration : Nat)
    (expression : Expr) (choice : NeedChoice) :
    receiverExpr (construct data paths) iteration expression = .error (.needChoice choice) ↔
      receiverExpr (.owned data paths) iteration expression = .error (.needChoice choice) := by
  rw [every_receiver_expression_preserved]

theorem exact_known_need_choice_is_preserved (data : Data) (paths : Paths)
    (iteration : Nat) (facts : Fin 256 → Bool) (expression : Expr) (choice : NeedChoice) :
    knownExpr (construct data paths) iteration facts expression = .error (.needChoice choice) ↔
      knownExpr (.owned data paths) iteration facts expression = .error (.needChoice choice) := by
  rw [every_known_expression_preserved]

end Hibana.ReceiveUnselectedActorMap
