set_option autoImplicit false

/-!
HEPC is a host execution-witness codec, separate from the compiled protocol
snapshot version. This model checks canonical typed row correspondence. The
Rust byte reader additionally checks u64/usize/u16 bounds and complete file
length, then reconstructs the SAME source/geometry/execution checker input.
No decoding result is an audit or runtime admission.
-/
namespace Hibana.NullableWitnessEncoding

inductive Step where
  | source | dormant
  | seq (a b : Nat) | par (a b : Nat) | choice (a b : Nat)
  | once (body : Nat) | more (a b : Nat) | independent (a b : Nat)
  | after (scope earlier next : Nat)
  | alongside (scope earlier next first last : Nat)
  | before (scope earlier next first last : Nat)
  | between (earlier : Nat) (resume : Option (Nat × Nat))
      (first split last leftThrough rightThrough : Nat)
  | liftChoice (earlier first split last choiceSplit scope : Nat)
      (choiceOnRight right : Bool)
  deriving DecidableEq, Repr

def bit (value : Bool) : Nat := if value then 1 else 0

def encode : Step → List Nat
  | .source => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .seq a b => [1, a, b, 0, 0, 0, 0, 0, 0, 0]
  | .par a b => [2, a, b, 0, 0, 0, 0, 0, 0, 0]
  | .choice a b => [3, a, b, 0, 0, 0, 0, 0, 0, 0]
  | .once body => [4, body, 0, 0, 0, 0, 0, 0, 0, 0]
  | .more a b => [5, a, b, 0, 0, 0, 0, 0, 0, 0]
  | .independent a b => [6, a, b, 0, 0, 0, 0, 0, 0, 0]
  | .after scope earlier next => [7, scope, earlier, next, 0, 0, 0, 0, 0, 0]
  | .alongside scope earlier next first last =>
      [8, scope, earlier, next, first, last, 0, 0, 0, 0]
  | .before scope earlier next first last =>
      [9, scope, earlier, next, first, last, 0, 0, 0, 0]
  | .dormant => [10, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .between earlier none first split last leftThrough rightThrough =>
      [11, earlier, 0, 0, 0, first, split, last, leftThrough, rightThrough]
  | .between earlier (some (scope, next)) first split last leftThrough rightThrough =>
      [11, earlier, 1, scope, next, first, split, last, leftThrough, rightThrough]
  | .liftChoice earlier first split last choiceSplit scope choiceOnRight right =>
      [12, earlier, first, split, last, choiceSplit, scope, bit choiceOnRight, bit right, 0]

def decode : List Nat → Option Step
  | [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] => some .source
  | [1, a, b, 0, 0, 0, 0, 0, 0, 0] => some (.seq a b)
  | [2, a, b, 0, 0, 0, 0, 0, 0, 0] => some (.par a b)
  | [3, a, b, 0, 0, 0, 0, 0, 0, 0] => some (.choice a b)
  | [4, a, 0, 0, 0, 0, 0, 0, 0, 0] => some (.once a)
  | [5, a, b, 0, 0, 0, 0, 0, 0, 0] => some (.more a b)
  | [6, a, b, 0, 0, 0, 0, 0, 0, 0] => some (.independent a b)
  | [7, scope, earlier, next, 0, 0, 0, 0, 0, 0] => some (.after scope earlier next)
  | [8, scope, earlier, next, first, last, 0, 0, 0, 0] =>
      some (.alongside scope earlier next first last)
  | [9, scope, earlier, next, first, last, 0, 0, 0, 0] =>
      some (.before scope earlier next first last)
  | [10, 0, 0, 0, 0, 0, 0, 0, 0, 0] => some .dormant
  | [11, earlier, 0, 0, 0, first, split, last, leftThrough, rightThrough] =>
      some (.between earlier none first split last leftThrough rightThrough)
  | [11, earlier, 1, scope, next, first, split, last, leftThrough, rightThrough] =>
      some (.between earlier (some (scope, next)) first split last leftThrough rightThrough)
  | [12, earlier, first, split, last, choiceSplit, scope, 0, 0, 0] =>
      some (.liftChoice earlier first split last choiceSplit scope false false)
  | [12, earlier, first, split, last, choiceSplit, scope, 0, 1, 0] =>
      some (.liftChoice earlier first split last choiceSplit scope false true)
  | [12, earlier, first, split, last, choiceSplit, scope, 1, 0, 0] =>
      some (.liftChoice earlier first split last choiceSplit scope true false)
  | [12, earlier, first, split, last, choiceSplit, scope, 1, 1, 0] =>
      some (.liftChoice earlier first split last choiceSplit scope true true)
  | _ => none

theorem each_complete_step_keeps_every_field (step : Step) : decode (encode step) = some step := by
  cases step with
  | between earlier resume first split last leftThrough rightThrough =>
      cases resume with
      | none => rfl
      | some pair => cases pair; rfl
  | liftChoice earlier first split last choiceSplit scope choiceOnRight right =>
      cases choiceOnRight <;> cases right <;> rfl
  | _ => rfl

theorem distinct_steps_never_share_a_canonical_encoding
    (first second : Step) (same : encode first = encode second) : first = second := by
  have decoded := congrArg decode same
  rw [each_complete_step_keeps_every_field, each_complete_step_keeps_every_field] at decoded
  exact Option.some.inj decoded

theorem every_step_has_exactly_ten_words (step : Step) : (encode step).length = 10 := by
  cases step with
  | between earlier resume first split last leftThrough rightThrough =>
      cases resume with
      | none => rfl
      | some pair => cases pair; rfl
  | _ => rfl

def legacy : Step → Bool
  | .dormant | .between .. | .liftChoice .. => false
  | _ => true

def encodeV2 (step : Step) : Option (List Nat) :=
  if legacy step then some ((encode step).take 6) else none

def decodeV2 (words : List Nat) : Option Step :=
  if words.length = 6 then
    (decode (words ++ [0, 0, 0, 0])).bind fun step => if legacy step then some step else none
  else none

theorem legacy_six_word_fields_are_unchanged (step : Step) (old : legacy step = true) :
    decodeV2 ((encode step).take 6) = some step := by
  cases step <;> first | rfl | cases old

theorem version_two_rejects_nullable_or_extended_tags :
    decodeV2 [10, 0, 0, 0, 0, 0] = none ∧
      decodeV2 [11, 0, 0, 0, 0, 0] = none ∧
      decodeV2 [12, 0, 0, 0, 0, 0] = none := by decide

inductive OrderNode where
  | original (slot : Nat) | seq (a b : Nat) | par (a b : Nat)
  deriving DecidableEq, Repr
def encodeNode : OrderNode → List Nat
  | .original slot => [0, slot, 0]
  | .seq a b => [1, a, b]
  | .par a b => [2, a, b]
def decodeNode : List Nat → Option OrderNode
  | [0, slot, 0] => some (.original slot)
  | [1, a, b] => some (.seq a b)
  | [2, a, b] => some (.par a b)
  | _ => none
theorem every_original_slot_and_binary_child_is_preserved (node : OrderNode) :
    decodeNode (encodeNode node) = some node := by cases node <;> rfl

def witnessVersion (steps : List Step) (cutCount nodeCount : Nat) : Nat :=
  if steps.all legacy && decide (cutCount = 0 ∧ nodeCount = 0) then 2 else 3

theorem ordinary_positive_witness_keeps_version_two
    (steps : List Step) (old : steps.all legacy = true) : witnessVersion steps 0 0 = 2 := by
  simp [witnessVersion, old]

theorem a_nonempty_weave_uses_the_separate_version_three
    (steps : List Step) (cutCount nodeCount : Nat) (nonempty : nodeCount ≠ 0) :
    witnessVersion steps cutCount nodeCount = 3 := by
  simp [witnessVersion, nonempty]

theorem header_only_version_upgrade_is_not_canonical
    (steps : List Step) (old : steps.all legacy = true) :
    decide (3 = witnessVersion steps 0 0) = false := by
  simp [ordinary_positive_witness_keeps_version_two steps old]

theorem reserved_words_and_invalid_flags_are_not_erased :
    decode [10, 0, 0, 0, 0, 0, 0, 0, 0, 1] = none ∧
      decode [11, 4, 0, 1, 0, 1, 2, 3, 4, 5] = none ∧
      decode [12, 4, 1, 2, 3, 4, 8192, 2, 0, 0] = none ∧
      decodeNode [0, 5, 1] = none := by decide

#print axioms each_complete_step_keeps_every_field
#print axioms distinct_steps_never_share_a_canonical_encoding
#print axioms every_step_has_exactly_ten_words
#print axioms legacy_six_word_fields_are_unchanged
#print axioms version_two_rejects_nullable_or_extended_tags
#print axioms every_original_slot_and_binary_child_is_preserved
#print axioms ordinary_positive_witness_keeps_version_two
#print axioms a_nonempty_weave_uses_the_separate_version_three
#print axioms header_only_version_upgrade_is_not_canonical
#print axioms reserved_words_and_invalid_flags_are_not_erased
end Hibana.NullableWitnessEncoding
