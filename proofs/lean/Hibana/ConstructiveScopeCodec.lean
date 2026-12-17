import Std
set_option autoImplicit false

namespace Hibana.ConstructiveScopeCodec

theorem mask_bits_constructively (width bit : Nat) :
    (2 ^ width - 1).testBit bit = decide (bit < width) := by
  induction width generalizing bit with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_testBit, Nat.not_lt_zero, decide_false]
  | succ width inductionHypothesis =>
    have positive : 0 < 2 ^ width := Nat.two_pow_pos width
    cases bit with
    | zero =>
      rw [Nat.testBit_zero]
      have low : (2 ^ (width + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]
        omega
      simp only [low, Nat.zero_lt_succ, decide_true]
    | succ bit =>
      rw [Nat.testBit_succ]
      have rest : (2 ^ (width + 1) - 1) / 2 = 2 ^ width - 1 := by
        rw [Nat.pow_succ]
        omega
      rw [rest, inductionHypothesis]
      simp only [Nat.succ_lt_succ_iff]

theorem mask_by_explicit_bits (value width : Nat) :
    value &&& (2 ^ width - 1) = value % 2 ^ width := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, mask_bits_constructively]
  exact Bool.and_comm _ _

theorem original_roll_or_is_bounded_add (slot : Nat) (small : slot < 8192) :
    8192 ||| slot = 8192 + slot := by
  have separated := Nat.two_pow_add_eq_or_of_lt (i := 13) small 1
  simpa only [Nat.mul_one, show 2 ^ 13 = 8192 from rfl] using separated.symm

theorem literal_u16_roll_constructor_is_add (slot : Nat) (small : slot < 8192) :
    ((1 : UInt16) <<< 13) ||| UInt16.ofNat slot = UInt16.ofNat (8192 + slot) := by
  apply UInt16.toNat_inj.mp
  have capacity : slot < UInt16.size := by
    change slot < 65536
    omega
  have sumCapacity : 8192 + slot < UInt16.size := by
    change 8192 + slot < 65536
    omega
  rw [UInt16.toNat_or, UInt16.toNat_ofNat_of_lt' capacity,
    UInt16.toNat_ofNat_of_lt' sumCapacity]
  change 8192 ||| slot = 8192 + slot
  exact original_roll_or_is_bounded_add slot small

def wordEncode : Option Nat → UInt16
  | none => 65535
  | some slot => UInt16.ofNat slot

def wordDecode (word : UInt16) : Option Nat :=
  if word.toNat = 65535 then none else some word.toNat

def BoundedOrdinal (ordinal : Option Nat) : Prop :=
  ∀ slot, ordinal = some slot → slot < 8192

def AcceptedWord (word : UInt16) : Prop :=
  word.toNat = 65535 ∨ word.toNat < 8192

theorem bounded_ordinal_cannot_equal_sentinel (slot : Nat) (small : slot < 8192) :
    (UInt16.ofNat slot).toNat ≠ 65535 := by
  have capacity : slot < UInt16.size := by
    change slot < 65536
    omega
  rw [UInt16.toNat_ofNat_of_lt' capacity]
  omega

theorem bounded_ordinal_word_round_trip (ordinal : Option Nat)
    (bounded : BoundedOrdinal ordinal) : wordDecode (wordEncode ordinal) = ordinal := by
  cases ordinal with
  | none => rfl
  | some slot =>
    have small := bounded slot rfl
    have capacity : slot < UInt16.size := by
      change slot < 65536
      omega
    have notSentinel : slot ≠ 65535 := by omega
    simp only [wordEncode, wordDecode, notSentinel, ↓reduceIte,
      UInt16.toNat_ofNat_of_lt' capacity]

theorem every_word_round_trips (word : UInt16) :
    wordEncode (wordDecode word) = word := by
  unfold wordDecode
  split
  · rename_i sentinel
    apply UInt16.toNat_inj.mp
    change 65535 = word.toNat
    exact sentinel.symm
  · simp only [wordEncode, UInt16.ofNat_toNat]

theorem encoded_bounded_ordinal_is_accepted (ordinal : Option Nat)
    (bounded : BoundedOrdinal ordinal) : AcceptedWord (wordEncode ordinal) := by
  cases ordinal with
  | none => exact Or.inl rfl
  | some slot =>
    have small := bounded slot rfl
    have capacity : slot < UInt16.size := by
      change slot < 65536
      omega
    exact Or.inr ((UInt16.toNat_ofNat_of_lt' capacity).symm ▸ small)

theorem accepted_word_decodes_to_bounded_ordinal (word : UInt16)
    (accepted : AcceptedWord word) : BoundedOrdinal (wordDecode word) := by
  intro slot same
  unfold wordDecode at same
  split at same
  · cases same
  · rename_i notSentinel
    have slotSame := Option.some.inj same
    rcases accepted with sentinel | small
    · exact False.elim (notSentinel sentinel)
    · exact slotSame ▸ small

def wordWrite (table : Nat → UInt16) (slot : Nat) (outer : Option Nat) : Nat → UInt16 :=
  fun other => if other = slot then wordEncode outer else table other

def ordinalWrite (table : Nat → Option Nat) (slot : Nat) (outer : Option Nat) : Nat → Option Nat :=
  fun other => if other = slot then outer else table other

theorem actual_word_write_decodes_to_the_same_ordinal_write
    (table : Nat → UInt16) (slot : Nat) (outer : Option Nat)
    (bounded : BoundedOrdinal outer) :
    (fun other => wordDecode (wordWrite table slot outer other)) =
      ordinalWrite (fun other => wordDecode (table other)) slot outer := by
  funext other
  by_cases same : other = slot
  · simp only [wordWrite, ordinalWrite, same, ↓reduceIte,
      bounded_ordinal_word_round_trip outer bounded]
  · simp only [wordWrite, ordinalWrite, same, ↓reduceIte]

theorem actual_word_write_preserves_accepted_words
    (table : Nat → UInt16) (slot : Nat) (outer : Option Nat)
    (valid : ∀ other, AcceptedWord (table other)) (bounded : BoundedOrdinal outer) :
    ∀ other, AcceptedWord (wordWrite table slot outer other) := by
  intro other
  by_cases same : other = slot
  · simp only [wordWrite, same, ↓reduceIte]
    exact encoded_bounded_ordinal_is_accepted outer bounded
  · simp only [wordWrite, same, ↓reduceIte]
    exact valid other

theorem initial_word_table_is_absent_and_accepted :
    (∀ slot : Nat, wordDecode ((fun _ => (65535 : UInt16)) slot) = none) ∧
      (∀ slot : Nat, AcceptedWord ((fun _ => (65535 : UInt16)) slot)) := by
  exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩

theorem actual_saved_head_is_the_encoded_current_ordinal
    (current : Option Nat) (bounded : BoundedOrdinal current) :
    wordDecode (wordEncode current) = current :=
  bounded_ordinal_word_round_trip current bounded

end Hibana.ConstructiveScopeCodec
