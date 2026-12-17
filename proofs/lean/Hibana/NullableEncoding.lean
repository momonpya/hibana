import Std

set_option autoImplicit false

namespace Hibana.NullableEncoding

/-!
Exact proposed finite metadata encoding. This proves neither runtime admission
nor a nullable execution. The original scope identity is independent of the
minimum. Bit 3 belongs to a marker tag; bit 13 of the local *ordinal field*
belongs to that row's flags, never to an encoded ScopeId.
-/

inductive Minimum where
  | one
  | zero
  deriving DecidableEq, Repr

inductive Boundary where
  | enter
  | split
  | exit
  deriving DecidableEq, Repr

inductive Kind where
  | route
  | roll
  | parallel
  deriving DecidableEq, Repr

def bit : Bool → Nat
  | false => 0
  | true => 1

def Minimum.bit : Minimum → Nat
  | .one => 0
  | .zero => 1

def Boundary.code : Boundary → Nat
  | .enter => 0
  | .split => 1
  | .exit => 2

def Kind.code : Kind → Nat
  | .route => 0
  | .roll => 1
  | .parallel => 2

def markerTag (boundary : Boundary) (reentry : Bool) (minimum : Minimum) : Nat :=
  boundary.code + 4 * bit reentry + 8 * minimum.bit

def decodeBoundary (tag : Nat) : Option Boundary :=
  match tag % 4 with
  | 0 => some .enter
  | 1 => some .split
  | 2 => some .exit
  | _ => none

def decodeReentry (tag : Nat) : Bool := tag / 4 % 2 == 1

def decodeMinimum (tag : Nat) : Minimum := if tag / 8 == 1 then .zero else .one

def validMarker (kind : Kind) (tag : Nat) : Prop :=
  tag < 16 ∧ decodeBoundary tag ≠ none ∧
    (decodeMinimum tag = .one ∨
      (kind = .roll ∧ decodeBoundary tag ≠ some .split))

theorem marker_boundary_roundtrip (boundary : Boundary) (reentry : Bool)
    (minimum : Minimum) :
    decodeBoundary (markerTag boundary reentry minimum) = some boundary := by
  cases boundary <;> cases reentry <;> cases minimum <;> decide

theorem marker_reentry_roundtrip (boundary : Boundary) (reentry : Bool)
    (minimum : Minimum) :
    decodeReentry (markerTag boundary reentry minimum) = reentry := by
  cases boundary <;> cases reentry <;> cases minimum <;> decide

theorem marker_minimum_roundtrip (boundary : Boundary) (reentry : Bool)
    (minimum : Minimum) :
    decodeMinimum (markerTag boundary reentry minimum) = minimum := by
  cases boundary <;> cases reentry <;> cases minimum <;> decide

theorem marker_tag_injective {b₁ b₂ : Boundary} {r₁ r₂ : Bool}
    {m₁ m₂ : Minimum} (equal : markerTag b₁ r₁ m₁ = markerTag b₂ r₂ m₂) :
    b₁ = b₂ ∧ r₁ = r₂ ∧ m₁ = m₂ := by
  have hb := congrArg decodeBoundary equal
  have hr := congrArg decodeReentry equal
  have hm := congrArg decodeMinimum equal
  simp only [marker_boundary_roundtrip, Option.some.injEq] at hb
  simp only [marker_reentry_roundtrip] at hr
  simp only [marker_minimum_roundtrip] at hm
  exact ⟨hb, hr, hm⟩

theorem old_marker_bytes_unchanged (boundary : Boundary) (reentry : Bool) :
    markerTag boundary reentry .one = boundary.code + 4 * bit reentry := by
  simp [markerTag, Minimum.bit]

theorem tag_fits_one_byte (boundary : Boundary) (reentry : Bool)
    (minimum : Minimum) : markerTag boundary reentry minimum < 256 := by
  cases boundary <;> cases reentry <;> cases minimum <;> decide

theorem nullable_marker_requires_roll {kind : Kind} {tag : Nat}
    (valid : validMarker kind tag) (nullable : decodeMinimum tag = .zero) :
    kind = .roll := by
  rcases valid.2.2 with positive | allowed
  · simp [nullable] at positive
  · exact allowed.1

theorem nullable_split_rejected (reentry : Bool) :
    ¬ validMarker .roll (markerTag .split reentry .zero) := by
  unfold validMarker
  cases reentry <;> decide

def validPair (kind : Kind) (enter exit : Nat) : Prop :=
  validMarker kind enter ∧ validMarker kind exit ∧
  decodeBoundary enter = some .enter ∧ decodeBoundary exit = some .exit ∧
  decodeMinimum enter = decodeMinimum exit

theorem mismatched_roll_pair_rejected (r₁ r₂ : Bool) :
    ¬ validPair .roll (markerTag .enter r₁ .zero) (markerTag .exit r₂ .one) := by
  unfold validPair validMarker
  cases r₁ <;> cases r₂ <;> decide

/-- Existing encoded source identity, without any minimum bit. -/
def scopeId (kind : Kind) (ordinal : Nat) : Nat := 8192 * kind.code + ordinal

theorem scope_identity_does_not_depend_on_minimum (kind : Kind) (ordinal : Nat)
    (minimum : Minimum) :
    (scopeId kind ordinal, minimum).1 = scopeId kind ordinal := rfl

theorem scope_id_injective {k₁ k₂ : Kind} {o₁ o₂ : Nat}
    (h₁ : o₁ < 8192) (h₂ : o₂ < 8192)
    (equal : scopeId k₁ o₁ = scopeId k₂ o₂) : k₁ = k₂ ∧ o₁ = o₂ := by
  have ordinals : o₁ = o₂ := by
    have remainders := congrArg (fun value : Nat => value % 8192) equal
    simpa only [scopeId, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using remainders
  have codes : k₁.code = k₂.code := by
    have sums : 8192 * k₁.code + o₁ = 8192 * k₂.code + o₁ := by
      simpa only [scopeId, ← ordinals] using equal
    exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel sums)
  have kinds : k₁ = k₂ := by
    cases k₁ <;> cases k₂ <;> cases codes <;> rfl
  exact ⟨kinds, ordinals⟩

/-- The local roll row stores an ordinal, not a ScopeId. -/
def localOrdinalFlags (ordinal : Nat) (minimum : Minimum) : Nat :=
  ordinal + 8192 * minimum.bit

def localOrdinal (raw : Nat) : Nat := raw % 8192
def localMinimum (raw : Nat) : Minimum := if raw / 8192 == 1 then .zero else .one
def validLocal (raw : Nat) : Prop := raw < 16384

theorem local_ordinal_roundtrip (ordinal : Nat) (minimum : Minimum)
    (bounded : ordinal < 8192) :
    localOrdinal (localOrdinalFlags ordinal minimum) = ordinal := by
  cases minimum <;> simp [localOrdinal, localOrdinalFlags, Minimum.bit] <;> omega

theorem local_minimum_roundtrip (ordinal : Nat) (minimum : Minimum)
    (bounded : ordinal < 8192) :
    localMinimum (localOrdinalFlags ordinal minimum) = minimum := by
  cases minimum <;> simp [localMinimum, localOrdinalFlags, Minimum.bit] <;> omega

theorem local_flags_injective {o₁ o₂ : Nat} {m₁ m₂ : Minimum}
    (h₁ : o₁ < 8192) (h₂ : o₂ < 8192)
    (equal : localOrdinalFlags o₁ m₁ = localOrdinalFlags o₂ m₂) :
    o₁ = o₂ ∧ m₁ = m₂ := by
  have ho := congrArg localOrdinal equal
  have hm := congrArg localMinimum equal
  rw [local_ordinal_roundtrip o₁ m₁ h₁, local_ordinal_roundtrip o₂ m₂ h₂] at ho
  rw [local_minimum_roundtrip o₁ m₁ h₁, local_minimum_roundtrip o₂ m₂ h₂] at hm
  exact ⟨ho, hm⟩

theorem local_flags_valid (ordinal : Nat) (minimum : Minimum)
    (bounded : ordinal < 8192) : validLocal (localOrdinalFlags ordinal minimum) := by
  cases minimum <;> simp [validLocal, localOrdinalFlags, Minimum.bit] <;> omega

theorem local_flags_never_absent (ordinal : Nat) (minimum : Minimum)
    (bounded : ordinal < 8192) : localOrdinalFlags ordinal minimum ≠ 65535 := by
  have := local_flags_valid ordinal minimum bounded
  unfold validLocal at this
  omega

theorem positive_local_bytes_unchanged (ordinal : Nat) :
    localOrdinalFlags ordinal .one = ordinal := by
  simp [localOrdinalFlags, Minimum.bit]

/-- Only the compiled source's minimums select the snapshot version. -/
def snapshotVersion (nullable ownership : Bool) : Nat :=
  (if nullable then 2 else 1) + 65536 * bit ownership

def oldReaderAccepts (version : Nat) : Prop := version = 1 ∨ version = 65537

theorem nullable_snapshot_rejected_by_old_reader (ownership : Bool) :
    ¬ oldReaderAccepts (snapshotVersion true ownership) := by
  unfold oldReaderAccepts
  cases ownership <;> decide

theorem positive_snapshot_stays_version_one (ownership : Bool) :
    oldReaderAccepts (snapshotVersion false ownership) := by
  unfold oldReaderAccepts
  cases ownership <;> decide

def schemaAllows (version : Nat) (minimum : Minimum) : Prop :=
  ((version = 1 ∨ version = 65537) ∧ minimum = .one) ∨
  (version = 2 ∨ version = 65538)

theorem version_one_cannot_encode_nullable (ownership : Bool) :
    ¬ schemaAllows (snapshotVersion false ownership) .zero := by
  unfold schemaAllows
  cases ownership <;> decide

theorem version_two_preserves_ownership_bit (ownership : Bool) :
    snapshotVersion true ownership / 65536 = bit ownership := by
  cases ownership <;> decide

end Hibana.NullableEncoding
