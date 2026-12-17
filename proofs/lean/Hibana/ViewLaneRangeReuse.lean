import Hibana.NullableFieldProjection

set_option autoImplicit false
set_option maxRecDepth 4096

/-!
Draft 247. Only an adjacent actual strict receipt establishes check status.
The constructor facts below are checked fields, bounds and adjacent keys,
not an assumption of a sorted producer or a correct lookup. The unconditional
permutation checks precede the Rust route-free continue. The unchanged actor
mask may emit repeated source events in distinct directions; no uniqueness or
ordering of source effects is used by this optimization.

This model observes callback state, ordered trace, ordinary return and invariant
failure. It does not equate immutable byte-read counts, machine instructions,
panic text, unwinding hooks, wall time or allocator performance.
-/
namespace Hibana.ViewLaneRangeReuse

open NullableFieldProjection (Action Result Fault pureRead bindAction)

inductive Direction where
  | localOp
  | send
  | receive
  deriving DecidableEq, Repr

def rawDirection (flags : UInt8) : Option Direction :=
  match (flags &&& 254).toNat with
  | 0 => some .localOp
  | 2 => some .send
  | 4 => some .receive
  | _ => none

def runtimeDirection (flags : UInt8) : Direction :=
  if flags &&& 4 != 0 then .receive
  else if flags &&& 2 != 0 then .send
  else .localOp

private theorem decoded_direction_matches_runtime
    (flags : UInt8) (direction : Direction)
    (accepted : rawDirection flags = some direction) :
    runtimeDirection flags = direction := by
  have finite : (List.range 256).all (fun bits =>
      match rawDirection (UInt8.ofNat bits) with
      | none => true
      | some decoded => decide (runtimeDirection (UInt8.ofNat bits) = decoded)) = true := by
    decide
  have result := (List.all_eq_true.mp finite) flags.toNat
    (List.mem_range.mpr flags.toNat_lt_size)
  simp only [UInt8.ofNat_toNat, accepted] at result
  exact of_decide_eq_true result

structure SourceRow where
  fromRole : UInt8
  toRole : UInt8
  lane : UInt8

structure Facet where
  effect : Nat
  direction : Direction

structure ResidentRow where
  effect : UInt16
  flags : UInt8
  lane : UInt8

def logicalRole (row : SourceRow) (direction : Direction) : UInt8 :=
  if direction = .receive then row.toRole else row.fromRole

def lanePrefix (view lane : UInt8) : Nat := view.toNat * 256 + lane.toNat

def prefixWord (view lane : UInt8) : UInt32 :=
  (view.toUInt32 <<< 8) ||| lane.toUInt32

def compositeWord (view lane : UInt8) (step : UInt16) : UInt32 :=
  ((view.toUInt32 <<< 24) ||| (lane.toUInt32 <<< 16)) ||| step.toUInt32

private theorem shifted_or_is_packing (high low bits : Nat) (small : low < 2 ^ bits) :
    (high <<< bits) ||| low = high * 2 ^ bits + low := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]

private theorem prefix_word_exact (view lane : UInt8) :
    (prefixWord view lane).toNat = lanePrefix view lane := by
  have viewBound : view.toNat < 256 := view.toNat_lt_size
  have laneBound : lane.toNat < 256 := lane.toNat_lt_size
  have shifted : view.toNat <<< 8 < 4294967296 := by
    rw [Nat.shiftLeft_eq]
    change view.toNat * 256 < 4294967296
    omega
  simp only [prefixWord, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  rw [Nat.mod_eq_of_lt shifted, shifted_or_is_packing _ _ 8 laneBound]
  rfl

theorem fixed_width_key_has_the_exact_three_disjoint_fields
    (view lane : UInt8) (step : UInt16) :
    (compositeWord view lane step).toNat = lanePrefix view lane * 65536 + step.toNat ∧
      lanePrefix view lane < 65536 := by
  have viewBound : view.toNat < 256 := view.toNat_lt_size
  have laneBound : lane.toNat < 256 := lane.toNat_lt_size
  have stepBound : step.toNat < 65536 := step.toNat_lt_size
  have prefixBound : lanePrefix view lane < 65536 := by unfold lanePrefix; omega
  have rearrange : compositeWord view lane step =
      (prefixWord view lane <<< 16) ||| step.toUInt32 := by
    unfold compositeWord prefixWord
    rw [UInt32.shiftLeft_or]
    have shift := UInt32.shiftLeft_add_of_toNat_lt
      (a := view.toUInt32) (b := 8) (c := 16) (by decide)
    simpa only [UInt32.reduceAdd] using congrArg
      (fun word => (word ||| (lane.toUInt32 <<< 16)) ||| step.toUInt32) shift
  have shifted : lanePrefix view lane <<< 16 < 4294967296 := by
    rw [Nat.shiftLeft_eq]
    change lanePrefix view lane * 65536 < 4294967296
    omega
  refine ⟨?_, prefixBound⟩
  rw [rearrange]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.reduceToNat,
    Nat.reduceMod, Nat.reducePow, UInt16.toNat_toUInt32, prefix_word_exact]
  rw [Nat.mod_eq_of_lt shifted, shifted_or_is_packing _ _ 16 stepBound]

/-- The untouched actor-mask scan determines `required`. The relevant checker
compares every required facet, consumes exactly count rows, and writes keys.
Arbitrary required facets generalize all masks without assuming source effect
uniqueness, direction uniqueness, producer order or a route being present. -/
structure Image where
  countWord : UInt16
  sourceCount : Nat
  requiredCount : Nat
  residentCount : Nat
  laneCount : Nat
  indexByteCount : Nat
  source : Nat → SourceRow
  required : Nat → Facet
  resident : Nat → ResidentRow
  index : Nat → UInt16
  hasRoutes : Bool

def count (image : Image) : Nat := image.countWord.toNat
def stepAt (image : Image) (slot : Nat) : Nat := (image.index slot).toNat

def scratchPrefix (image : Image) (step : Nat) : Nat :=
  let facet := image.required step
  let row := image.source facet.effect
  lanePrefix (logicalRole row facet.direction) row.lane

def runtimePrefix (image : Image) (step : Nat) : Nat :=
  let resident := image.resident step
  lanePrefix (logicalRole (image.source resident.effect.toNat)
    (runtimeDirection resident.flags)) resident.lane

def prefixAt (image : Image) (slot : Nat) : Nat :=
  runtimePrefix image (stepAt image slot)

def keyAt (image : Image) (slot : Nat) : Nat :=
  prefixAt image slot * 65536 + stepAt image slot

def scratchKeyAt (image : Image) (slot : Nat) : Nat :=
  scratchPrefix image (stepAt image slot) * 65536 + stepAt image slot

def fieldCheck (image : Image) (step : Nat) : Bool :=
  let facet := image.required step
  let row := image.resident step
  decide (facet.effect < image.sourceCount) &&
    (decide (row.effect.toNat = facet.effect) &&
      (decide (rawDirection row.flags = some facet.direction) &&
        decide (row.lane = (image.source facet.effect).lane)))

/-- The previous key at slot>0 is the key assigned by the previous iteration.
Both comparisons run before the Rust `!has_routes` continue. -/
def indexCheck (image : Image) (slot : Nat) : Bool :=
  decide (stepAt image slot < count image) &&
    (if slot = 0 then true
      else decide (scratchKeyAt image (slot - 1) < scratchKeyAt image slot))

def acceptedImage (image : Image) (remainingChecks : Bool) : Bool :=
  decide (image.requiredCount = count image ∧
    image.residentCount = count image ∧ image.laneCount = count image ∧
    count image * 2 ≤ image.indexByteCount) &&
    ((List.range (count image)).all (fieldCheck image) &&
      ((List.range (count image)).all (indexCheck image) && remainingChecks))

private theorem all_checked_at (n : Nat) (test : Nat → Bool)
    (checked : (List.range n).all test = true) (i : Nat) (inside : i < n) :
    test i = true := by
  exact (List.all_eq_true.mp checked) i (List.mem_range.mpr inside)

private theorem checked_fields_bind_runtime_key (image : Image) (step : Nat)
    (checked : fieldCheck image step = true) :
    runtimePrefix image step = scratchPrefix image step := by
  have parts := Bool.and_eq_true_iff.mp checked
  have rest := Bool.and_eq_true_iff.mp parts.2
  have last := Bool.and_eq_true_iff.mp rest.2
  have effect : (image.resident step).effect.toNat = (image.required step).effect :=
    of_decide_eq_true rest.1
  have direction := decoded_direction_matches_runtime (image.resident step).flags
    (image.required step).direction (of_decide_eq_true last.1)
  have lane : (image.resident step).lane =
      (image.source (image.required step).effect).lane := of_decide_eq_true last.2
  simp only [runtimePrefix, scratchPrefix, effect, direction, lane]

structure CheckedIndex (image : Image) : Prop where
  bounded : ∀ slot, slot < count image → stepAt image slot < count image
  adjacent : ∀ slot, slot + 1 < count image → keyAt image slot < keyAt image (slot + 1)

theorem complete_constructor_checks_bind_the_runtime_index_even_without_routes
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) :
    CheckedIndex image ∧ remainingChecks = true ∧ count image < 65536 := by
  have parts := Bool.and_eq_true_iff.mp accepted
  have fields := Bool.and_eq_true_iff.mp parts.2
  have indexes := Bool.and_eq_true_iff.mp fields.2
  have fieldAt := all_checked_at (count image) (fieldCheck image) fields.1
  have indexAt := all_checked_at (count image) (indexCheck image) indexes.1
  have bounded : ∀ slot, slot < count image → stepAt image slot < count image := by
    intro slot inside
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (indexAt slot inside)).1
  have keys : ∀ slot, slot < count image → keyAt image slot = scratchKeyAt image slot := by
    intro slot inside
    have same := checked_fields_bind_runtime_key image (stepAt image slot)
      (fieldAt _ (bounded slot inside))
    simp only [keyAt, prefixAt, scratchKeyAt, same]
  refine ⟨⟨bounded, ?_⟩, indexes.2, image.countWord.toNat_lt_size⟩
  intro slot inside
  have checked := (Bool.and_eq_true_iff.mp (indexAt (slot + 1) inside)).2
  have adjacent : scratchKeyAt image slot < scratchKeyAt image (slot + 1) := by
    have nonzero : slot + 1 ≠ 0 := by omega
    have comparison : decide (scratchKeyAt image slot < scratchKeyAt image (slot + 1)) = true := by
      simpa only [nonzero, ↓reduceIte, Nat.add_sub_cancel] using checked
    exact of_decide_eq_true comparison
  rw [keys slot (by omega), keys (slot + 1) inside]
  exact adjacent

private theorem composite_ordered (image : Image) (checked : CheckedIndex image) :
    ∀ i j, i ≤ j → j < count image → keyAt image i ≤ keyAt image j := by
  intro i j
  induction j generalizing i with
  | zero =>
      intro before inside
      have same : i = 0 := by omega
      subst i
      exact Nat.le_refl _
  | succ j ih =>
      intro before inside
      by_cases earlier : i ≤ j
      · exact Nat.le_trans (ih i earlier (by omega))
          (Nat.le_of_lt (checked.adjacent j inside))
      · have same : i = j + 1 := by omega
        subst i
        exact Nat.le_refl _

private theorem prefix_ordered (image : Image) (checked : CheckedIndex image) :
    ∀ i j, i ≤ j → j < count image → prefixAt image i ≤ prefixAt image j := by
  intro i j before inside
  have keys := composite_ordered image checked i j before inside
  have left : stepAt image i < 65536 := (image.index i).toNat_lt_size
  have right : stepAt image j < 65536 := (image.index j).toNat_lt_size
  unfold keyAt at keys
  omega

/- The following lower, Ordered, lower_partition and lower_exact are the
existing OperationIndex/Lookup proof bodies, with only helper visibility
changed. The arithmetic packing lemma below is the existing SelectorWindow
lemma. They are rechecked as part of this module, not assumed as axioms. -/
def lower (key : Nat → Nat) (query lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if key mid < query then lower key query (mid + 1) hi fuel
        else lower key query lo mid fuel
      else lo

def Ordered (key : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → key i ≤ key j

private theorem lower_partition (key : Nat → Nat) (n query fuel : Nat)
    (ordered : Ordered key n) (lo hi : Nat)
    (bounds : lo ≤ hi ∧ hi ≤ n) (room : hi - lo < fuel)
    (prior : ∀ i, i < lo → key i < query)
    (suffix : ∀ i, hi ≤ i → i < n → query ≤ key i) :
    let result := lower key query lo hi fuel
    lo ≤ result ∧ result ≤ hi ∧
      ∀ i, i < n → (key i < query ↔ i < result) := by
  induction fuel generalizing lo hi with
  | zero =>
      have impossible : False := by omega
      exact False.elim impossible
  | succ fuel ih =>
      rcases Nat.lt_or_ge lo hi with active | inactive
      · let mid := lo + (hi - lo) / 2
        have middle : lo ≤ mid ∧ mid < hi := by constructor <;> (dsimp [mid]; omega)
        rcases Nat.lt_or_ge (key mid) query with right | left
        · have nextPrefix : ∀ i, i < mid + 1 → key i < query := by
            intro i h
            have hle : key i ≤ key mid := ordered i mid (by omega) (by omega)
            omega
          have result := ih (mid + 1) hi (by constructor <;> omega)
            (by omega) nextPrefix suffix
          dsimp only [mid] at result
          simp only [lower, active, mid, right, ↓reduceIte]
          exact ⟨by omega, result.2⟩
        · have right : ¬key mid < query := by omega
          have nextSuffix : ∀ i, mid ≤ i → i < n → query ≤ key i := by
            intro i h hin
            have hle := ordered mid i h hin
            omega
          have result := ih lo mid (by constructor <;> omega) (by omega) prior nextSuffix
          dsimp only [mid] at result
          simp only [lower, active, mid, right, ↓reduceIte]
          exact ⟨result.1, by omega, result.2.2⟩
      · have active : ¬lo < hi := by omega
        simp only [lower, active, ↓reduceIte]
        refine ⟨by omega, by omega, ?_⟩
        intro i hin
        constructor
        · intro h
          rcases Nat.lt_or_ge i lo with before | outside
          · exact before
          · have hs := suffix i (by omega) hin
            omega
        · exact prior i

private theorem lower_exact (key : Nat → Nat) (n query : Nat) (ordered : Ordered key n) :
    lower key query 0 n (n + 1) ≤ n ∧
      ∀ i, i < n → (key i < query ↔ i < lower key query 0 n (n + 1)) := by
  have result := lower_partition key n query (n + 1) ordered 0 n
    (by constructor <;> omega) (by omega) (by intro i h; omega) (by intro i h hn; omega)
  exact result.2

def indexKey (width key source : Nat) : Nat := key * width + source

private theorem packed_lt_iff (width key source wanted floor : Nat)
    (sourceBound : source < width) (floorBound : floor ≤ width) :
    indexKey width key source < indexKey width wanted floor ↔
      key < wanted ∨ key = wanted ∧ source < floor := by
  unfold indexKey
  constructor
  · intro small
    by_cases lower : key < wanted
    · exact Or.inl lower
    · by_cases same : key = wanted
      · subst key
        exact Or.inr ⟨rfl, by omega⟩
      · have upper : wanted + 1 ≤ key := by omega
        have adjacent := Nat.mul_le_mul_right width upper
        rw [Nat.add_mul, Nat.one_mul] at adjacent
        omega
  · rintro (lower | ⟨same, before⟩)
    · have upper : key + 1 ≤ wanted := by omega
      have adjacent := Nat.mul_le_mul_right width upper
      rw [Nat.add_mul, Nat.one_mul] at adjacent
      omega
    · subst key
      omega

private theorem query_word_exact (view lane : UInt8) (start : Nat) (bounded : start < 65536) :
    (((prefixWord view lane) <<< 16) ||| UInt32.ofNat start).toNat =
      lanePrefix view lane * 65536 + start := by
  have prefixBound : lanePrefix view lane < 65536 := by
    have v : view.toNat < 256 := view.toNat_lt_size
    have l : lane.toNat < 256 := lane.toNat_lt_size
    unfold lanePrefix
    omega
  have shifted : lanePrefix view lane <<< 16 < 4294967296 := by
    rw [Nat.shiftLeft_eq]
    change lanePrefix view lane * 65536 < 4294967296
    omega
  have castExact : (UInt32.ofNat start).toNat = start :=
    UInt32.toNat_ofNat_of_lt' (by change start < 4294967296; omega)
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.reduceToNat,
    Nat.reduceMod, Nat.reducePow, prefix_word_exact, castExact]
  rw [Nat.mod_eq_of_lt shifted, shifted_or_is_packing _ _ 16 bounded]

private theorem upper_comparison_reads_the_exact_prefix
    (view lane : UInt8) (step : UInt16) :
    (compositeWord view lane step >>> 16).toNat = lanePrefix view lane := by
  have exactKey := (fixed_width_key_has_the_exact_three_disjoint_fields view lane step).1
  have bound : step.toNat < 65536 := step.toNat_lt_size
  simp only [UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, exactKey]
  omega

def firstSlot (image : Image) (wanted : Nat) : Nat :=
  lower (keyAt image) (wanted * 65536) 0 (count image) (count image + 1)

/-- Exact Rust upper loop: compare decoded lanePrefix <= wanted. Nat's successor
in the equivalence lemma is proof notation; Rust never increments the u32 key. -/
def upper (keys : Nat → Nat) (wanted lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if keys mid ≤ wanted then upper keys wanted (mid + 1) hi fuel
        else upper keys wanted lo mid fuel
      else lo

private theorem upper_is_lower_successor (keys : Nat → Nat) (wanted fuel : Nat) :
    ∀ lo hi, upper keys wanted lo hi fuel = lower keys (wanted + 1) lo hi fuel := by
  induction fuel with
  | zero => intro lo hi; rfl
  | succ fuel ih =>
      intro lo hi
      simp only [upper, lower, Nat.lt_succ_iff]
      split
      · split <;> exact ih _ _
      · rfl

def stopSlot (image : Image) (wanted : Nat) : Nat :=
  upper (prefixAt image) wanted (firstSlot image wanted) (count image) (count image + 1)

def slotRange (image : Image) (wanted : Nat) : Nat × Nat :=
  (firstSlot image wanted, stopSlot image wanted)

private theorem first_partition (image : Image) (checked : CheckedIndex image) (wanted : Nat) :
    firstSlot image wanted ≤ count image ∧
      ∀ slot, slot < count image →
        (prefixAt image slot < wanted ↔ slot < firstSlot image wanted) := by
  have located := lower_exact (keyAt image) (count image) (wanted * 65536)
    (composite_ordered image checked)
  refine ⟨located.1, ?_⟩
  intro slot inside
  have packed := packed_lt_iff 65536 (prefixAt image slot) (stepAt image slot) wanted 0
    (image.index slot).toNat_lt_size (by omega)
  have same : keyAt image slot < wanted * 65536 ↔ prefixAt image slot < wanted := by
    simpa only [indexKey, keyAt, Nat.add_zero, Nat.not_lt_zero, and_false, or_false] using packed
  exact same.symm.trans (located.2 slot inside)

structure Window (image : Image) (wanted first stop : Nat) : Prop where
  ordered : first ≤ stop
  bounded : stop ≤ count image
  before : ∀ slot, slot < first → prefixAt image slot < wanted
  inside : ∀ slot, slot < count image →
    (first ≤ slot ∧ slot < stop ↔ prefixAt image slot = wanted)
  after : ∀ slot, stop ≤ slot → slot < count image → wanted < prefixAt image slot

private theorem checked_window (image : Image) (checked : CheckedIndex image) (wanted : Nat) :
    Window image wanted (firstSlot image wanted) (stopSlot image wanted) := by
  have first := first_partition image checked wanted
  have last := lower_partition (prefixAt image) (count image) (wanted + 1)
    (count image + 1) (prefix_ordered image checked) (firstSlot image wanted) (count image)
    ⟨first.1, Nat.le_refl _⟩ (by omega)
    (by
      intro slot before
      have prefixBefore := (first.2 slot (by omega)).mpr before
      omega)
    (by intro slot outside inside; omega)
  have stopExact := upper_is_lower_successor (prefixAt image) wanted (count image + 1)
    (firstSlot image wanted) (count image)
  change stopSlot image wanted = _ at stopExact
  rw [← stopExact] at last
  refine ⟨last.1, last.2.1, ?_, ?_, ?_⟩
  · intro slot before
    exact (first.2 slot (by omega)).mpr before
  · intro slot inside
    have lowerPart := first.2 slot inside
    have upperPart := last.2.2 slot inside
    constructor
    · rintro ⟨lo, hi⟩
      have le := upperPart.mpr hi
      have ge : wanted ≤ prefixAt image slot :=
        Nat.le_of_not_gt (fun small => Nat.not_lt_of_ge lo (lowerPart.mp small))
      omega
    · intro same
      have lo : firstSlot image wanted ≤ slot :=
        Nat.le_of_not_gt (fun before => by
          have less := lowerPart.mpr before
          rw [same] at less
          exact Nat.lt_irrefl _ less)
      have hi := upperPart.mp (by omega)
      exact ⟨lo, hi⟩
  · intro slot after inside
    have lowerPart := last.2.2 slot inside
    have beyond : ¬prefixAt image slot < wanted + 1 :=
      fun less => Nat.not_lt_of_ge after (lowerPart.mp less)
    omega

theorem complete_constructor_gives_the_exact_lazy_prefix_interval
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (view lane : UInt8) :
    Window image (lanePrefix view lane) (firstSlot image (lanePrefix view lane))
      (stopSlot image (lanePrefix view lane)) := by
  exact checked_window image
    (complete_constructor_checks_bind_the_runtime_index_even_without_routes
      image remainingChecks accepted).1 (lanePrefix view lane)

/- The existing ResidentRollEndReuse half-open partition proof, generalized
only to a nonzero first slot. The loop, midpoint and termination measure are
unchanged. This lets the actual step-only comparator be used inside the window
without claiming step order across different view/lane prefixes. -/
private theorem lower_recovers_window_partition
    (keys : Nat → Nat) (query first stop rank fuel : Nat)
    (partition : ∀ index, first ≤ index → index < stop →
      (keys index < query ↔ index < rank)) :
    ∀ low high, first ≤ low → low ≤ rank → rank ≤ high → high ≤ stop → high - low < fuel →
      lower keys query low high fuel = rank := by
  induction fuel with
  | zero => intro low high firstLow below above limit room; omega
  | succ fuel ih =>
      intro low high firstLow below above limit room
      by_cases active : low < high
      · let middle := low + (high - low) / 2
        have middleBounds : low ≤ middle ∧ middle < high := by
          dsimp only [middle]
          constructor <;> omega
        have located := partition middle (by omega) (by omega)
        change (if low < high then
          let middle := low + (high - low) / 2
          if keys middle < query then lower keys query (middle + 1) high fuel
          else lower keys query low middle fuel
          else low) = rank
        rw [if_pos active]
        change (if keys middle < query then lower keys query (middle + 1) high fuel
          else lower keys query low middle fuel) = rank
        by_cases before : keys middle < query
        · rw [if_pos before]
          have rankAfter := located.mp before
          clear located
          exact ih (middle + 1) high (by omega) (by omega) above limit (by omega)
        · rw [if_neg before]
          have rankBefore : rank ≤ middle :=
            Nat.le_of_not_gt (fun inside => before (located.mpr inside))
          clear located
          exact ih low middle firstLow below rankBefore (by omega) (by omega)
      · simp only [lower, if_neg active]
        omega

def oldLower (image : Image) (wanted start low : Nat) : Nat :=
  lower (keyAt image) (wanted * 65536 + start) low (count image) (count image + 1)

def newLower (image : Image) (start low stop : Nat) : Nat :=
  lower (stepAt image) start low stop (count image + 1)

private theorem initial_rank_in_window (image : Image) (checked : CheckedIndex image)
    (wanted start : Nat) (small : start < count image) :
    firstSlot image wanted ≤ oldLower image wanted start 0 ∧
      oldLower image wanted start 0 ≤ stopSlot image wanted := by
  have rank := lower_exact (keyAt image) (count image) (wanted * 65536 + start)
    (composite_ordered image checked)
  change oldLower image wanted start 0 ≤ count image ∧ _ at rank
  have window := checked_window image checked wanted
  have windowBound := window.bounded
  have windowOrder := window.ordered
  have countBound : count image < 65536 := image.countWord.toNat_lt_size
  constructor
  · apply Nat.le_of_not_gt
    intro before
    have prefixBefore := window.before _ before
    have wordBound : stepAt image (oldLower image wanted start 0) < 65536 :=
      (image.index (oldLower image wanted start 0)).toNat_lt_size
    have keyBefore : keyAt image (oldLower image wanted start 0) < wanted * 65536 + start := by
      unfold keyAt
      omega
    have impossible := (rank.2 _ (by omega)).mp keyBefore
    exact Nat.lt_irrefl _ impossible
  · apply Nat.le_of_not_gt
    intro after
    have prefixAfter := window.after (stopSlot image wanted) (Nat.le_refl _) (by omega)
    have keyBefore := (rank.2 _ (by omega)).mpr after
    unfold keyAt at keyBefore
    omega

private theorem old_lower_is_clipped_rank (image : Image) (checked : CheckedIndex image)
    (wanted start low : Nat) (lowBound : low ≤ count image) :
    oldLower image wanted start low = max low (oldLower image wanted start 0) := by
  have rank := lower_exact (keyAt image) (count image) (wanted * 65536 + start)
    (composite_ordered image checked)
  change oldLower image wanted start 0 ≤ count image ∧ _ at rank
  apply lower_recovers_window_partition (keyAt image) (wanted * 65536 + start)
    low (count image) (max low (oldLower image wanted start 0)) (count image + 1)
  · intro slot above inside
    have exactRank := rank.2 slot inside
    constructor
    · intro before
      have less := exactRank.mp before
      exact Nat.lt_of_lt_of_le less (Nat.le_max_right _ _)
    · intro before
      have less : slot < oldLower image wanted start 0 := by omega
      exact exactRank.mpr less
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _
  · exact Nat.max_le.mpr ⟨lowBound, rank.1⟩
  · exact Nat.le_refl _
  · omega

private theorem new_lower_is_clipped_rank (image : Image) (checked : CheckedIndex image)
    (wanted start low : Nat) (small : start < count image)
    (lowFirst : firstSlot image wanted ≤ low) (lowStop : low ≤ stopSlot image wanted) :
    newLower image start low (stopSlot image wanted) =
      max low (oldLower image wanted start 0) := by
  have rank := lower_exact (keyAt image) (count image) (wanted * 65536 + start)
    (composite_ordered image checked)
  change oldLower image wanted start 0 ≤ count image ∧ _ at rank
  have ranks := initial_rank_in_window image checked wanted start small
  have window := checked_window image checked wanted
  have windowBound := window.bounded
  have windowOrder := window.ordered
  apply lower_recovers_window_partition (stepAt image) start low (stopSlot image wanted)
    (max low (oldLower image wanted start 0)) (count image + 1)
  · intro slot above inside
    have exactPrefix := (window.inside slot (by omega)).mp ⟨by omega, inside⟩
    have exactRank := rank.2 slot (by omega)
    have same : keyAt image slot < wanted * 65536 + start ↔ stepAt image slot < start := by
      simp only [keyAt, exactPrefix, Nat.add_lt_add_iff_left]
    constructor
    · intro before
      have less := exactRank.mp (same.mpr before)
      exact Nat.lt_of_lt_of_le less (Nat.le_max_right _ _)
    · intro before
      have less : slot < oldLower image wanted start 0 := by omega
      exact same.mp (exactRank.mpr less)
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _
  · exact Nat.max_le.mpr ⟨lowStop, ranks.2⟩
  · exact Nat.le_refl _
  · omega

private theorem initial_lower_equal (image : Image) (checked : CheckedIndex image)
    (wanted start : Nat) (small : start < count image) :
    oldLower image wanted start 0 =
      newLower image start (firstSlot image wanted) (stopSlot image wanted) := by
  rw [new_lower_is_clipped_rank image checked wanted start (firstSlot image wanted) small
    (Nat.le_refl _) (checked_window image checked wanted).ordered]
  exact (Nat.max_eq_right (initial_rank_in_window image checked wanted start small).1).symm

private theorem suffix_lower_equal (image : Image) (checked : CheckedIndex image)
    (wanted start low : Nat) (small : start < count image)
    (lo : firstSlot image wanted ≤ low) (hi : low ≤ stopSlot image wanted) :
    oldLower image wanted start low = newLower image start low (stopSlot image wanted) := by
  rw [old_lower_is_clipped_rank image checked _ _ _
    (Nat.le_trans hi (checked_window image checked _).bounded),
    new_lower_is_clipped_rank image checked _ _ _ small lo hi]

theorem every_reachable_suffix_search_reuses_the_exact_local_step_bound
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (view lane : UInt8) (start low : Nat) (small : start < count image)
    (lo : firstSlot image (lanePrefix view lane) ≤ low)
    (hi : low ≤ stopSlot image (lanePrefix view lane)) :
    oldLower image (lanePrefix view lane) start low =
      newLower image start low (stopSlot image (lanePrefix view lane)) := by
  exact suffix_lower_equal image
    (complete_constructor_checks_bind_the_runtime_index_even_without_routes
      image remainingChecks accepted).1 _ _ _ small lo hi

inductive Decision where
  | stop
  | continueAt (start : Nat)
  deriving DecidableEq, Repr

abbrev Inspector (State Trace : Type) := Nat → Action State Trace Decision

/-- Fuel is a proof termination device. The count+1 budget is justified below
by the strictly advancing local index slot, independently of callback state. -/
def oldWalk {State Trace : Type} (image : Image) (wanted : Nat)
    (inspect : Inspector State Trace) : Nat → Nat → Action State Trace (Option Nat)
  | 0, _ => pureRead (.error .invariant)
  | fuel + 1, slot =>
      if slot < count image then
        let step := stepAt image slot
        if prefixAt image slot = wanted then
          bindAction (inspect step) fun decision =>
            match decision with
            | .stop => pureRead (.ok (some step))
            | .continueAt start =>
                if start = step + 1 then oldWalk image wanted inspect fuel (slot + 1)
                else if start ≤ step then pureRead (.error .invariant)
                else if start ≥ count image then pureRead (.ok none)
                else oldWalk image wanted inspect fuel (oldLower image wanted start (slot + 1))
        else pureRead (.ok none)
      else pureRead (.ok none)

def newWalk {State Trace : Type} (image : Image) (stop : Nat)
    (inspect : Inspector State Trace) : Nat → Nat → Action State Trace (Option Nat)
  | 0, _ => pureRead (.error .invariant)
  | fuel + 1, slot =>
      if slot < stop then
        let step := stepAt image slot
        bindAction (inspect step) fun decision =>
          match decision with
          | .stop => pureRead (.ok (some step))
          | .continueAt start =>
              if start = step + 1 then newWalk image stop inspect fuel (slot + 1)
              else if start ≤ step then pureRead (.error .invariant)
              else if start ≥ count image then pureRead (.ok none)
              else newWalk image stop inspect fuel (newLower image start (slot + 1) stop)
      else pureRead (.ok none)

private theorem walk_preserves_state_trace_and_fault
    {State Trace : Type} (image : Image) (checked : CheckedIndex image) (wanted : Nat)
    (inspect : Inspector State Trace) (fuel slot : Nat)
    (lo : firstSlot image wanted ≤ slot) (hi : slot ≤ stopSlot image wanted) :
    oldWalk image wanted inspect fuel slot =
      newWalk image (stopSlot image wanted) inspect fuel slot := by
  have window := checked_window image checked wanted
  have windowBound := window.bounded
  have windowOrder := window.ordered
  induction fuel generalizing slot with
  | zero => rfl
  | succ fuel ih =>
      by_cases active : slot < stopSlot image wanted
      · have inCount : slot < count image := by omega
        have samePrefix := (window.inside slot inCount).mp ⟨lo, active⟩
        simp only [oldWalk, newWalk, if_pos inCount, if_pos active, if_pos samePrefix]
        apply congrArg (bindAction (inspect (stepAt image slot)))
        funext decision
        cases decision with
        | stop => rfl
        | continueAt start =>
            by_cases consecutive : start = stepAt image slot + 1
            · simp only [if_pos consecutive]
              exact ih (slot + 1) (by omega) (by omega)
            · simp only [if_neg consecutive]
              by_cases invalid : start ≤ stepAt image slot
              · simp only [if_pos invalid]
              · simp only [if_neg invalid]
                by_cases outside : start ≥ count image
                · simp only [if_pos outside]
                · simp only [if_neg outside]
                  have small : start < count image := by omega
                  have lowerSame := suffix_lower_equal image checked wanted start (slot + 1)
                    small (by omega) (by omega)
                  have rank := initial_rank_in_window image checked wanted start small
                  have newRank := new_lower_is_clipped_rank image checked wanted start (slot + 1)
                    small (by omega) (by omega)
                  rw [lowerSame]
                  apply ih
                  · rw [newRank]; omega
                  · rw [newRank]; omega
      · by_cases inCount : slot < count image
        · have after := window.after slot (by omega) inCount
          have other : prefixAt image slot ≠ wanted := by omega
          simp only [oldWalk, newWalk, if_pos inCount, if_neg other, if_neg active]
        · simp only [oldWalk, newWalk, if_neg inCount, if_neg active]

/-- Every possible recursive branch advances its slot, including nonconsecutive
jumps. Invariant and out-of-count branches stop before another recursive call. -/
private theorem recursion_advances_within_the_same_window
    (image : Image) (checked : CheckedIndex image) (wanted slot start : Nat)
    (lo : firstSlot image wanted ≤ slot) (inside : slot < stopSlot image wanted)
    (small : start < count image) :
    slot < oldLower image wanted start (slot + 1) ∧
      oldLower image wanted start (slot + 1) ≤ stopSlot image wanted ∧
      slot < newLower image start (slot + 1) (stopSlot image wanted) ∧
      newLower image start (slot + 1) (stopSlot image wanted) ≤ stopSlot image wanted := by
  have window := checked_window image checked wanted
  have windowBound := window.bounded
  have windowOrder := window.ordered
  have ranks := initial_rank_in_window image checked wanted start small
  have oldRank := old_lower_is_clipped_rank image checked wanted start (slot + 1) (by omega)
  have newRank := new_lower_is_clipped_rank image checked wanted start (slot + 1)
    small (by omega) (by omega)
  rw [oldRank, newRank]
  have grows : slot < max (slot + 1) (oldLower image wanted start 0) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self slot) (Nat.le_max_left _ _)
  have stops : max (slot + 1) (oldLower image wanted start 0) ≤ stopSlot image wanted :=
    Nat.max_le.mpr ⟨by omega, ranks.2⟩
  exact ⟨grows, stops, grows, stops⟩

/-- Safety of the proof fuel for every branch, including arbitrary stateful
inspector choices. No future query ordering or selected callback purity enters. -/
def BudgetSafe (image : Image) (wanted : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | fuel + 1, slot =>
      slot < stopSlot image wanted →
        BudgetSafe image wanted fuel (slot + 1) ∧
          ∀ start, start < count image →
            BudgetSafe image wanted fuel (oldLower image wanted start (slot + 1)) ∧
            BudgetSafe image wanted fuel
              (newLower image start (slot + 1) (stopSlot image wanted))

private theorem sufficient_budget (image : Image) (checked : CheckedIndex image)
    (wanted fuel : Nat) : ∀ slot, firstSlot image wanted ≤ slot →
    slot ≤ stopSlot image wanted → stopSlot image wanted - slot < fuel →
    BudgetSafe image wanted fuel slot := by
  induction fuel with
  | zero =>
      intro slot lo hi room
      exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
      intro slot lo hi room active
      have consecutive : firstSlot image wanted ≤ slot + 1 ∧
          slot + 1 ≤ stopSlot image wanted ∧ stopSlot image wanted - (slot + 1) < fuel := by
        clear ih
        exact ⟨by omega, by omega, by omega⟩
      refine ⟨ih (slot + 1) consecutive.1 consecutive.2.1 consecutive.2.2, ?_⟩
      intro start small
      rcases recursion_advances_within_the_same_window image checked wanted slot start lo active small
        with ⟨oldGrows, oldStops, newGrows, newStops⟩
      have oldBounds : firstSlot image wanted ≤ oldLower image wanted start (slot + 1) ∧
          stopSlot image wanted - oldLower image wanted start (slot + 1) < fuel := by
        clear ih
        exact ⟨by omega, by omega⟩
      have newBounds : firstSlot image wanted ≤
          newLower image start (slot + 1) (stopSlot image wanted) ∧
          stopSlot image wanted - newLower image start (slot + 1) (stopSlot image wanted) < fuel := by
        clear ih
        exact ⟨by omega, by omega⟩
      exact ⟨ih _ oldBounds.1 oldStops oldBounds.2, ih _ newBounds.1 newStops newBounds.2⟩

def oldQuery {State Trace : Type} (image : Image) (wanted : Nat)
    (inspect : Inspector State Trace) (start : Nat) : Action State Trace (Option Nat) :=
  if start ≥ count image then pureRead (.ok none)
  else oldWalk image wanted inspect (count image + 1) (oldLower image wanted start 0)

def rangeQuery {State Trace : Type} (image : Image) (bounds : Nat × Nat)
    (inspect : Inspector State Trace) (start : Nat) : Action State Trace (Option Nat) :=
  newWalk image bounds.2 inspect (count image + 1)
    (newLower image start bounds.1 bounds.2)

private theorem active_query_equal {State Trace : Type} (image : Image)
    (checked : CheckedIndex image) (wanted start : Nat) (small : start < count image)
    (inspect : Inspector State Trace) :
    oldQuery image wanted inspect start = rangeQuery image (slotRange image wanted) inspect start := by
  have ranks := initial_rank_in_window image checked wanted start small
  have same := walk_preserves_state_trace_and_fault image checked wanted inspect
    (count image + 1) (oldLower image wanted start 0) ranks.1 ranks.2
  simp only [oldQuery, if_neg (show ¬start ≥ count image by omega)]
  rw [same]
  rw [initial_lower_equal image checked wanted start small]
  rfl

theorem each_query_preserves_arbitrary_inspector_state_trace_and_failure
    {State Trace : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (view lane : UInt8) (inspect : Inspector State Trace) (start : Nat) :
    oldQuery image (lanePrefix view lane) inspect start =
      (if start ≥ count image then pureRead (.ok none)
       else rangeQuery image (slotRange image (lanePrefix view lane)) inspect start) := by
  have checked := (complete_constructor_checks_bind_the_runtime_index_even_without_routes
    image remainingChecks accepted).1
  by_cases outside : start ≥ count image
  · simp only [oldQuery, if_pos outside]
  · rw [if_neg outside]
    exact active_query_equal image checked _ start (by omega) inspect

theorem count_budget_covers_every_possible_recursive_inspection
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (view lane : UInt8) (start : Nat) (small : start < count image) :
    BudgetSafe image (lanePrefix view lane) (count image + 1)
      (oldLower image (lanePrefix view lane) start 0) := by
  have checked := (complete_constructor_checks_bind_the_runtime_index_even_without_routes
    image remainingChecks accepted).1
  have ranks := initial_rank_in_window image checked (lanePrefix view lane) start small
  have window := checked_window image checked (lanePrefix view lane)
  have windowBound := window.bounded
  exact sufficient_budget image checked _ _ _ ranks.1 ranks.2 (by omega)

abbrev Cache := Option (Nat × Nat)

def CacheValid (image : Image) (wanted : Nat) (cache : Cache) : Prop :=
  match cache with
  | none => True
  | some bounds => bounds = slotRange image wanted

/-- Only immutable bounds are retained. The original out-of-count guard runs
before get-or-insert, and the stateful inspector is evaluated on every query. -/
def cachedQuery {State Trace : Type} (image : Image) (wanted : Nat)
    (inspect : Inspector State Trace) (start : Nat) (cache : Cache) :
    Action State Trace (Option Nat) × Cache :=
  if start ≥ count image then (pureRead (.ok none), cache)
  else
    let bounds := cache.getD (slotRange image wanted)
    (rangeQuery image bounds inspect start, some bounds)

private theorem cached_query_same_and_valid {State Trace : Type} (image : Image)
    (checked : CheckedIndex image) (wanted start : Nat) (inspect : Inspector State Trace)
    (cache : Cache) (valid : CacheValid image wanted cache) :
    (cachedQuery image wanted inspect start cache).1 = oldQuery image wanted inspect start ∧
      CacheValid image wanted (cachedQuery image wanted inspect start cache).2 := by
  by_cases outside : start ≥ count image
  · simp only [cachedQuery, oldQuery, if_pos outside, true_and]
    exact valid
  · have small : start < count image := by omega
    have exactQuery := (active_query_equal image checked wanted start small inspect).symm
    cases cache with
    | none => simpa only [cachedQuery, if_neg outside, Option.getD_none, CacheValid] using
        And.intro exactQuery (rfl : slotRange image wanted = slotRange image wanted)
    | some bounds =>
        have same : bounds = slotRange image wanted := valid
        subst bounds
        simpa only [cachedQuery, if_neg outside, Option.getD_some, CacheValid] using
          And.intro exactQuery (rfl : slotRange image wanted = slotRange image wanted)

def cachedAction {State Trace : Type} (image : Image) (wanted : Nat)
    (inspect : Inspector State Trace) (start : Nat) : Action (State × Cache) Trace (Option Nat) :=
  fun (state, cache) =>
    let (query, afterCache) := cachedQuery image wanted inspect start cache
    let (result, after, trace) := query state
    (result, (after, afterCache), trace)

/-- Original actions are evaluated on the original state; the unobservable
borrowed range is simply carried across completion, eligibility and callbacks. -/
def liftAction {State Trace α : Type} (action : Action State Trace α) :
    Action (State × Cache) Trace α :=
  fun (state, cache) =>
    let (result, after, trace) := action state
    (result, (after, cache), trace)

def Simulates {State Trace α : Type} (image : Image) (wanted : Nat)
    (old : Action State Trace α) (new : Action (State × Cache) Trace α) : Prop :=
  ∀ state cache, CacheValid image wanted cache →
    let (oldResult, oldState, oldTrace) := old state
    let (newResult, (newState, newCache), newTrace) := new (state, cache)
    oldResult = newResult ∧ oldState = newState ∧ oldTrace = newTrace ∧
      CacheValid image wanted newCache

private theorem simulation_pure {State Trace α : Type} (image : Image) (wanted : Nat)
    (result : Result α) :
    Simulates (State := State) (Trace := Trace) image wanted (pureRead result) (pureRead result) := by
  intro state cache valid
  exact ⟨rfl, rfl, rfl, valid⟩

private theorem simulation_lift {State Trace α : Type} (image : Image) (wanted : Nat)
    (action : Action State Trace α) : Simulates image wanted action (liftAction action) := by
  intro state cache valid
  rcases output : action state with ⟨result, after, trace⟩
  simp only [liftAction, output, true_and]
  exact valid

private theorem simulation_bind {State Trace α β : Type} (image : Image) (wanted : Nat)
    (old : Action State Trace α) (new : Action (State × Cache) Trace α)
    (first : Simulates image wanted old new)
    (oldNext : α → Action State Trace β) (newNext : α → Action (State × Cache) Trace β)
    (next : ∀ value, Simulates image wanted (oldNext value) (newNext value)) :
    Simulates image wanted (bindAction old oldNext) (bindAction new newNext) := by
  intro state cache valid
  rcases oldOutput : old state with ⟨result, after, trace⟩
  rcases newOutput : new (state, cache) with ⟨newResult, ⟨newState, newCache⟩, newTrace⟩
  have firstFacts := first state cache valid
  simp only [oldOutput, newOutput] at firstFacts
  rcases firstFacts with ⟨sameResult, sameState, sameTrace, cacheValid⟩
  subst newResult
  subst newState
  subst newTrace
  cases result with
  | error error =>
      simp only [bindAction, oldOutput, newOutput, true_and]
      exact cacheValid
  | ok value =>
      rcases oldFinish : oldNext value after with ⟨finish, finishState, finishTrace⟩
      rcases newFinish : newNext value (after, newCache) with
        ⟨newFinishResult, ⟨newFinishState, newFinishCache⟩, newFinishTrace⟩
      have facts := next value after newCache cacheValid
      simp only [oldFinish, newFinish] at facts
      simp only [bindAction, oldOutput, newOutput, oldFinish, newFinish]
      exact ⟨facts.1, facts.2.1, congrArg (fun later => trace ++ later) facts.2.2.1,
        facts.2.2.2⟩

private theorem query_simulation {State Trace : Type} (image : Image)
    (checked : CheckedIndex image) (wanted start : Nat) (inspect : Inspector State Trace) :
    Simulates image wanted (oldQuery image wanted inspect start)
      (cachedAction image wanted inspect start) := by
  intro state cache valid
  have facts := cached_query_same_and_valid image checked wanted start inspect cache valid
  rcases output : (oldQuery image wanted inspect start) state with ⟨result, after, trace⟩
  simp only [cachedAction, facts.1, output, true_and]
  exact facts.2

theorem lazy_cache_keeps_early_return_and_every_repeated_query
    {State Trace : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (view lane : UInt8) (inspect : Inspector State Trace) (start : Nat) :
    Simulates image (lanePrefix view lane) (oldQuery image (lanePrefix view lane) inspect start)
      (cachedAction image (lanePrefix view lane) inspect start) ∧
      (start ≥ count image →
        (cachedQuery image (lanePrefix view lane) inspect start none).2 = none) ∧
      (start < count image →
        (cachedQuery image (lanePrefix view lane) inspect start none).2 =
          some (slotRange image (lanePrefix view lane))) := by
  have checked := (complete_constructor_checks_bind_the_runtime_index_even_without_routes
    image remainingChecks accepted).1
  refine ⟨query_simulation image checked _ start inspect, ?_, ?_⟩
  · intro outside
    simp only [cachedQuery, if_pos outside]
  · intro inside
    simp only [cachedQuery, if_neg (show ¬start ≥ count image by omega), Option.getD_none]

/-- The unchanged checked roll read: failure, a false minimum (none), or the
original local end (some start). Effects may repeat and starts may decrease. -/
abbrev Seed := Result (Option Nat)
abbrev NextResult := Option Nat × List Seed

def nextCandidate {State Trace : Type}
    (query : Nat → Action State Trace (Option Nat))
    (eligible : Nat → Action State Trace Bool) : List Seed → Action State Trace NextResult
  | [] => pureRead (.ok (none, []))
  | seed :: rest =>
      bindAction (pureRead seed) fun start =>
        match start with
        | none => nextCandidate query eligible rest
        | some start =>
            bindAction (query start) fun candidate =>
              match candidate with
              | none => nextCandidate query eligible rest
              | some step =>
                  bindAction (eligible step) fun keep =>
                    if keep then pureRead (.ok (some step, rest))
                    else nextCandidate query eligible rest

private theorem next_simulation {State Trace : Type} (image : Image)
    (checked : CheckedIndex image) (wanted : Nat) (inspect : Inspector State Trace)
    (eligible : Nat → Action State Trace Bool) (seeds : List Seed) :
    Simulates image wanted
      (nextCandidate (oldQuery image wanted inspect) eligible seeds)
      (nextCandidate (cachedAction image wanted inspect) (fun step => liftAction (eligible step))
        seeds) := by
  induction seeds with
  | nil => exact simulation_pure image wanted _
  | cons seed rest ih =>
      apply simulation_bind image wanted (pureRead seed) (pureRead seed)
        (simulation_pure image wanted seed)
      intro start
      cases start with
      | none => exact ih
      | some start =>
          apply simulation_bind image wanted _ _ (query_simulation image checked wanted start inspect)
          intro candidate
          cases candidate with
          | none => exact ih
          | some step =>
              apply simulation_bind image wanted _ _ (simulation_lift image wanted (eligible step))
              intro keep
              cases keep with
              | false => exact ih
              | true => exact simulation_pure image wanted _

theorem every_lazy_next_keeps_duplicate_candidates_callbacks_faults_and_unconsumed_slots
    {State Trace : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (view lane : UInt8) (inspect : Inspector State Trace)
    (eligible : Nat → Action State Trace Bool) (seeds : List Seed) :
    Simulates image (lanePrefix view lane)
      (nextCandidate (oldQuery image (lanePrefix view lane) inspect) eligible seeds)
      (nextCandidate (cachedAction image (lanePrefix view lane) inspect)
        (fun step => liftAction (eligible step)) seeds) := by
  exact next_simulation image
    (complete_constructor_checks_bind_the_runtime_index_even_without_routes
      image remainingChecks accepted).1 _ inspect eligible seeds

def observeFirst {State Trace : Type}
    (next : List Seed → Action State Trace NextResult) :
    Nat → List Seed → Action State Trace (List Nat × List Seed)
  | 0, seeds => pureRead (.ok ([], seeds))
  | take + 1, seeds =>
      bindAction (next seeds) fun (candidate, remaining) =>
        match candidate with
        | none => pureRead (.ok ([], remaining))
        | some step =>
            bindAction (observeFirst next take remaining) fun (later, finalSeeds) =>
              pureRead (.ok (step :: later, finalSeeds))

private theorem finite_observation_simulation {State Trace : Type}
    (image : Image) (wanted : Nat)
    (oldNext : List Seed → Action State Trace NextResult)
    (newNext : List Seed → Action (State × Cache) Trace NextResult)
    (same : ∀ seeds, Simulates image wanted (oldNext seeds) (newNext seeds))
    (take : Nat) : ∀ seeds,
    Simulates image wanted (observeFirst oldNext take seeds) (observeFirst newNext take seeds) := by
  induction take with
  | zero => intro seeds; exact simulation_pure image wanted _
  | succ take ih =>
      intro seeds
      apply simulation_bind image wanted _ _ (same seeds)
      rintro ⟨candidate, remaining⟩
      cases candidate with
      | none => exact simulation_pure image wanted _
      | some step =>
          apply simulation_bind image wanted _ _ (ih remaining)
          rintro ⟨later, finalSeeds⟩
          exact simulation_pure image wanted _

theorem every_finite_early_stop_preserves_order_state_trace_and_failure
    {State Trace : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (view lane : UInt8) (inspect : Inspector State Trace)
    (eligible : Nat → Action State Trace Bool) (take : Nat) (seeds : List Seed) :
    Simulates image (lanePrefix view lane)
      (observeFirst (nextCandidate (oldQuery image (lanePrefix view lane) inspect) eligible) take seeds)
      (observeFirst (nextCandidate (cachedAction image (lanePrefix view lane) inspect)
        (fun step => liftAction (eligible step))) take seeds) := by
  apply finite_observation_simulation image (lanePrefix view lane)
  intro pending
  exact every_lazy_next_keeps_duplicate_candidates_callbacks_faults_and_unconsumed_slots
    image remainingChecks accepted view lane inspect eligible pending

end Hibana.ViewLaneRangeReuse
