import Hibana.ResidentRollSlotReuse

set_option autoImplicit false
set_option maxRecDepth 4096

/-!
Candidate: only an adjacent actual strict receipt establishes check status.
The actor-event checker, prefix writes, retained-roll walk and binary search
are modeled below. No sorted effect list, source-scope uniqueness, producer
correctness, or resident-end equality is supplied as a premise.

Facet counts generalize the 0/1/2 operations selected by the unchanged actor
mask. Repetitions and zero counts are allowed. The actual local effect words
are separate inputs and must pass the complete per-row comparison. The source
bounds function and raw classified markers are immutable and shared by the
constructor and runtime; markers may be sparse, duplicate or unordered.
The remaining original checks may reject, and are never replaced by this model.
-/
namespace Hibana.ResidentRollEndReuse

open RoleScopeKey ResidentRollSlotReuse

/-- Each count is the number of required facets for one source event, in the
same increasing event order as validate_actor_events. -/
def localCount : List Nat → Nat
  | [] => 0
  | count :: rest => count + localCount rest

def emittedEffects : List Nat → List Nat
  | [] => []
  | count :: rest => List.replicate count 0 ++ (emittedEffects rest).map Nat.succ

/-- Exact source-event comparisons, including the final complete consumption. -/
def actorWordCheck : List Nat → List UInt16 → Bool
  | [], [] => true
  | event :: events, actual :: rest =>
      decide (event = actual.toNat) && actorWordCheck events rest
  | _, _ => false

def actorCheck (counts : List Nat) (words : List UInt16) : Bool :=
  actorWordCheck (emittedEffects counts) words

def sourcePrefix : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | count :: rest, boundary + 1 => count + sourcePrefix rest boundary

/-- The constructor writes index as u16 before visiting each source event. -/
def prefixWords (offset : Nat) : List Nat → List UInt16
  | [] => []
  | count :: rest => UInt16.ofNat offset :: prefixWords (offset + count) rest

def wordAt : List UInt16 → Nat → UInt16
  | [], _ => 0
  | word :: _, 0 => word
  | _ :: rest, index + 1 => wordAt rest index

def effectAt : List Nat → Nat → Nat
  | [], _ => 0
  | event :: _, 0 => event
  | _ :: rest, index + 1 => effectAt rest index

/-- The source>=source_len branch applies to every larger boundary, including
raw wire sentinels and holes; the query is not restricted to 0..source_len. -/
def constructorBound (counts : List Nat) (words : List UInt16) (source : Nat) : Nat :=
  if source < counts.length then (wordAt (prefixWords 0 counts) source).toNat
  else words.length

private theorem emitted_length (counts : List Nat) :
    (emittedEffects counts).length = localCount counts := by
  induction counts with
  | nil => rfl
  | cons count rest ih => simp only [emittedEffects, List.length_append,
      List.length_replicate, List.length_map, localCount, ih]

private theorem actor_word_check_recovers_every_effect
    (expected : List Nat) : ∀ words,
    actorWordCheck expected words = true → expected = words.map UInt16.toNat := by
  induction expected with
  | nil =>
      intro words checked
      cases words with
      | nil => rfl
      | cons word rest => simp [actorWordCheck] at checked
  | cons event events ih =>
      intro words checked
      cases words with
      | nil => simp [actorWordCheck] at checked
      | cons word rest =>
          have fields := Bool.and_eq_true_iff.mp checked
          have head : event = word.toNat := of_decide_eq_true fields.1
          have tail := ih rest fields.2
          simp only [List.map_cons, head, tail]

theorem complete_actor_check_derives_effects_and_local_count
    (counts : List Nat) (words : List UInt16) (checked : actorCheck counts words = true) :
    emittedEffects counts = words.map UInt16.toNat ∧ localCount counts = words.length := by
  have same := actor_word_check_recovers_every_effect (emittedEffects counts) words checked
  refine ⟨same, ?_⟩
  have sizes := congrArg List.length same
  simpa only [emitted_length, List.length_map] using sizes

private theorem prefix_le_count (counts : List Nat) (boundary : Nat) :
    sourcePrefix counts boundary ≤ localCount counts := by
  induction counts generalizing boundary with
  | nil => simp [sourcePrefix, localCount]
  | cons count rest ih =>
      cases boundary with
      | zero => simp [sourcePrefix, localCount]
      | succ boundary =>
          have bound := ih boundary
          simp only [sourcePrefix, localCount]
          omega

private theorem prefix_past_source (counts : List Nat) (boundary : Nat)
    (past : counts.length ≤ boundary) : sourcePrefix counts boundary = localCount counts := by
  induction counts generalizing boundary with
  | nil => rfl
  | cons count rest ih =>
      cases boundary with
      | zero => simp at past
      | succ boundary =>
          have smaller : rest.length ≤ boundary := by simpa using past
          simp only [sourcePrefix, localCount, ih boundary smaller]

private theorem actual_prefix_write (counts : List Nat) : ∀ offset boundary,
    boundary < counts.length →
    wordAt (prefixWords offset counts) boundary =
      UInt16.ofNat (offset + sourcePrefix counts boundary) := by
  induction counts with
  | nil => intro offset boundary bound; simp at bound
  | cons count rest ih =>
      intro offset boundary bound
      cases boundary with
      | zero => simp [prefixWords, wordAt, sourcePrefix]
      | succ boundary =>
          have smaller : boundary < rest.length := by simpa using bound
          simpa only [prefixWords, wordAt, sourcePrefix, Nat.add_assoc] using
            ih (offset + count) boundary smaller

theorem every_checked_prefix_write_and_past_source_boundary_is_exact
    (counts : List Nat) (words : List UInt16) (checked : actorCheck counts words = true)
    (bounded : words.length ≤ 65535) (boundary : Nat) :
    constructorBound counts words boundary = sourcePrefix counts boundary := by
  have sizes := (complete_actor_check_derives_effects_and_local_count counts words checked).2
  by_cases inside : boundary < counts.length
  · have prefixBound := prefix_le_count counts boundary
    have small : sourcePrefix counts boundary < UInt16.size := by
      change sourcePrefix counts boundary < 65536
      omega
    simp only [constructorBound, if_pos inside, actual_prefix_write counts 0 boundary inside,
      Nat.zero_add, UInt16.toNat_ofNat_of_lt' small]
  · have past : counts.length ≤ boundary := by omega
    simp only [constructorBound, if_neg inside, prefix_past_source counts boundary past, sizes]

private theorem effect_append_left (left right : List Nat) (index : Nat)
    (bound : index < left.length) : effectAt (left ++ right) index = effectAt left index := by
  induction left generalizing index with
  | nil => simp at bound
  | cons first rest ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index (by simpa using bound)

private theorem effect_append_right (left right : List Nat) (index : Nat)
    (bound : left.length ≤ index) :
    effectAt (left ++ right) index = effectAt right (index - left.length) := by
  induction left generalizing index with
  | nil => simp
  | cons first rest ih =>
      cases index with
      | zero => simp at bound
      | succ index =>
          have smaller : rest.length ≤ index := by simpa using bound
          simpa only [List.cons_append, effectAt, List.length_cons,
            Nat.succ_sub_succ_eq_sub] using ih index smaller

private theorem effect_replicate_zero (count index : Nat) :
    effectAt (List.replicate count 0) index = 0 := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index

private theorem effect_succ_map (effects : List Nat) (index : Nat)
    (bound : index < effects.length) :
    effectAt (effects.map Nat.succ) index = effectAt effects index + 1 := by
  induction effects generalizing index with
  | nil => simp at bound
  | cons first rest ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index (by simpa using bound)

/-- This partition follows from the actual sequential comparison loop. It
allows repeated effect ordinals, absent local facets, and any source boundary. -/
theorem actor_emission_derives_the_lower_bound_partition
    (counts : List Nat) (boundary index : Nat) (bound : index < (emittedEffects counts).length) :
    effectAt (emittedEffects counts) index < boundary ↔ index < sourcePrefix counts boundary := by
  induction counts generalizing boundary index with
  | nil => simp [emittedEffects] at bound
  | cons count rest ih =>
      cases boundary with
      | zero => simp [sourcePrefix]
      | succ boundary =>
          have totalBound : index < count + (emittedEffects rest).length := by
            simpa only [emittedEffects, List.length_append, List.length_replicate,
              List.length_map] using bound
          by_cases first : index < count
          · have left := effect_append_left (List.replicate count 0)
              ((emittedEffects rest).map Nat.succ) index (by simpa using first)
            simp only [emittedEffects, left, effect_replicate_zero, sourcePrefix]
            constructor <;> intro unused <;> omega
          · have outside : count ≤ index := by omega
            have tailBound : index - count < (emittedEffects rest).length := by omega
            have right := effect_append_right (List.replicate count 0)
              ((emittedEffects rest).map Nat.succ) index (by simpa using outside)
            have tail := ih boundary (index - count) tailBound
            simp only [List.length_replicate] at right
            simp only [emittedEffects, right, effect_succ_map _ _ tailBound, sourcePrefix]
            constructor
            · intro before
              have effectBefore := Nat.lt_of_succ_lt_succ before
              have rankBefore := tail.mp effectBefore
              clear tail
              omega
            · intro before
              have rankBefore : index - count < sourcePrefix rest boundary := by
                clear tail
                omega
              have effectBefore := tail.mpr rankBefore
              exact Nat.succ_lt_succ effectBefore

def lower (keys : Nat → Nat) (query low high : Nat) : Nat → Nat
  | 0 => low
  | fuel + 1 =>
      if low < high then
        let middle := low + (high - low) / 2
        if keys middle < query then lower keys query (middle + 1) high fuel
        else lower keys query low middle fuel
      else low

private theorem lower_recovers_derived_partition
    (keys : Nat → Nat) (query count rank fuel : Nat)
    (partition : ∀ index, index < count → (keys index < query ↔ index < rank)) :
    ∀ low high, low ≤ rank → rank ≤ high → high ≤ count → high - low < fuel →
      lower keys query low high fuel = rank := by
  induction fuel with
  | zero => intro low high below above limit room; omega
  | succ fuel ih =>
      intro low high below above limit room
      by_cases active : low < high
      · let middle := low + (high - low) / 2
        have middleBounds : low ≤ middle ∧ middle < high := by
          dsimp only [middle]
          constructor <;> omega
        have located := partition middle (by omega)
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
          exact ih (middle + 1) high (by omega) above limit (by omega)
        · rw [if_neg before]
          have rankBefore : rank ≤ middle :=
            Nat.le_of_not_gt (fun inside => before (located.mpr inside))
          clear located
          exact ih low middle below rankBefore (by omega) (by omega)
      · simp only [lower, if_neg active]
        omega

def sourceEffectStart (words : List UInt16) (boundary : Nat) : Nat :=
  lower (effectAt (words.map UInt16.toNat)) boundary 0 words.length (words.length + 1)

theorem binary_source_effect_start_equals_the_constructed_prefix
    (counts : List Nat) (words : List UInt16) (checked : actorCheck counts words = true)
    (boundary : Nat) : sourceEffectStart words boundary = sourcePrefix counts boundary := by
  have fields := complete_actor_check_derives_effects_and_local_count counts words checked
  have prefixBound := prefix_le_count counts boundary
  have partition : ∀ index, index < words.length →
      (effectAt (words.map UInt16.toNat) index < boundary ↔
        index < sourcePrefix counts boundary) := by
    intro index bound
    rw [← fields.1]
    exact actor_emission_derives_the_lower_bound_partition counts boundary index
      (by simpa only [emitted_length, fields.2] using bound)
  exact lower_recovers_derived_partition _ boundary words.length (sourcePrefix counts boundary)
    (words.length + 1) partition 0 words.length (Nat.zero_le _) (by omega)
    (Nat.le_refl _) (by omega)

theorem every_checked_effect_avoids_the_reserved_eff_index
    (counts : List Nat) (words : List UInt16) (checked : actorCheck counts words = true)
    (sourceBound : counts.length ≤ 65535 / 9) (index : Nat) (bound : index < words.length) :
    effectAt (words.map UInt16.toNat) index < 65535 := by
  have fields := complete_actor_check_derives_effects_and_local_count counts words checked
  have emittedBound : index < (emittedEffects counts).length := by
    simpa only [emitted_length, fields.2] using bound
  have partition := actor_emission_derives_the_lower_bound_partition
    counts counts.length index emittedBound
  have before : index < sourcePrefix counts counts.length := by
    rw [prefix_past_source counts counts.length (Nat.le_refl _), fields.2]
    exact bound
  have eventBound := partition.mpr before
  rw [fields.1] at eventBound
  clear partition
  omega

theorem actual_midpoints_and_u16_prefixes_keep_the_original_width_limits
    (count low high : Nat) (countBound : count ≤ 65535)
    (active : low < high) (limit : high ≤ count) :
    let middle := low + (high - low) / 2
    low ≤ middle ∧ middle < high ∧ middle + 1 ≤ high ∧
      high - low ≤ 65535 ∧ middle ≤ 65535 := by
  exact bounded_loop_arithmetic_cannot_wrap_a_supported_usize count low high countBound active limit

abbrev Bounds := BitVec 16 → Option (Nat × Nat × Nat)
abbrev Marker := Option (BitVec 16 × Bool)

/-- Same decoded/classified source-enter walk, with the same shared bounds
lookup and the same first==finish omission. Failure is not silently skipped. -/
def projectedEntries (counts : List Nat) (words : List UInt16) (bounds : Bounds) :
    List Marker → Result (List ExpectedEntry)
  | [] => .ok []
  | none :: rest => projectedEntries counts words bounds rest
  | some (scope, allowsEmpty) :: rest =>
      match bounds scope with
      | none => .error .invariant
      | some (start, _, finish) =>
          let first := constructorBound counts words start
          let last := constructorBound counts words finish
          if first = last then projectedEntries counts words bounds rest
          else match projectedEntries counts words bounds rest with
            | .error fault => .error fault
            | .ok entries => .ok
                ({scope := scope, first := first, finish := last, allowsEmpty := allowsEmpty}
                  :: entries)

private def EndLinked (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (entry : ExpectedEntry) : Prop :=
  ∃ start middle finish, bounds entry.scope = some (start, middle, finish) ∧
    entry.finish = constructorBound counts words finish

private theorem projected_entries_keep_the_exact_shared_bounds
    (counts : List Nat) (words : List UInt16) (bounds : Bounds) (markers : List Marker) :
    ∀ entries, projectedEntries counts words bounds markers = .ok entries →
      ∀ entry ∈ entries, EndLinked counts words bounds entry := by
  induction markers with
  | nil =>
      intro entries checked entry member
      have empty : entries = [] := (Except.ok.inj checked).symm
      subst entries
      cases member
  | cons marker rest ih =>
      intro entries checked entry member
      cases marker with
      | none => exact ih entries checked entry member
      | some marker =>
          rcases marker with ⟨scope, flag⟩
          cases found : bounds scope with
          | none => simp only [projectedEntries, found] at checked; cases checked
          | some extent =>
              rcases extent with ⟨start, middle, finish⟩
              dsimp only [projectedEntries] at checked
              rw [found] at checked
              by_cases empty : constructorBound counts words start = constructorBound counts words finish
              · simp only [empty, ↓reduceIte] at checked
                exact ih entries checked entry member
              · simp only [empty, ↓reduceIte] at checked
                cases tail : projectedEntries counts words bounds rest with
                | error fault => simp only [tail] at checked; cases checked
                | ok tailEntries =>
                    simp only [tail] at checked
                    have same := Except.ok.inj checked
                    subst entries
                    rcases List.mem_cons.mp member with head | later
                    · subst entry
                      exact ⟨start, middle, finish, found, rfl⟩
                    · exact ih tailEntries tail entry later

private theorem checked_projection_pairs_every_retained_row
    (eventCount : Nat) (expected : List ExpectedEntry) :
    ∀ previous rows, projectionCheck eventCount previous expected rows = true →
      ∀ row ∈ rows, ∃ entry ∈ expected, expectedMatches row entry = true := by
  induction expected with
  | nil =>
      intro previous rows checked row member
      cases rows with
      | nil => cases member
      | cons first rest => simp [projectionCheck] at checked
  | cons entry entries ih =>
      intro previous rows checked row member
      cases rows with
      | nil => cases member
      | cons first rest =>
          have fields : rowValid eventCount first = true ∧ expectedMatches first entry = true ∧
              afterPrevious previous first = true ∧
              projectionCheck eventCount (some (directKey first)) entries rest = true := by
            simpa only [projectionCheck, Bool.and_eq_true] using checked
          rcases List.mem_cons.mp member with head | later
          · subst row
            exact ⟨entry, List.mem_cons.mpr (Or.inl rfl), fields.2.1⟩
          · obtain ⟨matched, present, same⟩ := ih (some (directKey first)) rest fields.2.2.2 row later
            exact ⟨matched, List.mem_cons.mpr (Or.inr present), same⟩

/-- The source-column capacity is the unchanged 65535/9 atom bound. Other
unchanged constructor checks, including all ownership checks, remain required.
Factoring the successful checks does not model panic order for rejected input. -/
def completeConstructor (columnFits remainingChecks : Bool) (counts : List Nat)
    (words : List UInt16) (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow) : Bool :=
  decide (counts.length ≤ 65535 / 9) && (actorCheck counts words &&
    match projectedEntries counts words bounds markers with
    | .error _ => false
    | .ok entries => acceptedImage columnFits remainingChecks words.length entries rows)

private theorem complete_constructor_facts
    (columnFits remainingChecks : Bool) (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow)
    (accepted : completeConstructor columnFits remainingChecks counts words bounds markers rows = true) :
    actorCheck counts words = true ∧ ∃ entries,
      projectedEntries counts words bounds markers = .ok entries ∧
      acceptedImage columnFits remainingChecks words.length entries rows = true := by
  have fields := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2)
  refine ⟨fields.1, ?_⟩
  cases found : projectedEntries counts words bounds markers with
  | error fault => simp only [found] at fields; cases fields.2
  | ok entries => exact ⟨entries, rfl, by simpa only [found] using fields.2⟩

theorem complete_constructor_derives_exact_resident_end
    (columnFits remainingChecks : Bool) (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow)
    (accepted : completeConstructor columnFits remainingChecks counts words bounds markers rows = true)
    (row : RawRollRow) (member : row ∈ rows) :
    ∃ start middle finish, bounds (encodedRollScope row) = some (start, middle, finish) ∧
      (UInt16.ofNat (eventStart row + eventLength row)).toNat = sourceEffectStart words finish := by
  obtain ⟨actor, entries, generated, checked⟩ :=
    complete_constructor_facts columnFits remainingChecks counts words bounds markers rows accepted
  have sealed := the_complete_constructor_keeps_bounds_validity_and_order
    columnFits remainingChecks words.length entries rows checked
  have fields : columnFits = true ∧ decide (words.length ≤ 65535) = true ∧
      decide (rows.length ≤ 65535) = true ∧
      projectionCheck words.length none entries rows = true ∧ remainingChecks = true := by
    simpa only [acceptedImage, Bool.and_eq_true] using checked
  obtain ⟨entry, present, same⟩ := checked_projection_pairs_every_retained_row
    words.length entries none rows fields.2.2.2.1 row member
  obtain ⟨start, middle, finish, found, linked⟩ :=
    projected_entries_keep_the_exact_shared_bounds counts words bounds markers entries generated entry present
  have comparisons : encodedRollScope row = entry.scope ∧ eventStart row = entry.first ∧
      eventStart row + eventLength row = entry.finish ∧ minimum row = entry.allowsEmpty := by
    simpa only [expectedMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] using same
  have range := checked_range_conversion_preserves_local_event_bounds words.length row sealed.1
    (sealed.2.1 row member)
  refine ⟨start, middle, finish, ?_, ?_⟩
  · simpa only [comparisons.1] using found
  · rw [range.2.1, comparisons.2.2.1, linked,
      every_checked_prefix_write_and_past_source_boundary_is_exact counts words actor sealed.1,
      binary_source_effect_start_equals_the_constructed_prefix counts words actor]

/-- Both versions retain the same checked row decode and LocalEventRowSet
conversion before the minimum branch. Missing iterator slots stay invariant. -/
def originalSeed (words : List UInt16) (bounds : Bounds) (rows : List RawRollRow) (slot : Nat) :
    Result (Option Nat) :=
  match checkedRowAt words.length rows slot with
  | .error fault => .error fault
  | .ok none => .error .invariant
  | .ok (some row) =>
      if minimum row then
        match bounds (encodedRollScope row) with
        | none => .error .invariant
        | some (_, _, finish) => .ok (some (sourceEffectStart words finish))
      else .ok none

def residentSeed (words : List UInt16) (rows : List RawRollRow) (slot : Nat) :
    Result (Option Nat) :=
  match checkedRowAt words.length rows slot with
  | .error fault => .error fault
  | .ok none => .error .invariant
  | .ok (some row) =>
      if minimum row then
        .ok (some (UInt16.ofNat (eventStart row + eventLength row)).toNat)
      else .ok none

private theorem row_at_member (rows : List RawRollRow) (slot : Nat) (row : RawRollRow)
    (found : rowAt rows slot = some row) : row ∈ rows := by
  induction rows generalizing slot with
  | nil => simp [rowAt] at found
  | cons first rest ih =>
      cases slot with
      | zero =>
          have same : first = row := Option.some.inj found
          exact List.mem_cons.mpr (Or.inl same.symm)
      | succ slot => exact List.mem_cons.mpr (Or.inr (ih slot found))

theorem every_constructor_published_slot_keeps_the_candidate_seed
    (columnFits remainingChecks : Bool) (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow)
    (accepted : completeConstructor columnFits remainingChecks counts words bounds markers rows = true) :
    originalSeed words bounds rows = residentSeed words rows := by
  obtain ⟨actor, entries, generated, checked⟩ :=
    complete_constructor_facts columnFits remainingChecks counts words bounds markers rows accepted
  have sealed := the_complete_constructor_keeps_bounds_validity_and_order
    columnFits remainingChecks words.length entries rows checked
  funext slot
  cases found : rowAt rows slot with
  | none => simp only [originalSeed, residentSeed, checkedRowAt, decodedRowAt, found]
  | some row =>
      have member := row_at_member rows slot row found
      have valid := sealed.2.1 row member
      have range := checked_local_event_row_set_conversion_succeeds words.length row sealed.1 valid
      obtain ⟨start, middle, finish, source, endSame⟩ := complete_constructor_derives_exact_resident_end
        columnFits remainingChecks counts words bounds markers rows accepted row member
      simp only [originalSeed, residentSeed, checkedRowAt, decodedRowAt, found,
        valid, ↓reduceIte, range, source, endSame]

abbrev SeedContinuation (State : Type) := Nat → State → Result (Option Nat × State)

def visitSeed (State : Type) (seed : Nat → Result (Option Nat))
    (continuation : SeedContinuation State) (slot : Nat) (state : State) :
    Result (Option Nat × State) :=
  match seed slot with
  | .error fault => .error fault
  | .ok none => .ok (none, state)
  | .ok (some start) => continuation start state

theorem arbitrary_stateful_callback_continuations_receive_the_same_seed
    (columnFits remainingChecks : Bool) (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow)
    (accepted : completeConstructor columnFits remainingChecks counts words bounds markers rows = true)
    (State : Type) (continuation : SeedContinuation State) :
    visitSeed State (originalSeed words bounds rows) continuation =
      visitSeed State (residentSeed words rows) continuation := by
  rw [every_constructor_published_slot_keeps_the_candidate_seed
    columnFits remainingChecks counts words bounds markers rows accepted]

theorem every_lazy_next_keeps_callback_state_and_unconsumed_slots
    (columnFits remainingChecks : Bool) (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow)
    (accepted : completeConstructor columnFits remainingChecks counts words bounds markers rows = true)
    (State : Type) (continuation : SeedContinuation State) (slots : List Nat) (state : State) :
    nextCandidate State (visitSeed State (originalSeed words bounds rows) continuation) slots state =
      nextCandidate State (visitSeed State (residentSeed words rows) continuation) slots state := by
  rw [arbitrary_stateful_callback_continuations_receive_the_same_seed
    columnFits remainingChecks counts words bounds markers rows accepted State continuation]

theorem every_finite_early_stop_keeps_candidate_order_and_observations
    (columnFits remainingChecks : Bool) (counts : List Nat) (words : List UInt16)
    (bounds : Bounds) (markers : List Marker) (rows : List RawRollRow)
    (accepted : completeConstructor columnFits remainingChecks counts words bounds markers rows = true)
    (State : Type) (continuation : SeedContinuation State)
    (limit : Nat) (slots : List Nat) (state : State) :
    observeFirst State
        (nextCandidate State (visitSeed State (originalSeed words bounds rows) continuation))
        limit slots state =
      observeFirst State
        (nextCandidate State (visitSeed State (residentSeed words rows) continuation))
        limit slots state := by
  rw [arbitrary_stateful_callback_continuations_receive_the_same_seed
    columnFits remainingChecks counts words bounds markers rows accepted State continuation]

end Hibana.ResidentRollEndReuse
