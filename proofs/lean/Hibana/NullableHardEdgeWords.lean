import Hibana.NullableHardEdgeAncestors
import Hibana.ConstructiveScopeCodec
set_option autoImplicit false

namespace Hibana.NullableHardEdgeAncestors.WordRefinement
open PositiveEntryRollIndex
open ConstructiveScopeCodec (wordDecode AcceptedWord)

structure WordPointers where
  parents : Nat → UInt16
  currentRoll : UInt16
  currentBinary : UInt16
  heads : List UInt16

def initialWords : WordPointers := ⟨fun _ => 65535, 65535, 65535, []⟩

def frameSlot (frame : Frame) : Nat := rollDecode (rowOfFrame frame).rawScope

theorem every_decoded_frame_slot_is_bounded (frame : Frame) : frameSlot frame < 8192 := by
  exact Nat.mod_lt _ (by decide)

def fullWord (word : UInt16) : Option UInt16 := (wordDecode word).map rollEncode

def actualFullParent (words : WordPointers) (key : UInt16) : Option UInt16 :=
  fullWord (words.parents (rollDecode key))

def rawIteratorStep (parents : Nat → UInt16) (word : UInt16) : Option (UInt16 × UInt16) :=
  if word.toNat = 65535 then none
  else some (((1 : UInt16) <<< 13) ||| word, parents word.toNat)

theorem original_word_iterator_step_is_the_full_key_step
    (words : WordPointers) (head : UInt16) (accepted : AcceptedWord head) :
    (rawIteratorStep words.parents head).map (fun entry => (entry.1, fullWord entry.2)) =
      (fullWord head).map (fun key => (key, actualFullParent words key)) := by
  rcases accepted with absent | small
  · simp only [rawIteratorStep, fullWord, wordDecode, absent, ↓reduceIte, Option.map_none]
  · have notAbsent : head.toNat ≠ 65535 := by omega
    have literal := ConstructiveScopeCodec.literal_u16_roll_constructor_is_add head.toNat small
    have key : ((1 : UInt16) <<< 13) ||| head = rollEncode head.toNat := by
      simpa only [UInt16.ofNat_toNat, rollEncode] using literal
    simp only [rawIteratorStep, fullWord, wordDecode, notAbsent, ↓reduceIte,
      Option.map_some, key, actualFullParent,
      bounded_roll_ordinal_round_trips_without_losing_kind head.toNat small]

def rawWrite (table : Nat → UInt16) (slot : Nat) (word : UInt16) : Nat → UInt16 :=
  fun other => if other = slot then word else table other

def wordStep (state : WordPointers) (stack : List Frame) : TraceAction → WordPointers
  | .push frame =>
    if frame.isRoll then {
      state with
      parents := rawWrite state.parents (frameSlot frame) state.currentRoll
      currentRoll := UInt16.ofNat (frameSlot frame)
    } else {
      state with
      parents := rawWrite state.parents (frameSlot frame) state.currentBinary
      currentBinary := UInt16.ofNat (frameSlot frame)
    }
  | .pop =>
    match stack with
    | [] => state
    | frame :: _ =>
      if frame.isRoll then {
        state with currentRoll := state.parents (frameSlot frame)
      } else {
        state with currentBinary := state.parents (frameSlot frame)
      }
  | .save => { state with heads := state.currentRoll :: state.heads }

def FrameValid (rolls : Nat → Bool) (frame : Frame) : Prop :=
  frameSlot frame < 8192 ∧
  frame.isRoll = rolls (frameSlot frame) ∧
  (frame.isRoll = true → (rowOfFrame frame).rawScope = rollEncode (frameSlot frame))

def WordAgreement (rolls : Nat → Bool) (pointers : PointerState) (words : WordPointers) : Prop :=
  (∀ slot, slot < 8192 → rolls slot = true →
    pointers.parents (rollEncode slot) = fullWord (words.parents slot)) ∧
  pointers.current = fullWord words.currentRoll ∧
  pointers.heads = words.heads.map fullWord

theorem bounded_word_becomes_the_same_full_key (slot : Nat) (small : slot < 8192) :
    fullWord (UInt16.ofNat slot) = some (rollEncode slot) := by
  have bounded : ConstructiveScopeCodec.BoundedOrdinal (some slot) := by
    intro other same
    cases same
    exact small
  have decoded := ConstructiveScopeCodec.bounded_ordinal_word_round_trip (some slot) bounded
  change (wordDecode (ConstructiveScopeCodec.wordEncode (some slot))).map rollEncode = _
  rw [decoded]
  rfl

theorem initial_word_pointers_match_the_literal_initial_pointers (rolls : Nat → Bool) :
    WordAgreement rolls initialLiteralTrace.pointers initialWords := by
  refine ⟨?_, rfl, rfl⟩
  intro slot _ _
  rfl

theorem original_word_step_matches_the_full_key_pointer_step
    (rolls : Nat → Bool) (state : LiteralTraceState) (words : WordPointers) (action : TraceAction)
    (agreement : WordAgreement rolls state.pointers words)
    (stackValid : ∀ frame ∈ state.trace.stack, FrameValid rolls frame)
    (pushValid : ∀ frame, action = .push frame → FrameValid rolls frame) :
    WordAgreement rolls (pointerStep state action) (wordStep words state.trace.stack action) := by
  obtain ⟨parents, current, heads⟩ := agreement
  cases action with
  | push frame =>
    have valid := pushValid frame rfl
    have small := valid.1
    have kind := valid.2.1
    cases roll : frame.isRoll with
    | false =>
      have binary : rolls (frameSlot frame) = false := kind.symm.trans roll
      refine ⟨?_, ?_, ?_⟩
      · intro slot slotSmall isRoll
        have different : slot ≠ frameSlot frame := by
          intro same
          have impossible : (false : Bool) = true := binary.symm.trans (same ▸ isRoll)
          cases impossible
        simpa only [pointerStep, wordStep, roll, Bool.false_eq_true, ↓reduceIte,
          rawWrite, different] using parents slot slotSmall isRoll
      · simpa only [pointerStep, wordStep, roll, Bool.false_eq_true, ↓reduceIte] using current
      · simpa only [pointerStep, wordStep, roll, Bool.false_eq_true, ↓reduceIte] using heads
    | true =>
      have key := valid.2.2 roll
      refine ⟨?_, ?_, ?_⟩
      · intro slot slotSmall isRoll
        by_cases same : slot = frameSlot frame
        · subst slot
          simpa only [pointerStep, wordStep, roll, ↓reduceIte, key, writeParent, rawWrite]
            using current
        · have keysDiffer : rollEncode slot ≠ (rowOfFrame frame).rawScope := by
            rw [key]
            intro equal
            exact same (bounded_roll_keys_are_injective slot (frameSlot frame) slotSmall small equal)
          simpa only [pointerStep, wordStep, roll, ↓reduceIte, writeParent, rawWrite,
            same, keysDiffer] using parents slot slotSmall isRoll
      · simp only [pointerStep, wordStep, roll, ↓reduceIte, key]
        exact (bounded_word_becomes_the_same_full_key (frameSlot frame) small).symm
      · simpa only [pointerStep, wordStep, roll, ↓reduceIte] using heads
  | pop =>
    cases stack : state.trace.stack with
    | nil =>
      simpa only [pointerStep, wordStep, stack] using And.intro parents (And.intro current heads)
    | cons frame rest =>
      have valid := stackValid frame (by rw [stack]; exact List.Mem.head _)
      cases roll : frame.isRoll with
      | false =>
        simpa only [WordAgreement, pointerStep, wordStep, stack, roll, Bool.false_eq_true, ↓reduceIte]
          using And.intro parents (And.intro current heads)
      | true =>
        have key := valid.2.2 roll
        have isRoll : rolls (frameSlot frame) = true := valid.2.1.symm.trans roll
        refine ⟨?_, ?_, ?_⟩
        · simpa only [pointerStep, wordStep, stack, roll, ↓reduceIte] using parents
        · simpa only [pointerStep, wordStep, stack, roll, ↓reduceIte, key]
            using parents (frameSlot frame) valid.1 isRoll
        · simpa only [pointerStep, wordStep, stack, roll, ↓reduceIte] using heads
  | save =>
    refine ⟨parents, current, ?_⟩
    simp only [pointerStep, wordStep, List.map_cons, current, heads]

end Hibana.NullableHardEdgeAncestors.WordRefinement
namespace Hibana.NullableHardEdgeAncestors.WordRefinement
open PositiveEntryRollIndex
open ConstructiveScopeCodec (AcceptedWord BoundedOrdinal wordDecode)

def ValidWords (state : WordPointers) : Prop :=
  (∀ slot, AcceptedWord (state.parents slot)) ∧
  AcceptedWord state.currentRoll ∧
  AcceptedWord state.currentBinary ∧
  ∀ head ∈ state.heads, AcceptedWord head

theorem initial_word_state_has_only_accepted_words : ValidWords initialWords := by
  refine ⟨?_, Or.inl rfl, Or.inl rfl, ?_⟩
  · intro slot
    exact Or.inl rfl
  · intro head member
    cases member

theorem every_bounded_slot_has_an_accepted_ordinal_word
    (slot : Nat) (small : slot < 8192) : AcceptedWord (UInt16.ofNat slot) := by
  apply ConstructiveScopeCodec.encoded_bounded_ordinal_is_accepted (some slot)
  intro other same
  cases same
  exact small

theorem copying_an_accepted_word_preserves_the_whole_parent_domain
    (table : Nat → UInt16) (slot : Nat) (word : UInt16)
    (valid : ∀ other, AcceptedWord (table other)) (incoming : AcceptedWord word) :
    ∀ other, AcceptedWord (rawWrite table slot word other) := by
  intro other
  by_cases same : other = slot
  · simp only [rawWrite, same, ↓reduceIte]
    exact incoming
  · simp only [rawWrite, same, ↓reduceIte]
    exact valid other

/-- The actual shared parent array preserves the domain for both kinds of
push. Pop reads an already valid parent word, and save copies the current
Roll word; none of these operations assumes the table already represents
the desired ancestry relation. -/
theorem each_actual_word_step_preserves_the_accepted_domain
    (rolls : Nat → Bool) (state : WordPointers) (stack : List Frame)
    (action : TraceAction) (valid : ValidWords state)
    (pushValid : ∀ frame, action = .push frame → FrameValid rolls frame) :
    ValidWords (wordStep state stack action) := by
  obtain ⟨parents, currentRoll, currentBinary, heads⟩ := valid
  cases action with
  | push frame =>
    have acceptedSlot := every_bounded_slot_has_an_accepted_ordinal_word
      (frameSlot frame) (pushValid frame rfl).1
    cases kind : frame.isRoll with
    | false =>
      simp only [wordStep, kind, Bool.false_eq_true, ↓reduceIte]
      exact ⟨copying_an_accepted_word_preserves_the_whole_parent_domain
        state.parents (frameSlot frame) state.currentBinary parents currentBinary,
        currentRoll, acceptedSlot, heads⟩
    | true =>
      simp only [wordStep, kind, ↓reduceIte]
      exact ⟨copying_an_accepted_word_preserves_the_whole_parent_domain
        state.parents (frameSlot frame) state.currentRoll parents currentRoll,
        acceptedSlot, currentBinary, heads⟩
  | pop =>
    cases stack with
    | nil => exact ⟨parents, currentRoll, currentBinary, heads⟩
    | cons frame rest =>
      cases kind : frame.isRoll with
      | false =>
        simp only [wordStep, kind, Bool.false_eq_true, ↓reduceIte]
        exact ⟨parents, currentRoll, parents (frameSlot frame), heads⟩
      | true =>
        simp only [wordStep, kind, ↓reduceIte]
        exact ⟨parents, parents (frameSlot frame), currentBinary, heads⟩
  | save =>
    refine ⟨parents, currentRoll, currentBinary, ?_⟩
    intro head member
    rcases List.mem_cons.mp member with same | previous
    · subst head
      exact currentRoll
    · exact heads head previous

theorem accepted_word_state_decodes_to_bounded_ordinals
    (state : WordPointers) (valid : ValidWords state) :
    (∀ slot, BoundedOrdinal (wordDecode (state.parents slot))) ∧
    BoundedOrdinal (wordDecode state.currentRoll) ∧
    BoundedOrdinal (wordDecode state.currentBinary) ∧
    ∀ head ∈ state.heads, BoundedOrdinal (wordDecode head) := by
  obtain ⟨parents, currentRoll, currentBinary, heads⟩ := valid
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro slot
    exact ConstructiveScopeCodec.accepted_word_decodes_to_bounded_ordinal
      (state.parents slot) (parents slot)
  · exact ConstructiveScopeCodec.accepted_word_decodes_to_bounded_ordinal
      state.currentRoll currentRoll
  · exact ConstructiveScopeCodec.accepted_word_decodes_to_bounded_ordinal
      state.currentBinary currentBinary
  · intro head member
    exact ConstructiveScopeCodec.accepted_word_decodes_to_bounded_ordinal
      head (heads head member)

end Hibana.NullableHardEdgeAncestors.WordRefinement
namespace Hibana.NullableHardEdgeAncestors.WordRefinement
open PositiveEntryRollIndex

def runWordTrace : LiteralTraceState → WordPointers → List TraceAction →
    Option (LiteralTraceState × WordPointers)
  | state, words, [] => some (state, words)
  | state, words, action :: rest =>
    match literalTraceStep state action with
    | none => none
    | some next => runWordTrace next (wordStep words state.trace.stack action) rest

theorem a_literal_step_keeps_all_stack_frames_from_validated_openings
    (state next : LiteralTraceState) (rolls : Nat → Bool) (action : TraceAction)
    (stackValid : ∀ frame ∈ state.trace.stack, FrameValid rolls frame)
    (pushValid : ∀ frame, action = .push frame → FrameValid rolls frame)
    (accepted : literalTraceStep state action = some next) :
    ∀ frame ∈ next.trace.stack, FrameValid rolls frame := by
  have stepped := (accepted_literal_pointer_step_has_the_same_stack_execution state next action accepted).1
  cases action with
  | push frame =>
    cases roll : frame.isRoll <;>
      simp only [traceStep, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at stepped <;>
      rw [← stepped] <;>
      intro selected member <;>
      rcases List.mem_cons.mp member with same | later
    · subst selected; exact pushValid frame rfl
    · exact stackValid selected later
    · subst selected; exact pushValid frame rfl
    · exact stackValid selected later
  | pop =>
    cases stack : state.trace.stack with
    | nil => simp [traceStep, stack] at stepped
    | cons frame rest =>
      cases roll : frame.isRoll <;>
        simp only [traceStep, stack, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at stepped <;>
        rw [← stepped] <;>
        intro selected member <;>
        exact stackValid selected (by rw [stack]; exact List.Mem.tail frame member)
  | save =>
    have same : { state.trace with links := recordLinks state.trace.links, savedStacks := state.trace.stack :: state.trace.savedStacks } = next.trace := Option.some.inj stepped
    rw [← same]
    exact stackValid

theorem the_actual_word_trace_projects_its_literal_pointer_execution
    (state result : LiteralTraceState) (words resultWords : WordPointers)
    (actions : List TraceAction)
    (accepted : runWordTrace state words actions = some (result, resultWords)) :
    runLiteralTrace state actions = some result := by
  induction actions generalizing state words with
  | nil =>
    have same : (state, words) = (result, resultWords) := Option.some.inj accepted
    have traceSame := congrArg Prod.fst same
    change state = result at traceSame
    subst result
    rfl
  | cons action rest ih =>
    cases stepped : literalTraceStep state action with
    | none => simp [runWordTrace, stepped] at accepted
    | some next =>
      have suffix : runWordTrace next (wordStep words state.trace.stack action) rest =
          some (result, resultWords) := by
        simpa only [runWordTrace, stepped] using accepted
      simpa only [runLiteralTrace, stepped] using ih next (wordStep words state.trace.stack action) suffix

theorem finite_actual_word_execution_preserves_every_roll_pointer_and_saved_head
    (rolls : Nat → Bool) (state result : LiteralTraceState) (words resultWords : WordPointers)
    (actions : List TraceAction)
    (agreement : WordAgreement rolls state.pointers words)
    (stackValid : ∀ frame ∈ state.trace.stack, FrameValid rolls frame)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (accepted : runWordTrace state words actions = some (result, resultWords)) :
    WordAgreement rolls result.pointers resultWords := by
  induction actions generalizing state words with
  | nil =>
    have same : (state, words) = (result, resultWords) := Option.some.inj accepted
    cases same
    exact agreement
  | cons action rest ih =>
    cases stepped : literalTraceStep state action with
    | none => simp [runWordTrace, stepped] at accepted
    | some next =>
      have currentValid : ∀ frame, action = .push frame → FrameValid rolls frame := by
        intro frame same
        exact pushValid frame (by rw [same]; exact List.Mem.head _)
      have nextAgreement := original_word_step_matches_the_full_key_pointer_step
        rolls state words action agreement stackValid currentValid
      have literal := accepted_literal_pointer_step_has_the_same_stack_execution state next action stepped
      have suffix : runWordTrace next (wordStep words state.trace.stack action) rest =
          some (result, resultWords) := by
        simpa only [runWordTrace, stepped] using accepted
      apply ih next (wordStep words state.trace.stack action)
      · simpa only [literal.2] using nextAgreement
      · exact a_literal_step_keeps_all_stack_frames_from_validated_openings
          state next rolls action stackValid currentValid stepped
      · intro frame member
        exact pushValid frame (List.Mem.tail action member)
      · exact suffix

theorem accepted_actual_words_derive_the_complete_literal_execution_and_roll_refinement
    (rolls : Nat → Bool) (result : LiteralTraceState) (resultWords : WordPointers)
    (actions : List TraceAction)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (accepted : runWordTrace initialLiteralTrace initialWords actions = some (result, resultWords)) :
    runLiteralTrace initialLiteralTrace actions = some result ∧
      WordAgreement rolls result.pointers resultWords := by
  refine ⟨the_actual_word_trace_projects_its_literal_pointer_execution
    initialLiteralTrace result initialWords resultWords actions accepted, ?_⟩
  exact finite_actual_word_execution_preserves_every_roll_pointer_and_saved_head
    rolls initialLiteralTrace result initialWords resultWords actions
    (initial_word_pointers_match_the_literal_initial_pointers rolls)
    (by simp [initialLiteralTrace, initialTrace]) pushValid accepted

theorem a_literal_step_only_records_its_actual_current_stack
    (state next : LiteralTraceState) (action : TraceAction) (stack : List Frame)
    (accepted : literalTraceStep state action = some next)
    (saved : stack ∈ next.trace.savedStacks) :
    stack = state.trace.stack ∨ stack ∈ state.trace.savedStacks := by
  have stepped := (accepted_literal_pointer_step_has_the_same_stack_execution state next action accepted).1
  cases action with
  | push frame =>
    cases roll : frame.isRoll <;>
      simp only [traceStep, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at stepped <;>
      rw [← stepped] at saved <;>
      exact Or.inr saved
  | pop =>
    cases current : state.trace.stack with
    | nil => simp [traceStep, current] at stepped
    | cons frame rest =>
      cases roll : frame.isRoll <;>
        simp only [traceStep, current, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at stepped <;>
        rw [← stepped] at saved <;>
        exact Or.inr saved
  | save =>
    have same : { state.trace with links := recordLinks state.trace.links, savedStacks := state.trace.stack :: state.trace.savedStacks } = next.trace := Option.some.inj stepped
    rw [← same] at saved
    exact List.mem_cons.mp saved

theorem finite_actual_trace_keeps_every_saved_frame_valid
    (rolls : Nat → Bool) (state result : LiteralTraceState) (words resultWords : WordPointers)
    (actions : List TraceAction)
    (stackValid : ∀ frame ∈ state.trace.stack, FrameValid rolls frame)
    (savedValid : ∀ stack ∈ state.trace.savedStacks, ∀ frame ∈ stack, FrameValid rolls frame)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (accepted : runWordTrace state words actions = some (result, resultWords)) :
    ∀ stack ∈ result.trace.savedStacks, ∀ frame ∈ stack, FrameValid rolls frame := by
  induction actions generalizing state words with
  | nil =>
    have same : (state, words) = (result, resultWords) := Option.some.inj accepted
    cases same
    exact savedValid
  | cons action rest ih =>
    cases stepped : literalTraceStep state action with
    | none => simp [runWordTrace, stepped] at accepted
    | some next =>
      have currentValid : ∀ frame, action = .push frame → FrameValid rolls frame := by
        intro frame same
        exact pushValid frame (by rw [same]; exact List.Mem.head _)
      have suffix : runWordTrace next (wordStep words state.trace.stack action) rest =
          some (result, resultWords) := by
        simpa only [runWordTrace, stepped] using accepted
      apply ih next (wordStep words state.trace.stack action)
      · exact a_literal_step_keeps_all_stack_frames_from_validated_openings
          state next rolls action stackValid currentValid stepped
      · intro stack saved frame member
        rcases a_literal_step_only_records_its_actual_current_stack state next action stack stepped saved with same | old
        · subst stack; exact stackValid frame member
        · exact savedValid stack old frame member
      · intro frame member
        exact pushValid frame (List.Mem.tail action member)
      · exact suffix

theorem a_validated_saved_roll_row_retains_its_actual_slot_and_kind
    (rolls : Nat → Bool) (stack : List Frame) (row : Row)
    (valid : ∀ frame ∈ stack, FrameValid rolls frame)
    (member : row ∈ rollRows stack) :
    ∃ slot, slot < 8192 ∧ rolls slot = true ∧ row.rawScope = rollEncode slot := by
  obtain ⟨frame, selected, same⟩ := List.mem_map.mp member
  have fields := List.mem_filter.mp selected
  have frameValid := valid frame fields.1
  subst row
  exact ⟨frameSlot frame, frameValid.1, frameValid.2.1.symm.trans fields.2,
    frameValid.2.2 fields.2⟩

theorem actual_shared_word_parent_matches_each_validated_roll_row
    (rolls : Nat → Bool) (pointers : PointerState) (words : WordPointers) (row : Row)
    (agreement : WordAgreement rolls pointers words)
    (valid : ∃ slot, slot < 8192 ∧ rolls slot = true ∧ row.rawScope = rollEncode slot) :
    pointers.parents row.rawScope = actualFullParent words row.rawScope := by
  obtain ⟨slot, small, roll, key⟩ := valid
  rw [key]
  unfold actualFullParent
  rw [bounded_roll_ordinal_round_trips_without_losing_kind slot small]
  exact agreement.1 slot small roll

theorem parent_links_transfer_using_only_the_visited_rows
    (source target : UInt16 → Option UInt16) (chain : List Row)
    (links : ParentLinks source chain)
    (same : ∀ row ∈ chain, source row.rawScope = target row.rawScope) :
    ParentLinks target chain := by
  induction chain with
  | nil => trivial
  | cons row rest ih =>
    refine ⟨?_, ih links.2 (fun selected member => same selected (List.Mem.tail row member))⟩
    rw [← same row (List.Mem.head _)]
    exact links.1

theorem every_saved_literal_chain_has_its_actual_pointer_links
    (actions : List TraceAction) (final : LiteralTraceState)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runLiteralTrace initialLiteralTrace actions = some final)
    (stack : List Frame) (saved : stack ∈ final.trace.savedStacks) :
    ParentLinks final.pointers.parents (rollRows stack) := by
  have traced := successful_literal_trace_projects_the_whole_original_trace
    initialLiteralTrace final actions accepted
  have projection := accepted_trace_preserves_every_recorded_stack_projection
    initialTrace final.trace actions initial_trace_projects_the_actual_empty_stack traced
  have constructed := distinct_actual_openings_construct_the_immutable_parent_trace
    initialTrace final.trace actions initial_trace_projects_the_actual_empty_stack .initial distinct
    (by simp [initialTrace, initialLinks]) traced
  have recorded : rollRows stack ∈ final.trace.links.recorded := by
    rw [projection.2]
    exact List.mem_map.mpr ⟨stack, saved, rfl⟩
  have links := ((actual_link_effects_preserve_every_recorded_event_chain
    final.trace.links constructed).2 (rollRows stack) recorded).1
  have parents := (final_literal_pointer_table_and_heads_are_the_recorded_chains
    actions final distinct accepted).1
  rw [parents]
  exact links

theorem actual_shared_words_reconstruct_every_saved_roll_parent_chain
    (rolls : Nat → Bool) (final : LiteralTraceState) (words : WordPointers)
    (actions : List TraceAction)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runWordTrace initialLiteralTrace initialWords actions = some (final, words))
    (stack : List Frame) (saved : stack ∈ final.trace.savedStacks) :
    ParentLinks (actualFullParent words) (rollRows stack) := by
  have aligned := accepted_actual_words_derive_the_complete_literal_execution_and_roll_refinement
    rolls final words actions pushValid accepted
  have validated := finite_actual_trace_keeps_every_saved_frame_valid
    rolls initialLiteralTrace final initialWords words actions
    (by simp [initialLiteralTrace, initialTrace])
    (by simp [initialLiteralTrace, initialTrace]) pushValid accepted
  apply parent_links_transfer_using_only_the_visited_rows final.pointers.parents
    (actualFullParent words) (rollRows stack)
    (every_saved_literal_chain_has_its_actual_pointer_links actions final distinct aligned.1 stack saved)
  intro row member
  exact actual_shared_word_parent_matches_each_validated_roll_row rolls final.pointers words row aligned.2
    (a_validated_saved_roll_row_retains_its_actual_slot_and_kind rolls stack row
      (validated stack saved) member)

theorem mapped_head_lookup_uses_the_same_default
    {α β : Type} (items : List α) (map : α → β) (index : Nat) (fallback : α) :
    (items.map map).getD index (map fallback) = map (items.getD index fallback) := by
  induction items generalizing index with
  | nil => rfl
  | cons item rest ih =>
    cases index with
    | zero => rfl
    | succ index => exact ih index

theorem the_actual_recorded_word_head_decodes_to_the_actual_saved_chain_head
    (rolls : Nat → Bool) (final : LiteralTraceState) (words : WordPointers)
    (actions : List TraceAction)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runWordTrace initialLiteralTrace initialWords actions = some (final, words))
    (event : Nat) :
    fullWord (words.heads.reverse.getD event 65535) =
      (rollRows (final.trace.savedStacks.reverse.getD event [])).head?.map Row.rawScope := by
  have aligned := accepted_actual_words_derive_the_complete_literal_execution_and_roll_refinement
    rolls final words actions pushValid accepted
  have headMap := (final_literal_pointer_table_and_heads_are_the_recorded_chains
    actions final distinct aligned.1).2
  have same : words.heads.map fullWord = final.trace.savedStacks.map
      (fun stack => (rollRows stack).head?.map Row.rawScope) := aligned.2.2.2.symm.trans headMap
  have ordered := congrArg List.reverse same
  rw [← List.map_reverse, ← List.map_reverse] at ordered
  have lookup := congrArg (fun heads => heads.getD event none) ordered
  calc
    fullWord (words.heads.reverse.getD event 65535) =
        (words.heads.reverse.map fullWord).getD event none :=
      (mapped_head_lookup_uses_the_same_default words.heads.reverse fullWord event 65535).symm
    _ = (final.trace.savedStacks.reverse.map
        (fun stack => (rollRows stack).head?.map Row.rawScope)).getD event none := lookup
    _ = (rollRows (final.trace.savedStacks.reverse.getD event [])).head?.map Row.rawScope :=
      mapped_head_lookup_uses_the_same_default final.trace.savedStacks.reverse
        (fun stack => (rollRows stack).head?.map Row.rawScope) event []

theorem actual_shared_word_iterator_reads_back_the_complete_saved_roll_chain
    (rolls : Nat → Bool) (final : LiteralTraceState) (words : WordPointers)
    (actions : List TraceAction)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runWordTrace initialLiteralTrace initialWords actions = some (final, words))
    (event : Nat) (inside : event < final.trace.savedStacks.length) :
    let chain := rollRows (final.trace.savedStacks.reverse.getD event [])
    follow (actualFullParent words) chain.length
      (fullWord (words.heads.reverse.getD event 65535)) = some (chain.map Row.rawScope) := by
  have saved : final.trace.savedStacks.reverse.getD event [] ∈ final.trace.savedStacks := by
    apply List.mem_reverse.mp
    exact bounded_finite_lookup_is_a_member final.trace.savedStacks.reverse event []
      (by simpa only [List.length_reverse] using inside)
  have links := actual_shared_words_reconstruct_every_saved_roll_parent_chain
    rolls final words actions pushValid distinct accepted (final.trace.savedStacks.reverse.getD event []) saved
  rw [the_actual_recorded_word_head_decodes_to_the_actual_saved_chain_head
    rolls final words actions pushValid distinct accepted event]
  exact finite_parent_readback_is_the_constructed_chain (actualFullParent words)
    (rollRows (final.trace.savedStacks.reverse.getD event [])) links

theorem finite_actual_word_execution_preserves_the_whole_word_domain
    (rolls : Nat → Bool) (state result : LiteralTraceState) (words resultWords : WordPointers)
    (actions : List TraceAction) (valid : ValidWords words)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (accepted : runWordTrace state words actions = some (result, resultWords)) :
    ValidWords resultWords := by
  induction actions generalizing state words with
  | nil =>
    have same : (state, words) = (result, resultWords) := Option.some.inj accepted
    cases same
    exact valid
  | cons action rest inductionHypothesis =>
    cases stepped : literalTraceStep state action with
    | none => simp only [runWordTrace, stepped, reduceCtorEq] at accepted
    | some next =>
      have currentValid : ∀ frame, action = .push frame → FrameValid rolls frame := by
        intro frame same
        exact pushValid frame (by rw [same]; exact List.Mem.head _)
      have nextValid := each_actual_word_step_preserves_the_accepted_domain
        rolls words state.trace.stack action valid currentValid
      have suffix : runWordTrace next (wordStep words state.trace.stack action) rest =
          some (result, resultWords) := by
        simpa only [runWordTrace, stepped] using accepted
      exact inductionHypothesis next (wordStep words state.trace.stack action) nextValid
        (fun frame member => pushValid frame (List.Mem.tail action member)) suffix

theorem accepted_actual_word_execution_keeps_every_runtime_word_valid
    (rolls : Nat → Bool) (result : LiteralTraceState) (words : WordPointers)
    (actions : List TraceAction)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (accepted : runWordTrace initialLiteralTrace initialWords actions = some (result, words)) :
    ValidWords words :=
  finite_actual_word_execution_preserves_the_whole_word_domain rolls initialLiteralTrace result
    initialWords words actions initial_word_state_has_only_accepted_words pushValid accepted

open ConstructiveScopeCodec (AcceptedWord wordDecode)

def rawWordFollow (parents : Nat → UInt16) : Nat → UInt16 → Option (List UInt16)
  | 0, head =>
    match rawIteratorStep parents head with
    | none => some []
    | some _ => none
  | fuel + 1, head =>
    match rawIteratorStep parents head with
    | none => some []
    | some (key, next) => (rawWordFollow parents fuel next).map (fun rest => key :: rest)

theorem the_literal_raw_word_iterator_and_its_key_view_have_the_same_finite_execution
    (words : WordPointers) (valid : ValidWords words) (fuel : Nat)
    (head : UInt16) (accepted : AcceptedWord head) :
    rawWordFollow words.parents fuel head = follow (actualFullParent words) fuel (fullWord head) := by
  induction fuel generalizing head with
  | zero =>
    rcases accepted with absent | small
    · simp only [rawWordFollow, rawIteratorStep, fullWord, wordDecode, absent, ↓reduceIte,
        Option.map_none, follow]
    · have notAbsent : head.toNat ≠ 65535 := by omega
      simp only [rawWordFollow, rawIteratorStep, fullWord, wordDecode, notAbsent, ↓reduceIte,
        Option.map_some, follow]
  | succ fuel inductionHypothesis =>
    rcases accepted with absent | small
    · simp only [rawWordFollow, rawIteratorStep, fullWord, wordDecode, absent, ↓reduceIte,
        Option.map_none, follow]
    · have notAbsent : head.toNat ≠ 65535 := by omega
      have literal := ConstructiveScopeCodec.literal_u16_roll_constructor_is_add head.toNat small
      have key : ((1 : UInt16) <<< 13) ||| head = rollEncode head.toNat := by
        simpa only [UInt16.ofNat_toNat, rollEncode] using literal
      have headView : fullWord head = some (rollEncode head.toNat) := by
        simp only [fullWord, wordDecode, notAbsent, ↓reduceIte, Option.map_some]
      have parentView : actualFullParent words (rollEncode head.toNat) =
          fullWord (words.parents head.toNat) := by
        simp only [actualFullParent,
          bounded_roll_ordinal_round_trips_without_losing_kind head.toNat small]
      simp only [rawWordFollow, rawIteratorStep, notAbsent, ↓reduceIte, key, headView,
        follow, parentView, inductionHypothesis (words.parents head.toNat) (valid.1 head.toNat)]
      cases follow (actualFullParent words) fuel (fullWord (words.parents head.toNat)) <;> rfl

theorem the_actual_saved_head_word_is_accepted
    (words : WordPointers) (valid : ValidWords words) (event : Nat) :
    AcceptedWord (words.heads.reverse.getD event 65535) := by
  have every : ∀ word ∈ words.heads.reverse, AcceptedWord word := by
    intro word member
    exact valid.2.2.2 word (List.mem_reverse.mp member)
  generalize words.heads.reverse = heads at every ⊢
  induction heads generalizing event with
  | nil => exact Or.inl rfl
  | cons head rest inductionHypothesis =>
    cases event with
    | zero => exact every head (List.Mem.head _)
    | succ event =>
      exact inductionHypothesis event (fun word member => every word (List.Mem.tail head member))

theorem the_literal_raw_word_loop_reads_back_the_complete_saved_roll_chain
    (rolls : Nat → Bool) (final : LiteralTraceState) (words : WordPointers)
    (actions : List TraceAction)
    (pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runWordTrace initialLiteralTrace initialWords actions = some (final, words))
    (event : Nat) (inside : event < final.trace.savedStacks.length) :
    let chain := rollRows (final.trace.savedStacks.reverse.getD event [])
    rawWordFollow words.parents chain.length (words.heads.reverse.getD event 65535) =
      some (chain.map Row.rawScope) := by
  have valid := accepted_actual_word_execution_keeps_every_runtime_word_valid
    rolls final words actions pushValid accepted
  dsimp only
  rw [the_literal_raw_word_iterator_and_its_key_view_have_the_same_finite_execution
    words valid _ _ (the_actual_saved_head_word_is_accepted words valid event)]
  exact actual_shared_word_iterator_reads_back_the_complete_saved_roll_chain
    rolls final words actions pushValid distinct accepted event inside

open MarkerQueryHoist

def rawHardEdge (precedes : Bool) (markers : List RawMarker) (before after : Nat)
    (words : WordPointers) (fuel : Nat) (head : UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) : Result Bool :=
  if precedes then
    match rawWordFollow words.parents fuel head with
    | none => .error .invariant
    | some keys =>
      match restoreRows bounds keys with
      | none => .error .invariant
      | some rows => hardEdge true markers before after rows
  else .ok false

theorem false_precedence_preserves_the_complete_raw_word_path
    (markers : List RawMarker) (before after : Nat) (rows : List Row)
    (words : WordPointers) (fuel : Nat) (head : UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) :
    hardEdge false markers before after rows =
      rawHardEdge false markers before after words fuel head bounds := rfl

theorem the_validated_raw_word_query_has_exactly_the_full_key_query_result
    (precedes : Bool) (markers : List RawMarker) (before after : Nat)
    (words : WordPointers) (fuel : Nat) (head : UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) (valid : ValidWords words)
    (accepted : AcceptedWord head) :
    rawHardEdge precedes markers before after words fuel head bounds =
      indexedHardEdge precedes markers before after (actualFullParent words) fuel
        (fullWord head) bounds := by
  cases precedes with
  | false => rfl
  | true =>
    simp only [rawHardEdge, indexedHardEdge, ↓reduceIte,
      the_literal_raw_word_iterator_and_its_key_view_have_the_same_finite_execution
        words valid fuel head accepted]
    rfl

end Hibana.NullableHardEdgeAncestors.WordRefinement
namespace Hibana.NullableHardEdgeAncestors.WordRefinement
open PositiveEntryRollIndex
open MarkerQueryHoist

theorem every_actual_primary_opening_supplies_the_word_pointer_frame_fields
    (consumed tail : List RawMarker) (keys : Nat → UInt16)
    (rolls : Nat → Bool) (ranges : Nat → RangeState)
    (valid : ScopesValid (consumed ++ tail))
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (slot : Nat) (opened : slot ∈ consumed.filterMap (primarySlot literalSlotOf ranges)) :
    FrameValid rolls (slotFrame keys rolls ranges slot) := by
  obtain ⟨marker, member, selected⟩ := List.mem_filterMap.mp opened
  have whole : marker ∈ consumed ++ tail := List.mem_append.mpr (Or.inl member)
  have fields := (primary_selection_reads_the_final_slot_start literalSlotOf ranges marker slot).mp selected
  have key := sameKey marker whole slot fields.1
  have ordinal : rollDecode marker.rawScope = slot := by
    have found := fields.1
    unfold literalSlotOf at found
    split at found
    · cases found
    · exact Option.some.inj found
  have small : slot < 8192 := by
    rw [← ordinal]
    exact Nat.mod_lt _ (by decide)
  have frameKey : (rowOfFrame (slotFrame keys rolls ranges slot)).rawScope = keys slot := by
    rw [actual_full_key_slot_frame_projects_to_the_same_query_row]
    rfl
  have exactSlot : frameSlot (slotFrame keys rolls ranges slot) = slot := by
    unfold frameSlot
    rw [frameKey, ← key]
    exact ordinal
  refine ⟨?_, ?_, ?_⟩
  · simpa only [exactSlot] using small
  · change rolls slot = rolls (frameSlot (slotFrame keys rolls ranges slot))
    rw [exactSlot]
  · intro roll
    change rolls slot = true at roll
    obtain ⟨scope, decoded⟩ := valid marker whole
    have rawGate : rollGate ⟨marker.rawScope⟩ = .ok true := by
      simpa only [roll] using sameKind marker whole slot fields.1
    have rawSame := decoded_scope_keeps_full_raw marker.rawScope scope decoded
    have gate : rollGate scope = .ok true := by simpa only [rollGate, rawSame] using rawGate
    have encoded := a_decoded_roll_reconstructs_its_exact_query_key marker.rawScope scope decoded gate
    rw [frameKey, exactSlot, ← key, ← ordinal]
    exact encoded.symm

/-- The terminal query starts from the actual packed-word head and follows
the original shared u16 parent table. Its nullable bit remains the unchanged
first matching full-key enter. Every frame-word premise is derived from layout
and the constructor's actual primary openings, not supplied as an unrelated
assumption about the query result. -/
theorem accepted_byte_constructor_preserves_the_complete_actual_hard_edge_result
    (columnFits : Bool) (summary : LayoutSummary)
    (consumed tail : List RawMarker) (keys : Nat → UInt16)
    (rolls : Nat → Bool) (kinds : Nat → CtorKind)
    (ranges : Nat → RangeState) (present : List Nat)
    (batches : List (List Frame)) (actions : List TraceAction)
    (final : LiteralTraceState) (words : WordPointers) (before after : Nat)
    (layoutAccepted : layout columnFits (consumed ++ tail) = some summary)
    (passes : RealSlotPasses (consumed ++ tail) literalSlotOf kinds ranges)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (assigned : ∀ marker ∈ consumed ++ tail, ∀ slot, literalSlotOf marker.rawScope = some slot →
      (ranges slot).first ≠ absent → slot ∈ present)
    (sameCount : (consumed.filterMap (primarySlot literalSlotOf ranges)).length = present.length)
    (partition : batches.flatten =
      (consumed.filterMap (primarySlot literalSlotOf ranges)).map (slotFrame keys rolls ranges))
    (ordered : AtStartBatches 0 batches) (positive : PositiveFrames batches.flatten)
    (batchRun : buildBatchStacks 0 batches [] = some final.trace.savedStacks.reverse)
    (pushes : traceKeys actions =
      ((consumed.filterMap (primarySlot literalSlotOf ranges)).filter rolls).map keys)
    (actualOpenings : ∀ frame, .push frame ∈ actions →
      ∃ slot ∈ consumed.filterMap (primarySlot literalSlotOf ranges),
        frame = slotFrame keys rolls ranges slot)
    (wordRun : runWordTrace initialLiteralTrace initialWords actions = some (final, words))
    (inside : before < batches.length) (bounded : batches.length ≤ absent) :
    let chain := rollRows (final.trace.savedStacks.reverse.getD before [])
    hardEdge true (consumed ++ tail) before after
        (catalogue (consumed ++ tail) (tableBounds literalSlotOf ranges)) =
      rawHardEdge true (consumed ++ tail) before after words chain.length
        (words.heads.reverse.getD before 65535) (tableBounds literalSlotOf ranges) := by
  let chain := rollRows (final.trace.savedStacks.reverse.getD before [])
  have scopesValid := layout_success_validates_every_scope
    columnFits (consumed ++ tail) summary layoutAccepted
  have pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame := by
    intro frame member
    obtain ⟨slot, opened, same⟩ := actualOpenings frame member
    subst frame
    exact every_actual_primary_opening_supplies_the_word_pointer_frame_fields
      consumed tail keys rolls ranges scopesValid sameKey sameKind slot opened
  have aligned := accepted_actual_words_derive_the_complete_literal_execution_and_roll_refinement
    rolls final words actions pushValid wordRun
  have unchanged := accepted_literal_constructor_uses_its_actual_recorded_head_and_parents
    consumed tail keys rolls kinds ranges present batches actions final before after
    passes sameKey sameKind assigned sameCount partition ordered positive batchRun pushes
    aligned.1 inside bounded
  have distinct := actual_roll_push_trace_inherits_primary_distinctness
    consumed tail literalSlotOf keys rolls kinds ranges actions passes sameKey pushes
  have count := normal_batch_walk_records_one_stack_per_actual_event
    0 batches [] final.trace.savedStacks.reverse batchRun
  have eventInside : before < final.trace.savedStacks.length := by
    rw [List.length_reverse] at count
    omega
  have actualReadback := actual_shared_word_iterator_reads_back_the_complete_saved_roll_chain
    rolls final words actions pushValid distinct wordRun before eventInside
  have saved : final.trace.savedStacks.reverse.getD before [] ∈ final.trace.savedStacks := by
    apply List.mem_reverse.mp
    exact bounded_finite_lookup_is_a_member final.trace.savedStacks.reverse before [] (by omega)
  have links := every_saved_literal_chain_has_its_actual_pointer_links
    actions final distinct aligned.1 (final.trace.savedStacks.reverse.getD before []) saved
  have literalReadback : follow final.pointers.parents chain.length
      (final.pointers.heads.reverse.getD before none) = some (chain.map Row.rawScope) := by
    rw [actual_recorded_roll_head_is_the_saved_stack_head actions final distinct aligned.1 before]
    exact finite_parent_readback_is_the_constructed_chain final.pointers.parents chain links
  have sameQuery : indexedHardEdge true (consumed ++ tail) before after
      final.pointers.parents chain.length (final.pointers.heads.reverse.getD before none)
      (tableBounds literalSlotOf ranges) =
    indexedHardEdge true (consumed ++ tail) before after (actualFullParent words) chain.length
      (fullWord (words.heads.reverse.getD before 65535)) (tableBounds literalSlotOf ranges) := by
    change follow (actualFullParent words) chain.length
      (fullWord (words.heads.reverse.getD before 65535)) = some (chain.map Row.rawScope) at actualReadback
    simp only [indexedHardEdge, ↓reduceIte, literalReadback, actualReadback]
  have validWords := accepted_actual_word_execution_keeps_every_runtime_word_valid
    rolls final words actions pushValid wordRun
  have literalView := the_validated_raw_word_query_has_exactly_the_full_key_query_result
    true (consumed ++ tail) before after words chain.length
    (words.heads.reverse.getD before 65535) (tableBounds literalSlotOf ranges) validWords
    (the_actual_saved_head_word_is_accepted words validWords before)
  exact (unchanged.trans sameQuery).trans literalView.symm

end Hibana.NullableHardEdgeAncestors.WordRefinement
namespace Hibana.NullableHardEdgeAncestors.WordRefinement
open PositiveEntryRollIndex
open MarkerQueryHoist

theorem the_actual_guarded_getters_produce_the_same_complete_catalogue
    (columnFits : Bool) (markers : List RawMarker) (summary : LayoutSummary)
    (storedKind : Nat → Nat) (ranges : Nat → RangeState)
    (accepted : layout columnFits markers = some summary)
    (sameStoredKind : ∀ marker ∈ markers, marker.rawScope.toNat ≠ absent →
      storedKind (rollDecode marker.rawScope) = packedKind marker.rawScope) :
    catalogue markers (guardedRollBounds summary.extent storedKind ranges) =
      catalogue markers (tableBounds literalSlotOf ranges) := by
  have rowSame : ∀ marker ∈ markers,
      markerRow (guardedRollBounds summary.extent storedKind ranges) marker =
        markerRow (tableBounds literalSlotOf ranges) marker := by
    intro marker member
    by_cases selected : enterBit marker.tag = true ∧ rollGate ⟨marker.rawScope⟩ = .ok true
    · have boundsSame := selected_roll_passes_the_original_extent_and_kind_rechecks
        columnFits markers summary storedKind ranges accepted sameStoredKind marker member selected.2
      simp only [markerRow, selected, boundsSame]
    · simp only [markerRow, selected, ↓reduceIte]
  have congruent : ∀ (items : List RawMarker),
      (∀ marker ∈ items,
        markerRow (guardedRollBounds summary.extent storedKind ranges) marker =
          markerRow (tableBounds literalSlotOf ranges) marker) →
      items.filterMap (markerRow (guardedRollBounds summary.extent storedKind ranges)) =
        items.filterMap (markerRow (tableBounds literalSlotOf ranges)) := by
    intro items
    induction items with
    | nil => intro _; rfl
    | cons head rest inductionHypothesis =>
      intro same
      have first := same head (List.Mem.head _)
      have suffix := inductionHypothesis (fun marker member => same marker (List.Mem.tail head member))
      rw [List.filterMap_cons, List.filterMap_cons, first, suffix]
  exact congruent markers rowSame

/-- Normal accepted compact construction satisfies the physical extent/kind
checks for every original selected marker and for every restored ancestor.
This is the candidate optimization's complete guarded, raw-word result theorem.
The original false-precedence and absent-column branches are separate lemmas. -/
theorem accepted_guarded_byte_constructor_preserves_the_complete_raw_hard_edge_result
    (columnFits : Bool) (summary : LayoutSummary)
    (consumed tail : List RawMarker) (keys : Nat → UInt16)
    (rolls : Nat → Bool) (kinds : Nat → CtorKind) (storedKind : Nat → Nat)
    (ranges : Nat → RangeState) (present : List Nat)
    (batches : List (List Frame)) (actions : List TraceAction)
    (final : LiteralTraceState) (words : WordPointers) (before after : Nat)
    (layoutAccepted : layout columnFits (consumed ++ tail) = some summary)
    (passes : RealSlotPasses (consumed ++ tail) literalSlotOf kinds ranges)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (sameStoredKind : ∀ marker ∈ consumed ++ tail, marker.rawScope.toNat ≠ absent →
      storedKind (rollDecode marker.rawScope) = packedKind marker.rawScope)
    (assigned : ∀ marker ∈ consumed ++ tail, ∀ slot, literalSlotOf marker.rawScope = some slot →
      (ranges slot).first ≠ absent → slot ∈ present)
    (sameCount : (consumed.filterMap (primarySlot literalSlotOf ranges)).length = present.length)
    (partition : batches.flatten =
      (consumed.filterMap (primarySlot literalSlotOf ranges)).map (slotFrame keys rolls ranges))
    (ordered : AtStartBatches 0 batches) (positive : PositiveFrames batches.flatten)
    (batchRun : buildBatchStacks 0 batches [] = some final.trace.savedStacks.reverse)
    (pushes : traceKeys actions =
      ((consumed.filterMap (primarySlot literalSlotOf ranges)).filter rolls).map keys)
    (actualOpenings : ∀ frame, .push frame ∈ actions →
      ∃ slot ∈ consumed.filterMap (primarySlot literalSlotOf ranges),
        frame = slotFrame keys rolls ranges slot)
    (wordRun : runWordTrace initialLiteralTrace initialWords actions = some (final, words))
    (inside : before < batches.length) (bounded : batches.length ≤ absent) :
    let chain := rollRows (final.trace.savedStacks.reverse.getD before [])
    hardEdge true (consumed ++ tail) before after
        (catalogue (consumed ++ tail) (guardedRollBounds summary.extent storedKind ranges)) =
      rawHardEdge true (consumed ++ tail) before after words chain.length
        (words.heads.reverse.getD before 65535) (guardedRollBounds summary.extent storedKind ranges) := by
  let chain := rollRows (final.trace.savedStacks.reverse.getD before [])
  have coreResult := accepted_byte_constructor_preserves_the_complete_actual_hard_edge_result
    columnFits summary consumed tail keys rolls kinds ranges present batches actions final words before after
    layoutAccepted passes sameKey sameKind assigned sameCount partition ordered positive batchRun pushes
    actualOpenings wordRun inside bounded
  have scopesValid := layout_success_validates_every_scope
    columnFits (consumed ++ tail) summary layoutAccepted
  have pushValid : ∀ frame, .push frame ∈ actions → FrameValid rolls frame := by
    intro frame member
    obtain ⟨slot, opened, same⟩ := actualOpenings frame member
    subst frame
    exact every_actual_primary_opening_supplies_the_word_pointer_frame_fields
      consumed tail keys rolls ranges scopesValid sameKey sameKind slot opened
  have distinct := actual_roll_push_trace_inherits_primary_distinctness
    consumed tail literalSlotOf keys rolls kinds ranges actions passes sameKey pushes
  have count := normal_batch_walk_records_one_stack_per_actual_event
    0 batches [] final.trace.savedStacks.reverse batchRun
  have eventInside : before < final.trace.savedStacks.length := by
    rw [List.length_reverse] at count
    omega
  have readback := the_literal_raw_word_loop_reads_back_the_complete_saved_roll_chain
    rolls final words actions pushValid distinct wordRun before eventInside
  change rawWordFollow words.parents chain.length (words.heads.reverse.getD before 65535) =
    some (chain.map Row.rawScope) at readback
  have counted := real_prefix_coverage_equates_all_relevant_catalogue_members
    consumed tail literalSlotOf keys rolls kinds ranges present before batches.length passes
    sameKey sameKind assigned sameCount inside bounded
  have swept := normal_event_batches_derive_the_complete_roll_membership
    batches final.trace.savedStacks.reverse before ordered positive batchRun inside
  have complete : CompleteAncestors
      (catalogue (consumed ++ tail) (tableBounds literalSlotOf ranges)) chain before := by
    intro row
    have membership := swept row
    rw [partition] at membership
    exact membership.trans (counted row).symm
  have contained : ∀ row ∈ chain,
      row ∈ catalogue (consumed ++ tail) (tableBounds literalSlotOf ranges) :=
    fun row member => ((complete row).mp member).1
  have plainRestored : restoreRows (tableBounds literalSlotOf ranges) (chain.map Row.rawScope) = some chain := by
    apply restoring_the_same_indexed_bounds_recovers_every_chain_row
    intro row member
    exact selected_catalogue_rows_keep_their_exact_bounds_lookup
      (consumed ++ tail) (tableBounds literalSlotOf ranges) row (contained row member)
  have guardedRestored := guarded_bounds_restore_the_same_complete_catalogue_chain
    columnFits (consumed ++ tail) summary storedKind ranges layoutAccepted sameStoredKind chain contained
  have sameCatalogue := the_actual_guarded_getters_produce_the_same_complete_catalogue
    columnFits (consumed ++ tail) summary storedKind ranges layoutAccepted sameStoredKind
  dsimp only
  rw [sameCatalogue]
  apply coreResult.trans
  change rawHardEdge true (consumed ++ tail) before after words chain.length
      (words.heads.reverse.getD before 65535) (tableBounds literalSlotOf ranges) =
    rawHardEdge true (consumed ++ tail) before after words chain.length
      (words.heads.reverse.getD before 65535) (guardedRollBounds summary.extent storedKind ranges)
  simp only [rawHardEdge, ↓reduceIte, readback, plainRestored, guardedRestored]

end Hibana.NullableHardEdgeAncestors.WordRefinement
