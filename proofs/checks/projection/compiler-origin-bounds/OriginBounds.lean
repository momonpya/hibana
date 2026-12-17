import Std

/-! Construction-only common receive credit with the original exact fallback.
The proof observes the unchanged union/find roots and source Seq/Par permission
flow. Resource guards and exact compatible-path search remain explicit. -/
namespace Hibana.OriginBounds

structure State where
  root : Nat → Nat
  seeded : Nat → Bool

structure Valid (state : State) : Prop where
  fixed : ∀ actor, state.root (state.root actor) = state.root actor
  componentSeed : ∀ first last, state.root first = state.root last →
    state.seeded first = state.seeded last

structure Below (lower upper : State) : Prop where
  connected : ∀ first last, lower.root first = lower.root last →
    upper.root first = upper.root last
  seeded : ∀ actor, lower.seeded actor = true → upper.seeded actor = true

theorem below_refl (state : State) : Below state state :=
  ⟨fun _ _ same => same, fun _ marked => marked⟩

theorem below_trans {first middle last : State}
    (left : Below first middle) (right : Below middle last) : Below first last :=
  ⟨fun a b same => right.connected a b (left.connected a b same),
   fun a marked => right.seeded a (left.seeded a marked)⟩

def initial : State := ⟨id, fun _ => false⟩

theorem initial_valid : Valid initial := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

def mergedRoot (left right current : Nat) : Nat :=
  if current = left ∨ current = right then min left right else current

theorem minimum_is_a_root (left right : Nat) :
    min left right = left ∨ min left right = right := by
  rcases Nat.le_total left right with ordered | ordered
  · exact .inl (Nat.min_eq_left ordered)
  · exact .inr (Nat.min_eq_right ordered)

theorem merged_roots_equal_iff (left right first last : Nat) :
    mergedRoot left right first = mergedRoot left right last ↔
      first = last ∨
        ((first = left ∨ first = right) ∧ (last = left ∨ last = right)) := by
  have minimum := minimum_is_a_root left right
  by_cases firstMember : first = left ∨ first = right
  · by_cases lastMember : last = left ∨ last = right
    · simp only [mergedRoot, if_pos firstMember, if_pos lastMember]
      exact ⟨fun _ => .inr ⟨firstMember, lastMember⟩, fun _ => True.intro⟩
    · simp only [mergedRoot, if_pos firstMember, if_neg lastMember]
      constructor
      · intro equal
        apply False.elim
        apply lastMember
        rw [← equal]
        exact minimum
      · intro equal
        rcases equal with same | members
        · exact False.elim (lastMember (same ▸ firstMember))
        · exact False.elim (lastMember members.2)
  · by_cases lastMember : last = left ∨ last = right
    · simp only [mergedRoot, if_neg firstMember, if_pos lastMember]
      constructor
      · intro equal
        apply False.elim
        apply firstMember
        rw [equal]
        exact minimum
      · intro equal
        rcases equal with same | members
        · exact False.elim (firstMember (same.symm ▸ lastMember))
        · exact False.elim (firstMember members.1)
    · simp only [mergedRoot, if_neg firstMember, if_neg lastMember]
      exact ⟨Or.inl, fun equal => equal.elim id (fun members => False.elim (firstMember members.1))⟩

structure Event where
  row : Nat
  sender : Nat
  receiver : Nat
  seed : Bool

def joins (state : State) (event : Event) (actor : Nat) : Prop :=
  state.root actor = state.root event.sender ∨
    state.root actor = state.root event.receiver

instance (state : State) (event : Event) (actor : Nat) :
    Decidable (joins state event actor) := by unfold joins; infer_instance

def join (state : State) (event : Event) : State where
  root actor := mergedRoot (state.root event.sender) (state.root event.receiver)
    (state.root actor)
  seeded actor := if joins state event actor then
    event.seed || state.seeded event.sender || state.seeded event.receiver
    else state.seeded actor

theorem join_connected_iff (state : State) (event : Event) (first last : Nat) :
    (join state event).root first = (join state event).root last ↔
      state.root first = state.root last ∨
        (joins state event first ∧ joins state event last) :=
  merged_roots_equal_iff _ _ _ _

theorem join_preserves_connections (state : State) (event : Event)
    (first last : Nat) (same : state.root first = state.root last) :
    (join state event).root first = (join state event).root last :=
  (join_connected_iff state event first last).mpr (.inl same)

theorem joins_respects_connections (state : State) (event : Event)
    (first last : Nat) (same : state.root first = state.root last) :
    joins state event first ↔ joins state event last := by
  unfold joins
  rw [same]

theorem join_preserves_seed (state : State) (valid : Valid state)
    (event : Event) (actor : Nat) (marked : state.seeded actor = true) :
    (join state event).seeded actor = true := by
  by_cases member : joins state event actor
  · simp only [join, if_pos member, Bool.or_eq_true]
    rcases member with left | right
    · exact .inl (.inr ((valid.componentSeed actor event.sender left).symm.trans marked))
    · exact .inr ((valid.componentSeed actor event.receiver right).symm.trans marked)
  · simp only [join, if_neg member]
    exact marked

theorem join_is_inflationary (state : State) (valid : Valid state) (event : Event) :
    Below state (join state event) :=
  ⟨join_preserves_connections state event, join_preserves_seed state valid event⟩

theorem join_valid (state : State) (valid : Valid state) (event : Event) :
    Valid (join state event) := by
  constructor
  · intro actor
    by_cases member : joins state event actor
    · unfold joins at member
      have minimum := minimum_is_a_root (state.root event.sender) (state.root event.receiver)
      have fixedMinimum :
          state.root (min (state.root event.sender) (state.root event.receiver)) =
            min (state.root event.sender) (state.root event.receiver) := by
        rcases minimum with left | right
        · rw [left]
          exact valid.fixed event.sender
        · rw [right]
          exact valid.fixed event.receiver
      simp only [join, mergedRoot, if_pos member, fixedMinimum, if_pos minimum]
    · unfold joins at member
      simp only [join, mergedRoot, if_neg member, valid.fixed actor]
  · intro first last same
    rcases (join_connected_iff state event first last).mp same with old | members
    · have sameMember := joins_respects_connections state event first last old
      by_cases member : joins state event first
      · simp only [join, if_pos member, if_pos (sameMember.mp member)]
      · simp only [join, if_neg member, if_neg (fun next => member (sameMember.mpr next))]
        exact valid.componentSeed first last old
    · simp only [join, if_pos members.1, if_pos members.2]

def rustRootUpdate (left right current : Nat) : Nat :=
  if left < right then
    if current = right then left else current
  else
    if current = left then right else current

theorem rust_minimum_parent_update_matches_the_modeled_union
    (left right current : Nat) :
    rustRootUpdate left right current = mergedRoot left right current := by
  by_cases ordered : left < right
  · simp only [rustRootUpdate, if_pos ordered, mergedRoot,
      Nat.min_eq_left (Nat.le_of_lt ordered)]
    by_cases sameRight : current = right
    · rw [if_pos sameRight, if_pos (.inr sameRight)]
    · rw [if_neg sameRight]
      by_cases sameLeft : current = left
      · rw [if_pos (.inl sameLeft), sameLeft]
      · exact (if_neg (fun member => member.elim sameLeft sameRight)).symm
  · have orderedReverse : right ≤ left := Nat.le_of_not_gt ordered
    simp only [rustRootUpdate, if_neg ordered, mergedRoot,
      Nat.min_eq_right orderedReverse]
    by_cases sameLeft : current = left
    · rw [if_pos sameLeft, if_pos (.inl sameLeft)]
    · rw [if_neg sameLeft]
      by_cases sameRight : current = right
      · rw [if_pos (.inr sameRight), sameRight]
      · exact (if_neg (fun member => member.elim sameLeft sameRight)).symm

theorem merged_root_is_the_new_root_iff (left right current : Nat) :
    mergedRoot left right current = min left right ↔
      current = left ∨ current = right := by
  by_cases member : current = left ∨ current = right
  · simp only [mergedRoot, if_pos member]
    exact ⟨fun _ => member, fun _ => True.intro⟩
  · simp only [mergedRoot, if_neg member]
    constructor
    · intro equal
      rw [equal]
      exact minimum_is_a_root left right
    · exact fun impossible => False.elim (member impossible)

/-- Only the chosen root cell is overwritten; old nonroot seed cells can
contain arbitrary bits because every observation reads through a root. -/
def rustSeedUpdate (old : Nat → Bool) (left right : Nat) (fresh : Bool) (root : Nat) : Bool :=
  if root = min left right then fresh || old left || old right else old root

theorem rust_root_seed_write_matches_the_modeled_actor_seed
    (roots : Nat → Nat) (old : Nat → Bool) (event : Event) (actor : Nat) :
    rustSeedUpdate old (roots event.sender) (roots event.receiver) event.seed
        (mergedRoot (roots event.sender) (roots event.receiver) (roots actor)) =
      (join ⟨roots, fun current => old (roots current)⟩ event).seeded actor := by
  by_cases member : roots actor = roots event.sender ∨ roots actor = roots event.receiver
  · have rootAt := (merged_root_is_the_new_root_iff _ _ _).mpr member
    unfold rustSeedUpdate
    rw [if_pos rootAt]
    exact (if_pos member).symm
  · have notRoot : mergedRoot (roots event.sender) (roots event.receiver) (roots actor) ≠
        min (roots event.sender) (roots event.receiver) := by
      intro equal
      exact member ((merged_root_is_the_new_root_iff _ _ _).mp equal)
    unfold rustSeedUpdate
    rw [if_neg notRoot]
    have sameRoot : mergedRoot (roots event.sender) (roots event.receiver) (roots actor) = roots actor :=
      if_neg member
    rw [sameRoot]
    exact (if_neg member).symm

def fold : List Event → State → State
  | [], state => state
  | event :: rest, state => fold rest (join state event)

theorem fold_valid (events : List Event) (state : State) (valid : Valid state) :
    Valid (fold events state) := by
  induction events generalizing state with
  | nil => exact valid
  | cons event rest ih => exact ih _ (join_valid state valid event)

theorem fold_append (first last : List Event) (state : State) :
    fold (first ++ last) state = fold last (fold first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons event rest ih => exact ih (join state event)

theorem a_graph_suffix_preserves_every_existing_seed
    (events : List Event) (state : State) (valid : Valid state) : Below state (fold events state) := by
  induction events generalizing state with
  | nil => exact below_refl state
  | cons event rest ih =>
      exact below_trans (join_is_inflationary state valid event)
        (ih (join state event) (join_valid state valid event))

end Hibana.OriginBounds

namespace Hibana.PermissionBounds
open OriginBounds

abbrev Marks := Nat → Bool

def Includes (lower upper : Marks) : Prop :=
  ∀ actor, lower actor = true → upper actor = true

def empty : Marks := fun _ => false

def merge (left right : Marks) : Marks := fun actor => left actor || right actor

inductive Visit where
  | send (event : Event) (credit : Bool)
  | seq (left right : Visit)
  | par (left right : Visit)
  | roll (body : Visit)

def Visit.rows : Visit → List (Event × Bool)
  | .send event credit => [(event, credit)]
  | .seq left right | .par left right => left.rows ++ right.rows
  | .roll body => body.rows

def Visit.events (visit : Visit) : List Event := visit.rows.map Prod.fst

structure Needs where
  send : Event → Bool
  receive : Event → Bool → Bool

def exactNeeds (state : State) : Needs :=
  ⟨fun event => state.seeded event.sender, fun event _ => state.seeded event.sender⟩

def receive (marks : Marks) (event : Event) (needed : Bool) : Marks := fun actor =>
  if needed && (actor == event.receiver) then true else marks actor

def Authorized (owner : Nat) (guard incoming : Marks) (event : Event) : Prop :=
  event.sender = owner ∨ incoming event.sender = true ∨ guard event.sender = true

/-- Selected-path form of the unchanged permission scan. A receive is added
only after that event's send check. Par starts both children with the same
incoming set and joins their receives only afterwards. Guard is the actual
unchanged resource-guard answer for this path, not a new resource grant. -/
inductive Permits (owner : Nat) (guard : Marks) (needs : Needs) :
    Visit → Marks → Marks → Prop where
  | send (event : Event) (credit : Bool) (incoming : Marks)
      (allowed : needs.send event = true → Authorized owner guard incoming event) :
      Permits owner guard needs (.send event credit) incoming
        (receive incoming event (needs.receive event credit))
  | seq {left right before middle after}
      (first : Permits owner guard needs left before middle)
      (last : Permits owner guard needs right middle after) :
      Permits owner guard needs (.seq left right) before after
  | par {left right before leftAfter rightAfter}
      (first : Permits owner guard needs left before leftAfter)
      (last : Permits owner guard needs right before rightAfter) :
      Permits owner guard needs (.par left right) before (merge leftAfter rightAfter)
  | roll {body before after} (inner : Permits owner guard needs body before after) :
      Permits owner guard needs (.roll body) before after

def CacheSound (cached guard : Marks) : Prop := Includes cached guard

/-- A true cached guard is only a memoized successful exact guard answer.
Receiving an actual permission can skip an oracle call without making a
cached bit an independent source of authority. -/
theorem cached_guard_acceptance_is_exact_authority
    (owner : Nat) (guard incoming cached : Marks) (event : Event)
    (sound : CacheSound cached guard) :
    (event.sender = owner ∨ incoming event.sender = true ∨
      cached event.sender = true ∨ guard event.sender = true) ↔
      Authorized owner guard incoming event := by
  constructor
  · intro accepted
    rcases accepted with owns | informed | memoized | checked
    · exact .inl owns
    · exact .inr (.inl informed)
    · exact .inr (.inr (sound event.sender memoized))
    · exact .inr (.inr checked)
  · intro accepted
    rcases accepted with owns | informed | checked
    · exact .inl owns
    · exact .inr (.inl informed)
    · exact .inr (.inr (.inr checked))

theorem successful_guard_insert_preserves_the_cache_contract
    (cached guard : Marks) (actor : Nat) (sound : CacheSound cached guard)
    (checked : guard actor = true) :
    CacheSound (fun current => if current = actor then true else cached current) guard := by
  intro current marked
  change (if current = actor then true else cached current) = true at marked
  split at marked
  next same => simpa only [same] using checked
  next _ => exact sound current marked

def positiveOrExact (concrete shortcut exact : Bool) : Bool :=
  if concrete && shortcut then true else exact

theorem every_nonpositive_result_keeps_the_exact_fallback
    (concrete exact : Bool) : positiveOrExact concrete false exact = exact := by
  cases concrete <;> rfl

theorem conditional_actor_references_keep_the_exact_fallback
    (shortcut exact : Bool) : positiveOrExact false shortcut exact = exact := rfl

end Hibana.PermissionBounds

namespace Hibana.AllOriginPermission
open OriginBounds PermissionBounds

def allRows : Needs := ⟨fun _ => true, fun _ _ => true⟩

def componentRows (component : Marks) : Needs :=
  ⟨fun event => component event.sender, fun event _ => component event.sender⟩

def WireClosed (component : Marks) (visit : Visit) : Prop :=
  ∀ event credit, (event, credit) ∈ visit.rows →
    component event.sender = component event.receiver

/-- Only actors in the actual required component need their incoming credit
preserved. Receives into all other actors are irrelevant to those sends. -/
def IncludesOn (component lower upper : Marks) : Prop :=
  ∀ actor, component actor = true → lower actor = true → upper actor = true

theorem every_actual_wire_is_connected_in_the_final_graph
    (events : List Event) (state : State) (valid : Valid state)
    (event : Event) (member : event ∈ events) :
    (fold events state).root event.sender = (fold events state).root event.receiver := by
  induction events generalizing state with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
      rcases List.mem_cons.mp member with same | later
      · subst event
        have joined : (join state first).root first.sender = (join state first).root first.receiver :=
          (join_connected_iff state first first.sender first.receiver).mpr
            (.inr ⟨Or.inl rfl, Or.inr rfl⟩)
        exact (a_graph_suffix_preserves_every_existing_seed rest
          (join state first) (join_valid state valid first)).connected _ _ joined
      · exact ih (join state first) (join_valid state valid first) later

theorem the_exact_needed_mask_agrees_across_every_actual_wire
    (visit : Visit) (state : State) (valid : Valid state) :
    WireClosed (fold visit.events state).seeded visit := by
  intro event credit member
  have eventMember : event ∈ visit.events :=
    List.mem_map.mpr ⟨(event, credit), member, rfl⟩
  exact (fold_valid visit.events state valid).componentSeed _ _
    (every_actual_wire_is_connected_in_the_final_graph visit.events state valid event eventMember)

theorem a_receive_into_a_needed_actor_is_itself_an_exact_needed_message
    (component : Marks) (visit : Visit) (closed : WireClosed component visit)
    (event : Event) (credit : Bool) (member : (event, credit) ∈ visit.rows)
    (needed : component event.receiver = true) : component event.sender = true :=
  (closed event credit member).trans needed

theorem recording_an_extra_receive_preserves_every_needed_actor_credit
    (component before actualBefore : Marks) (event : Event)
    (closed : component event.sender = component event.receiver)
    (included : IncludesOn component before actualBefore) :
    IncludesOn component (receive before event true)
      (receive actualBefore event (component event.sender)) := by
  intro actor needed received
  unfold receive at received ⊢
  split at received
  next matched =>
    have endpoint := (Bool.and_eq_true_iff.mp matched).2
    have same : actor = event.receiver := by
      simpa only [Nat.beq_eq_true_eq] using endpoint
    have receiverNeeded : component event.receiver = true := by
      rw [←same]
      exact needed
    have senderNeeded := closed.trans receiverNeeded
    rw [if_pos (Bool.and_eq_true_iff.mpr ⟨senderNeeded, endpoint⟩)]
  next _ =>
    split
    next _ => rfl
    next _ => exact included actor needed received

theorem independent_parallel_receive_joins_preserve_needed_actor_credit
    (component first second third fourth : Marks)
    (left : IncludesOn component first third) (right : IncludesOn component second fourth) :
    IncludesOn component (merge first second) (merge third fourth) := by
  intro actor needed received
  rcases Bool.or_eq_true_iff.mp received with inLeft | inRight
  · exact Bool.or_eq_true_iff.mpr (.inl (left actor needed inLeft))
  · exact Bool.or_eq_true_iff.mpr (.inr (right actor needed inRight))

/-- An all-row success does not lend an outside-component receive to a needed
sender: such a receive necessarily has a needed originating Send. This
induction retains the actual source's parallel boundaries and its guard
predicate; it never replaces Par with a serialized event list. -/
theorem all_row_permission_projects_to_every_wire_closed_component
    {owner guard visit before after}
    (accepted : Permits owner guard allRows visit before after)
    (component : Marks) (closed : WireClosed component visit)
    (actualBefore : Marks) (included : IncludesOn component before actualBefore) :
    ∃ actualAfter, Permits owner guard (componentRows component) visit actualBefore actualAfter ∧
      IncludesOn component after actualAfter := by
  induction accepted generalizing actualBefore with
  | send event credit before allowed =>
      have wire := closed event credit (List.mem_singleton.mpr rfl)
      refine ⟨receive actualBefore event (component event.sender),
        .send event credit actualBefore ?_,
        recording_an_extra_receive_preserves_every_needed_actor_credit
          component before actualBefore event wire included⟩
      intro needed
      rcases allowed rfl with owns | received | guarded
      · exact .inl owns
      · exact .inr (.inl (included event.sender needed received))
      · exact .inr (.inr guarded)
  | @seq left right before middle after first last ihLeft ihRight =>
      have leftClosed : WireClosed component left :=
        fun event credit member => closed event credit (List.mem_append.mpr (.inl member))
      have rightClosed : WireClosed component right :=
        fun event credit member => closed event credit (List.mem_append.mpr (.inr member))
      obtain ⟨actualMiddle, firstAllowed, middleIncluded⟩ :=
        ihLeft leftClosed actualBefore included
      obtain ⟨actualAfter, lastAllowed, afterIncluded⟩ :=
        ihRight rightClosed actualMiddle middleIncluded
      exact ⟨actualAfter, .seq firstAllowed lastAllowed, afterIncluded⟩
  | @par left right before leftAfter rightAfter first last ihLeft ihRight =>
      have leftClosed : WireClosed component left :=
        fun event credit member => closed event credit (List.mem_append.mpr (.inl member))
      have rightClosed : WireClosed component right :=
        fun event credit member => closed event credit (List.mem_append.mpr (.inr member))
      obtain ⟨actualLeft, firstAllowed, leftIncluded⟩ :=
        ihLeft leftClosed actualBefore included
      obtain ⟨actualRight, lastAllowed, rightIncluded⟩ :=
        ihRight rightClosed actualBefore included
      exact ⟨merge actualLeft actualRight, .par firstAllowed lastAllowed,
        independent_parallel_receive_joins_preserve_needed_actor_credit
          component _ _ _ _ leftIncluded rightIncluded⟩
  | roll inner ih =>
      obtain ⟨actualAfter, actualAllowed, afterIncluded⟩ := ih closed actualBefore included
      exact ⟨actualAfter, .roll actualAllowed, afterIncluded⟩

theorem a_positive_all_row_check_accepts_only_exact_graph_permission
    {owner guard visit before after}
    (accepted : Permits owner guard allRows visit before after)
    (state : State) (valid : Valid state) :
    ∃ actualAfter, Permits owner guard (exactNeeds (fold visit.events state)) visit before actualAfter := by
  obtain ⟨actualAfter, allowed, _⟩ :=
    all_row_permission_projects_to_every_wire_closed_component accepted
      (fold visit.events state).seeded
      (the_exact_needed_mask_agrees_across_every_actual_wire visit state valid)
      before (fun _ _ marked => marked)
  exact ⟨actualAfter, allowed⟩

def AllRowsLegal (population : List Visit) (owner : Nat) (guards : Visit → Marks) : Prop :=
  ∀ visit, visit ∈ population → ∃ after, Permits owner (guards visit) allRows visit empty after

def ExactRowsLegal (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) : Prop :=
  ∀ visit, visit ∈ population →
    ∃ after, Permits owner (guards visit) (exactNeeds (fold visit.events state)) visit empty after

theorem successful_all_row_checks_preserve_every_selected_source_path
    (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) (valid : Valid state)
    (accepted : AllRowsLegal population owner guards) :
    ExactRowsLegal population owner guards state := by
  intro visit member
  obtain ⟨after, permitted⟩ := accepted visit member
  exact a_positive_all_row_check_accepts_only_exact_graph_permission permitted state valid

theorem every_exact_refusal_blocks_an_all_row_shortcut
    (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) (valid : Valid state)
    (rejected : ¬ExactRowsLegal population owner guards state) :
    ¬AllRowsLegal population owner guards := by
  intro accepted
  exact rejected (successful_all_row_checks_preserve_every_selected_source_path
    population owner guards state valid accepted)

/-- Unchanged boundaries: partial permission_prefix Ok(true) covers every
compatible selected source visit; the original exact path search decides that
same population. No unresolved guard or false shortcut is used as rejection.
The all-concrete guard can retain the exact old conditional-reference path. -/
theorem the_positive_all_row_attempt_with_exact_fallback_preserves_both_verdicts
    (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) (valid : Valid state) (concrete shortcut exact : Bool)
    (partialScanSound : shortcut = true → AllRowsLegal population owner guards)
    (exactSearch : exact = true ↔ ExactRowsLegal population owner guards state) :
    positiveOrExact concrete shortcut exact = exact := by
  unfold positiveOrExact
  split
  next admitted =>
    have attempted := (Bool.and_eq_true_iff.mp admitted).2
    exact (exactSearch.mpr
      (successful_all_row_checks_preserve_every_selected_source_path
        population owner guards state valid (partialScanSound attempted))).symm
  next _ => rfl

end Hibana.AllOriginPermission

#print axioms Hibana.OriginBounds.below_refl
#print axioms Hibana.OriginBounds.below_trans
#print axioms Hibana.OriginBounds.initial_valid
#print axioms Hibana.OriginBounds.minimum_is_a_root
#print axioms Hibana.OriginBounds.merged_roots_equal_iff
#print axioms Hibana.OriginBounds.join_connected_iff
#print axioms Hibana.OriginBounds.join_preserves_connections
#print axioms Hibana.OriginBounds.joins_respects_connections
#print axioms Hibana.OriginBounds.join_preserves_seed
#print axioms Hibana.OriginBounds.join_is_inflationary
#print axioms Hibana.OriginBounds.join_valid
#print axioms Hibana.OriginBounds.rust_minimum_parent_update_matches_the_modeled_union
#print axioms Hibana.OriginBounds.merged_root_is_the_new_root_iff
#print axioms Hibana.OriginBounds.rust_root_seed_write_matches_the_modeled_actor_seed
#print axioms Hibana.OriginBounds.fold_valid
#print axioms Hibana.OriginBounds.fold_append
#print axioms Hibana.OriginBounds.a_graph_suffix_preserves_every_existing_seed
#print axioms Hibana.PermissionBounds.cached_guard_acceptance_is_exact_authority
#print axioms Hibana.PermissionBounds.successful_guard_insert_preserves_the_cache_contract
#print axioms Hibana.PermissionBounds.every_nonpositive_result_keeps_the_exact_fallback
#print axioms Hibana.PermissionBounds.conditional_actor_references_keep_the_exact_fallback
#print axioms Hibana.AllOriginPermission.every_actual_wire_is_connected_in_the_final_graph
#print axioms Hibana.AllOriginPermission.the_exact_needed_mask_agrees_across_every_actual_wire
#print axioms Hibana.AllOriginPermission.a_receive_into_a_needed_actor_is_itself_an_exact_needed_message
#print axioms Hibana.AllOriginPermission.recording_an_extra_receive_preserves_every_needed_actor_credit
#print axioms Hibana.AllOriginPermission.independent_parallel_receive_joins_preserve_needed_actor_credit
#print axioms Hibana.AllOriginPermission.all_row_permission_projects_to_every_wire_closed_component
#print axioms Hibana.AllOriginPermission.a_positive_all_row_check_accepts_only_exact_graph_permission
#print axioms Hibana.AllOriginPermission.successful_all_row_checks_preserve_every_selected_source_path
#print axioms Hibana.AllOriginPermission.every_exact_refusal_blocks_an_all_row_shortcut
#print axioms Hibana.AllOriginPermission.the_positive_all_row_attempt_with_exact_fallback_preserves_both_verdicts

/-!
Positive source permission from the actual owner and actual receives only.
Unknown routes retain only credit common to both arms. A nonpositive attempt
keeps the original exact graph/resource-guard calculation. The actual selected
source tree, physical operands and its Seq/Par boundaries are preserved.
-/
namespace Hibana.CommonCreditPermission
open OriginBounds PermissionBounds AllOriginPermission

inductive Arm where
  | left
  | right

inductive Source where
  | send (event : Event)
  | seq (left right : Source)
  | par (left right : Source)
  | route (selected : Option Arm) (left right : Source)
  | roll (body : Source)

def meet (left right : Marks) : Marks := fun actor => left actor && right actor

/-- The selected flag is the existing actual Scope selection. None checks both
arms. A credit belongs to the sender only after an actual prior receive. -/
def scan (owner : Nat) : Source → Marks → Option Marks
  | .send event, incoming =>
      if (event.sender == owner) || incoming event.sender then
        some (receive incoming event true)
      else none
  | .seq left right, incoming =>
      match scan owner left incoming with
      | none => none
      | some middle => scan owner right middle
  | .par left right, incoming =>
      match scan owner left incoming, scan owner right incoming with
      | some first, some last => some (merge first last)
      | _, _ => none
  | .route (some .left) left _, incoming => scan owner left incoming
  | .route (some .right) _ right, incoming => scan owner right incoming
  | .route none left right, incoming =>
      match scan owner left incoming, scan owner right incoming with
      | some first, some last => some (meet first last)
      | _, _ => none
  | .roll body, incoming => scan owner body incoming

inductive Selected : Source → Visit → Prop where
  | send (event : Event) : Selected (.send event) (.send event true)
  | seq {left right first last} (a : Selected left first) (b : Selected right last) :
      Selected (.seq left right) (.seq first last)
  | par {left right first last} (a : Selected left first) (b : Selected right last) :
      Selected (.par left right) (.par first last)
  | knownLeft {left right visit} (selected : Selected left visit) :
      Selected (.route (some .left) left right) visit
  | knownRight {left right visit} (selected : Selected right visit) :
      Selected (.route (some .right) left right) visit
  | openLeft {left right visit} (selected : Selected left visit) :
      Selected (.route none left right) visit
  | openRight {left right visit} (selected : Selected right visit) :
      Selected (.route none left right) visit
  | roll {source visit} (selected : Selected source visit) :
      Selected (.roll source) (.roll visit)

theorem recording_an_actual_receive_preserves_included_credit
    (before actual : Marks) (event : Event) (included : Includes before actual) :
    Includes (receive before event true) (receive actual event true) := by
  intro actor received
  unfold receive at received ⊢
  split at received
  next same => rw [if_pos same]
  next other =>
    rw [if_neg other]
    exact included actor received

theorem joining_independent_parallel_results_preserves_included_credit
    (first last actualFirst actualLast : Marks)
    (left : Includes first actualFirst) (right : Includes last actualLast) :
    Includes (merge first last) (merge actualFirst actualLast) := by
  intro actor received
  rcases Bool.or_eq_true_iff.mp received with a | b
  · exact Bool.or_eq_true_iff.mpr (.inl (left actor a))
  · exact Bool.or_eq_true_iff.mpr (.inr (right actor b))

theorem common_route_credit_is_included_in_each_actual_arm
    (left right : Marks) : Includes (meet left right) left ∧ Includes (meet left right) right :=
  ⟨fun _ marked => (Bool.and_eq_true_iff.mp marked).1,
   fun _ marked => (Bool.and_eq_true_iff.mp marked).2⟩

/-- No resource-guard result is needed for this positive attempt. Any actual
resource-guard predicate is therefore compatible with a successful scan. -/
theorem a_successful_common_scan_permits_every_selected_visit
    {source visit} (selected : Selected source visit) (owner : Nat) (guard : Marks)
    (before after actualBefore : Marks)
    (checked : scan owner source before = some after)
    (included : Includes before actualBefore) :
    ∃ actualAfter, Permits owner guard allRows visit actualBefore actualAfter ∧
      Includes after actualAfter := by
  induction selected generalizing before after actualBefore with
  | send event =>
      simp only [scan] at checked
      split at checked
      next allowed =>
        cases checked
        refine ⟨receive actualBefore event true, .send event true actualBefore ?_,
          recording_an_actual_receive_preserves_included_credit before actualBefore event included⟩
        intro _
        rcases Bool.or_eq_true_iff.mp allowed with owns | received
        · exact .inl (by simpa only [Nat.beq_eq_true_eq] using owns)
        · exact .inr (.inl (included event.sender received))
      next _ => cases checked
  | @seq left right first last a b ihLeft ihRight =>
      cases leftRun : scan owner left before with
      | none =>
          simp only [scan, leftRun] at checked
          cases checked
      | some middle =>
          have rightRun : scan owner right middle = some after := by
            simpa only [scan, leftRun] using checked
          obtain ⟨actualMiddle, firstAllowed, middleIncluded⟩ :=
            ihLeft before middle actualBefore leftRun included
          obtain ⟨actualAfter, lastAllowed, afterIncluded⟩ :=
            ihRight middle after actualMiddle rightRun middleIncluded
          exact ⟨actualAfter, .seq firstAllowed lastAllowed, afterIncluded⟩
  | @par left right first last a b ihLeft ihRight =>
      cases leftRun : scan owner left before with
      | none =>
          simp only [scan, leftRun] at checked
          cases checked
      | some leftAfter =>
          cases rightRun : scan owner right before with
          | none =>
              simp only [scan, leftRun, rightRun] at checked
              cases checked
          | some rightAfter =>
              have joined : merge leftAfter rightAfter = after :=
                Option.some.inj (by simpa only [scan, leftRun, rightRun] using checked)
              obtain ⟨actualLeft, firstAllowed, leftIncluded⟩ :=
                ihLeft before leftAfter actualBefore leftRun included
              obtain ⟨actualRight, lastAllowed, rightIncluded⟩ :=
                ihRight before rightAfter actualBefore rightRun included
              refine ⟨merge actualLeft actualRight, .par firstAllowed lastAllowed, ?_⟩
              rw [← joined]
              exact joining_independent_parallel_results_preserves_included_credit
                leftAfter rightAfter actualLeft actualRight leftIncluded rightIncluded
  | knownLeft selected ih =>
      exact ih before after actualBefore checked included
  | knownRight selected ih =>
      exact ih before after actualBefore checked included
  | @openLeft left right visit selected ih =>
      cases leftRun : scan owner left before with
      | none =>
          simp only [scan, leftRun] at checked
          cases checked
      | some leftAfter =>
          cases rightRun : scan owner right before with
          | none =>
              simp only [scan, leftRun, rightRun] at checked
              cases checked
          | some rightAfter =>
              have joined : meet leftAfter rightAfter = after :=
                Option.some.inj (by simpa only [scan, leftRun, rightRun] using checked)
              obtain ⟨actualAfter, allowed, afterIncluded⟩ :=
                ih before leftAfter actualBefore leftRun included
              refine ⟨actualAfter, allowed, ?_⟩
              rw [← joined]
              exact fun actor marked => afterIncluded actor
                ((common_route_credit_is_included_in_each_actual_arm leftAfter rightAfter).1 actor marked)
  | @openRight left right visit selected ih =>
      cases leftRun : scan owner left before with
      | none =>
          simp only [scan, leftRun] at checked
          cases checked
      | some leftAfter =>
          cases rightRun : scan owner right before with
          | none =>
              simp only [scan, leftRun, rightRun] at checked
              cases checked
          | some rightAfter =>
              have joined : meet leftAfter rightAfter = after :=
                Option.some.inj (by simpa only [scan, leftRun, rightRun] using checked)
              obtain ⟨actualAfter, allowed, afterIncluded⟩ :=
                ih before rightAfter actualBefore rightRun included
              refine ⟨actualAfter, allowed, ?_⟩
              rw [← joined]
              exact fun actor marked => afterIncluded actor
                ((common_route_credit_is_included_in_each_actual_arm leftAfter rightAfter).2 actor marked)
  | roll selected ih =>
      obtain ⟨actualAfter, allowed, afterIncluded⟩ :=
        ih before after actualBefore checked included
      exact ⟨actualAfter, .roll allowed, afterIncluded⟩

theorem common_credit_success_implies_actual_component_permission
    {source visit} (selected : Selected source visit)
    (owner : Nat) (guard : Marks) (after : Marks)
    (checked : scan owner source empty = some after)
    (state : State) (valid : Valid state) :
    ∃ actualAfter,
      Permits owner guard (exactNeeds (fold visit.events state)) visit empty actualAfter := by
  obtain ⟨actualAfter, allowed, _⟩ :=
    a_successful_common_scan_permits_every_selected_visit selected owner guard empty after empty
      checked (fun _ marked => marked)
  exact a_positive_all_row_check_accepts_only_exact_graph_permission allowed state valid

/-- The concrete source/Scope decoding identifies the same population as the
existing exhaustive checker. This theorem needs no premise about the soundness
of the new scan: its selected-visit implication was proved above. -/
theorem a_positive_common_scan_preserves_the_complete_selected_population
    (source : Source) (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) (valid : Valid state) (after : Marks)
    (compatible : ∀ visit, visit ∈ population → Selected source visit)
    (checked : scan owner source empty = some after) :
    ExactRowsLegal population owner guards state := by
  intro visit member
  exact common_credit_success_implies_actual_component_permission (compatible visit member)
    owner (guards visit) after checked state valid

theorem every_exact_rejection_blocks_the_common_credit_shortcut
    (source : Source) (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) (valid : Valid state)
    (compatible : ∀ visit, visit ∈ population → Selected source visit)
    (rejected : ¬ExactRowsLegal population owner guards state) :
    ¬∃ after, scan owner source empty = some after := by
  intro succeeds
  obtain ⟨after, checked⟩ := succeeds
  exact rejected (a_positive_common_scan_preserves_the_complete_selected_population
    source population owner guards state valid after compatible checked)

def shortcut (owner : Nat) (source : Source) : Bool :=
  (scan owner source empty).isSome

theorem the_common_credit_attempt_with_exact_fallback_preserves_both_verdicts
    (source : Source) (population : List Visit) (owner : Nat) (guards : Visit → Marks)
    (state : State) (valid : Valid state) (concrete exact : Bool)
    (compatible : ∀ visit, visit ∈ population → Selected source visit)
    (exactSearch : exact = true ↔ ExactRowsLegal population owner guards state) :
    positiveOrExact concrete (shortcut owner source) exact = exact := by
  unfold positiveOrExact
  split
  next admitted =>
    have success := (Bool.and_eq_true_iff.mp admitted).2
    unfold shortcut at success
    cases checked : scan owner source empty with
    | none => simp only [checked, Option.isSome_none, Bool.false_eq_true] at success
    | some after =>
        exact (exactSearch.mpr
          (a_positive_common_scan_preserves_the_complete_selected_population
            source population owner guards state valid after compatible checked)).symm
  next _ => rfl

end Hibana.CommonCreditPermission

#print axioms Hibana.CommonCreditPermission.recording_an_actual_receive_preserves_included_credit
#print axioms Hibana.CommonCreditPermission.joining_independent_parallel_results_preserves_included_credit
#print axioms Hibana.CommonCreditPermission.common_route_credit_is_included_in_each_actual_arm
#print axioms Hibana.CommonCreditPermission.a_successful_common_scan_permits_every_selected_visit
#print axioms Hibana.CommonCreditPermission.common_credit_success_implies_actual_component_permission
#print axioms Hibana.CommonCreditPermission.a_positive_common_scan_preserves_the_complete_selected_population
#print axioms Hibana.CommonCreditPermission.every_exact_rejection_blocks_the_common_credit_shortcut
#print axioms Hibana.CommonCreditPermission.the_common_credit_attempt_with_exact_fallback_preserves_both_verdicts

/-!
The generic implication below permits an additional established resource guard.
`knownGuard` is immutable for one partial source path. It is not receive credit,
runtime progress or an assumed successful branch. The explicit `guardIncluded`
premise is discharged by the structural certificate in the following section;
an arbitrary positive partial guard-query answer does not discharge it.
-/
namespace Hibana.GuardedCommonCredit
open OriginBounds PermissionBounds AllOriginPermission CommonCreditPermission

def guardedScan (owner : Nat) (knownGuard : Marks) : Source → Marks → Option Marks
  | .send event, incoming =>
      if ((event.sender == owner) || incoming event.sender) || knownGuard event.sender then
        some (receive incoming event true)
      else none
  | .seq left right, incoming =>
      match guardedScan owner knownGuard left incoming with
      | none => none
      | some middle => guardedScan owner knownGuard right middle
  | .par left right, incoming =>
      match guardedScan owner knownGuard left incoming,
          guardedScan owner knownGuard right incoming with
      | some first, some last => some (merge first last)
      | _, _ => none
  | .route (some .left) left _, incoming => guardedScan owner knownGuard left incoming
  | .route (some .right) _ right, incoming => guardedScan owner knownGuard right incoming
  | .route none left right, incoming =>
      match guardedScan owner knownGuard left incoming,
          guardedScan owner knownGuard right incoming with
      | some first, some last => some (meet first last)
      | _, _ => none
  | .roll body, incoming => guardedScan owner knownGuard body incoming

theorem a_successful_guarded_scan_permits_every_selected_visit
    {source visit} (selected : Selected source visit) (owner : Nat)
    (knownGuard guard : Marks) (guardIncluded : Includes knownGuard guard)
    (before after actualBefore : Marks)
    (checked : guardedScan owner knownGuard source before = some after)
    (included : Includes before actualBefore) :
    ∃ actualAfter, Permits owner guard allRows visit actualBefore actualAfter ∧
      Includes after actualAfter := by
  induction selected generalizing before after actualBefore with
  | send event =>
      simp only [guardedScan] at checked
      split at checked
      next allowed =>
        cases checked
        refine ⟨receive actualBefore event true, .send event true actualBefore ?_,
          recording_an_actual_receive_preserves_included_credit before actualBefore event included⟩
        intro _
        rcases Bool.or_eq_true_iff.mp allowed with beforeAllowed | guarded
        · rcases Bool.or_eq_true_iff.mp beforeAllowed with owns | received
          · exact .inl (by simpa only [Nat.beq_eq_true_eq] using owns)
          · exact .inr (.inl (included event.sender received))
        · exact .inr (.inr (guardIncluded event.sender guarded))
      next _ => cases checked
  | @seq left right first last a b ihLeft ihRight =>
      cases leftRun : guardedScan owner knownGuard left before with
      | none =>
          simp only [guardedScan, leftRun] at checked
          cases checked
      | some middle =>
          have rightRun : guardedScan owner knownGuard right middle = some after := by
            simpa only [guardedScan, leftRun] using checked
          obtain ⟨actualMiddle, firstAllowed, middleIncluded⟩ :=
            ihLeft before middle actualBefore leftRun included
          obtain ⟨actualAfter, lastAllowed, afterIncluded⟩ :=
            ihRight middle after actualMiddle rightRun middleIncluded
          exact ⟨actualAfter, .seq firstAllowed lastAllowed, afterIncluded⟩
  | @par left right first last a b ihLeft ihRight =>
      cases leftRun : guardedScan owner knownGuard left before with
      | none =>
          simp only [guardedScan, leftRun] at checked
          cases checked
      | some leftAfter =>
          cases rightRun : guardedScan owner knownGuard right before with
          | none =>
              simp only [guardedScan, leftRun, rightRun] at checked
              cases checked
          | some rightAfter =>
              have joined : merge leftAfter rightAfter = after :=
                Option.some.inj (by simpa only [guardedScan, leftRun, rightRun] using checked)
              obtain ⟨actualLeft, firstAllowed, leftIncluded⟩ :=
                ihLeft before leftAfter actualBefore leftRun included
              obtain ⟨actualRight, lastAllowed, rightIncluded⟩ :=
                ihRight before rightAfter actualBefore rightRun included
              refine ⟨merge actualLeft actualRight, .par firstAllowed lastAllowed, ?_⟩
              rw [← joined]
              exact joining_independent_parallel_results_preserves_included_credit
                leftAfter rightAfter actualLeft actualRight leftIncluded rightIncluded
  | knownLeft selected ih =>
      exact ih before after actualBefore checked included
  | knownRight selected ih =>
      exact ih before after actualBefore checked included
  | @openLeft left right visit selected ih =>
      cases leftRun : guardedScan owner knownGuard left before with
      | none =>
          simp only [guardedScan, leftRun] at checked
          cases checked
      | some leftAfter =>
          cases rightRun : guardedScan owner knownGuard right before with
          | none =>
              simp only [guardedScan, leftRun, rightRun] at checked
              cases checked
          | some rightAfter =>
              have joined : meet leftAfter rightAfter = after :=
                Option.some.inj (by simpa only [guardedScan, leftRun, rightRun] using checked)
              obtain ⟨actualAfter, allowed, afterIncluded⟩ :=
                ih before leftAfter actualBefore leftRun included
              refine ⟨actualAfter, allowed, ?_⟩
              rw [← joined]
              exact fun actor marked => afterIncluded actor
                ((common_route_credit_is_included_in_each_actual_arm leftAfter rightAfter).1 actor marked)
  | @openRight left right visit selected ih =>
      cases leftRun : guardedScan owner knownGuard left before with
      | none =>
          simp only [guardedScan, leftRun] at checked
          cases checked
      | some leftAfter =>
          cases rightRun : guardedScan owner knownGuard right before with
          | none =>
              simp only [guardedScan, leftRun, rightRun] at checked
              cases checked
          | some rightAfter =>
              have joined : meet leftAfter rightAfter = after :=
                Option.some.inj (by simpa only [guardedScan, leftRun, rightRun] using checked)
              obtain ⟨actualAfter, allowed, afterIncluded⟩ :=
                ih before rightAfter actualBefore rightRun included
              refine ⟨actualAfter, allowed, ?_⟩
              rw [← joined]
              exact fun actor marked => afterIncluded actor
                ((common_route_credit_is_included_in_each_actual_arm leftAfter rightAfter).2 actor marked)
  | roll selected ih =>
      obtain ⟨actualAfter, allowed, afterIncluded⟩ :=
        ih before after actualBefore checked included
      exact ⟨actualAfter, .roll allowed, afterIncluded⟩

theorem guarded_scan_success_implies_actual_component_permission
    {source visit} (selected : Selected source visit)
    (owner : Nat) (knownGuard guard : Marks)
    (guardIncluded : Includes knownGuard guard) (after : Marks)
    (checked : guardedScan owner knownGuard source empty = some after)
    (state : State) (valid : Valid state) :
    ∃ actualAfter,
      Permits owner guard (exactNeeds (fold visit.events state)) visit empty actualAfter := by
  obtain ⟨actualAfter, allowed, _⟩ :=
    a_successful_guarded_scan_permits_every_selected_visit selected owner knownGuard guard
      guardIncluded empty after empty checked (fun _ marked => marked)
  exact a_positive_all_row_check_accepts_only_exact_graph_permission allowed state valid

theorem a_positive_guarded_scan_preserves_the_complete_selected_population
    (source : Source) (population : List Visit) (owner : Nat)
    (knownGuard : Marks) (guards : Visit → Marks)
    (state : State) (valid : Valid state) (after : Marks)
    (compatible : ∀ visit, visit ∈ population → Selected source visit)
    (guardIncluded : ∀ visit, visit ∈ population → Includes knownGuard (guards visit))
    (checked : guardedScan owner knownGuard source empty = some after) :
    ExactRowsLegal population owner guards state := by
  intro visit member
  exact guarded_scan_success_implies_actual_component_permission (compatible visit member)
    owner knownGuard (guards visit) (guardIncluded visit member) after checked state valid

theorem every_exact_rejection_blocks_the_guarded_shortcut
    (source : Source) (population : List Visit) (owner : Nat)
    (knownGuard : Marks) (guards : Visit → Marks)
    (state : State) (valid : Valid state)
    (compatible : ∀ visit, visit ∈ population → Selected source visit)
    (guardIncluded : ∀ visit, visit ∈ population → Includes knownGuard (guards visit))
    (rejected : ¬ExactRowsLegal population owner guards state) :
    ¬∃ after, guardedScan owner knownGuard source empty = some after := by
  rintro ⟨after, checked⟩
  exact rejected (a_positive_guarded_scan_preserves_the_complete_selected_population
    source population owner knownGuard guards state valid after compatible guardIncluded checked)

def guardedShortcut (owner : Nat) (knownGuard : Marks) (source : Source) : Bool :=
  (guardedScan owner knownGuard source empty).isSome

theorem the_guarded_attempt_with_exact_fallback_preserves_both_verdicts
    (source : Source) (population : List Visit) (owner : Nat)
    (knownGuard : Marks) (guards : Visit → Marks)
    (state : State) (valid : Valid state) (concrete exact : Bool)
    (compatible : ∀ visit, visit ∈ population → Selected source visit)
    (guardIncluded : ∀ visit, visit ∈ population → Includes knownGuard (guards visit))
    (exactSearch : exact = true ↔ ExactRowsLegal population owner guards state) :
    positiveOrExact concrete (guardedShortcut owner knownGuard source) exact = exact := by
  unfold positiveOrExact
  split
  next admitted =>
    have success := (Bool.and_eq_true_iff.mp admitted).2
    unfold guardedShortcut at success
    cases checked : guardedScan owner knownGuard source empty with
    | none => simp only [checked, Option.isSome_none, Bool.false_eq_true] at success
    | some after =>
        exact (exactSearch.mpr
          (a_positive_guarded_scan_preserves_the_complete_selected_population
            source population owner knownGuard guards state valid after compatible guardIncluded
            checked)).symm
  next _ => rfl

def positiveGuard {Error : Type} : Except Error Bool → Bool
  | .ok true => true
  | .ok false | .error _ => false

theorem only_a_complete_positive_guard_can_supply_credit {Error : Type}
    (result : Except Error Bool) : positiveGuard result = true ↔ result = .ok true := by
  cases result with
  | error error => simp [positiveGuard]
  | ok value => cases value <;> simp [positiveGuard]

theorem unresolved_and_negative_guards_keep_the_exact_fallback {Error : Type}
    (error : Error) : positiveGuard (.error error) = false ∧
      positiveGuard (Except.ok false : Except Error Bool) = false := ⟨rfl, rfl⟩

theorem absent_guard_credit_cannot_authorize_an_unreceived_send
    (event : Event) (owner : Nat) (incoming knownGuard : Marks)
    (notOwner : event.sender ≠ owner) (notReceived : incoming event.sender = false)
    (notGuarded : knownGuard event.sender = false) :
    guardedScan owner knownGuard (.send event) incoming = none := by
  simp [guardedScan, notOwner, notReceived, notGuarded]

end Hibana.GuardedCommonCredit

#print axioms Hibana.GuardedCommonCredit.a_successful_guarded_scan_permits_every_selected_visit
#print axioms Hibana.GuardedCommonCredit.guarded_scan_success_implies_actual_component_permission
#print axioms Hibana.GuardedCommonCredit.a_positive_guarded_scan_preserves_the_complete_selected_population
#print axioms Hibana.GuardedCommonCredit.every_exact_rejection_blocks_the_guarded_shortcut
#print axioms Hibana.GuardedCommonCredit.the_guarded_attempt_with_exact_fallback_preserves_both_verdicts
#print axioms Hibana.GuardedCommonCredit.only_a_complete_positive_guard_can_supply_credit
#print axioms Hibana.GuardedCommonCredit.unresolved_and_negative_guards_keep_the_exact_fallback
#print axioms Hibana.GuardedCommonCredit.absent_guard_credit_cannot_authorize_an_unreceived_send

/-!
A narrower structural certificate supplies the inclusion premise above.
It does not invoke or assume refinement of the general partial guard oracle.
All transfer operands are concrete actors from the validated source image.
The table contains full endpoint keys and source occurrences, not role aliases.
Unknown routes may remove rows; they cannot add a transfer absent from this
complete immutable table. Known presence requires every actual ancestor arm.

The exact selected-path guard below follows the existing permanent-guard
branch: actual guard send, exact entry owner, direct causal receive at the
resource owner, and absence of any later guard return. More general causal
and temporary-guard cases remain arbitrary fallbacks, not assumptions.
-/
namespace Hibana.StructuralPermanentGuard
open OriginBounds PermissionBounds AllOriginPermission CommonCreditPermission GuardedCommonCredit

abbrev Key := Nat × Nat
abbrev Partial := Nat → Option Bool
abbrev Complete := Nat → Bool

structure Requirement where
  scope : Nat
  arm : Bool

structure Transfer where
  row : Nat
  key : Key
  sender : Nat
  receiver : Nat
  ancestors : List Requirement

def Completes (full : Complete) (choices : Partial) : Prop :=
  ∀ scope arm, choices scope = some arm → full scope = arm

def knownPresent (choices : Partial) (event : Transfer) : Bool :=
  event.ancestors.all fun requirement =>
    decide (choices requirement.scope = some requirement.arm)

def present (full : Complete) (event : Transfer) : Bool :=
  event.ancestors.all fun requirement => decide (full requirement.scope = requirement.arm)

/-- Nearest ancestor first, exactly as the existing exclusion walk: an outer
unknown/exclusion replaces an inner obstacle; a matching ancestor keeps it. -/
def presenceWalk (choices : Partial) : List Requirement → Option Bool → Option Bool
  | [], obstacle => obstacle
  | requirement :: rest, obstacle =>
      presenceWalk choices rest (match choices requirement.scope with
        | none => none
        | some arm => if arm = requirement.arm then obstacle else some false)

theorem a_positive_exclusion_walk_means_every_ancestor_is_selected
    (choices : Partial) (ancestors : List Requirement) (obstacle : Option Bool) :
    presenceWalk choices ancestors obstacle = some true ↔
      obstacle = some true ∧
      (ancestors.all fun requirement => decide (choices requirement.scope = some requirement.arm)) = true := by
  induction ancestors generalizing obstacle with
  | nil => simp [presenceWalk]
  | cons requirement rest ih =>
      cases choice : choices requirement.scope with
      | none => simp [presenceWalk, choice, ih]
      | some arm =>
          by_cases same : arm = requirement.arm
          · subst arm
            simp [presenceWalk, choice, ih]
          · simp [presenceWalk, choice, same, ih]

theorem known_ancestor_presence_survives_every_completion
    (choices : Partial) (full : Complete) (compatible : Completes full choices)
    (event : Transfer) (known : knownPresent choices event = true) :
    present full event = true := by
  apply List.all_eq_true.mpr
  intro requirement member
  have chosen := of_decide_eq_true (List.all_eq_true.mp known requirement member)
  exact decide_eq_true (compatible requirement.scope requirement.arm chosen)

theorem first_raw_match_is_still_first_when_it_is_present
    {α : Type} (rows : List α) (eligible chosen : α → Bool) (event : α)
    (first : rows.find? eligible = some event) (included : chosen event = true) :
    rows.find? (fun row => eligible row && chosen row) = some event := by
  induction rows with
  | nil => simp at first
  | cons head tail ih =>
      cases eligibleHead : eligible head with
      | false =>
          have later : tail.find? eligible = some event := by
            simpa [List.find?_cons, eligibleHead] using first
          simpa [List.find?_cons, eligibleHead] using ih later
      | true =>
          have same : head = event := by
            simpa [List.find?_cons, eligibleHead] using first
          subst event
          simp [eligibleHead, included]

def prefixCandidate (key : Key) (cut : Nat) (event : Transfer) : Bool :=
  decide (event.key = key ∧ event.row < cut)

def knownEntry (rows : List Transfer) (choices : Partial)
    (key : Key) (cut actor : Nat) : Bool :=
  match rows.reverse.find? (prefixCandidate key cut) with
  | none => false
  | some event => decide (event.receiver = actor) && knownPresent choices event

def selectedEntry (rows : List Transfer) (full : Complete) (key : Key) (cut : Nat) : Option Nat :=
  (rows.reverse.find? fun event => prefixCandidate key cut event && present full event).map
    Transfer.receiver

theorem a_known_last_prefix_transfer_fixes_the_exact_selected_entry_owner
    (rows : List Transfer) (choices : Partial) (full : Complete)
    (compatible : Completes full choices) (key : Key) (cut actor : Nat)
    (known : knownEntry rows choices key cut actor = true) :
    selectedEntry rows full key cut = some actor := by
  cases found : rows.reverse.find? (prefixCandidate key cut) with
  | none => simp [knownEntry, found] at known
  | some event =>
      have both : decide (event.receiver = actor) = true ∧ knownPresent choices event = true := by
        simpa [knownEntry, found] using known
      have same : event.receiver = actor := of_decide_eq_true both.1
      have selected := known_ancestor_presence_survives_every_completion
        choices full compatible event both.2
      have first := first_raw_match_is_still_first_when_it_is_present rows.reverse
        (prefixCandidate key cut) (present full) event found selected
      simp [selectedEntry, first, same]

def returnCandidate (guard : Transfer) (actor : Nat) (event : Transfer) : Bool :=
  decide (guard.row < event.row ∧ event.key = guard.key ∧ event.receiver = actor)

def noPossibleReturn (rows : List Transfer) (guard : Transfer) (actor : Nat) : Bool :=
  rows.all fun event => !(returnCandidate guard actor event)

def selectedReturn (rows : List Transfer) (full : Complete)
    (guard : Transfer) (actor : Nat) : Option Transfer :=
  rows.find? fun event => returnCandidate guard actor event && present full event

theorem a_raw_absence_of_returns_excludes_every_selected_return
    (rows : List Transfer) (full : Complete) (guard : Transfer) (actor : Nat)
    (absent : noPossibleReturn rows guard actor = true) :
    selectedReturn rows full guard actor = none := by
  apply List.find?_eq_none.mpr
  intro event member
  have denied := List.all_eq_true.mp absent event member
  have candidateFalse : returnCandidate guard actor event = false := by
    simpa using denied
  simp [candidateFalse]

def departure (key : Key) (owner stop : Nat) (event : Transfer) : Bool :=
  decide (event.key = key ∧ stop ≤ event.row ∧ event.sender = owner ∧ event.receiver ≠ owner)

def guardCandidate (key : Key) (stop : Nat) (used : Key → Bool)
    (guard departure : Transfer) : Bool :=
  decide (stop ≤ guard.row ∧ guard.row < departure.row ∧ guard.key ≠ key) && used guard.key

def certificate (rows : List Transfer) (choices : Partial)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool) (guard departure : Transfer) : Bool :=
  decide (guardCandidate key stop used guard departure = true ∧
    actor ≠ owner ∧ guard.sender = actor ∧ guard.receiver = owner ∧
    before guard.row departure.row = true ∧ knownPresent choices guard = true ∧
    knownEntry rows choices guard.key start actor = true ∧
    noPossibleReturn rows guard actor = true)

/-- The old direct causal case succeeds when the selected guard's receiver is
the departure's sender and structural order holds. All remaining causal work
is left arbitrary; the certificate never relies on it. -/
def exactCausal (full : Complete) (before : Nat → Nat → Bool)
    (fallback : Transfer → Transfer → Bool) (guard departure : Transfer) : Bool :=
  if before guard.row departure.row && present full guard && present full departure &&
      decide (guard.receiver = departure.sender) then true
  else fallback guard departure

def exactCover (rows : List Transfer) (full : Complete)
    (start actor : Nat) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (guard departure : Transfer) : Bool :=
  if decide (guard.sender = actor ∧ guard.receiver ≠ actor) &&
      present full guard && decide (selectedEntry rows full guard.key start = some actor) &&
      before guard.row departure.row && exactCausal full before causalFallback guard departure then
    match selectedReturn rows full guard actor with
    | none => true
    | some _ => temporaryFallback guard departure
  else false

theorem a_certificate_satisfies_the_existing_permanent_guard_branch
    (rows : List Transfer) (choices : Partial) (full : Complete)
    (compatible : Completes full choices) (key : Key) (start stop owner actor : Nat)
    (used : Key → Bool) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (guard departed : Transfer)
    (isDeparture : departure key owner stop departed = true)
    (selected : present full departed = true)
    (checked : certificate rows choices key start stop owner actor used before guard departed = true) :
    guardCandidate key stop used guard departed = true ∧
      exactCover rows full start actor before causalFallback temporaryFallback guard departed = true := by
  have fields := of_decide_eq_true checked
  rcases fields with ⟨candidate, different, sender, receiver, ordered, guardKnown, entry, permanent⟩
  have departureFields := of_decide_eq_true isDeparture
  have departureSender : departed.sender = owner := departureFields.2.2.1
  have guardSelected := known_ancestor_presence_survives_every_completion
    choices full compatible guard guardKnown
  have entrySelected := a_known_last_prefix_transfer_fixes_the_exact_selected_entry_owner
    rows choices full compatible guard.key start actor entry
  have returnMissing := a_raw_absence_of_returns_excludes_every_selected_return
    rows full guard actor permanent
  have direct : guard.receiver = departed.sender := receiver.trans departureSender.symm
  have receiverDifferent : guard.receiver ≠ actor := by
    rw [receiver]
    exact Ne.symm different
  have sides : decide (guard.sender = actor ∧ guard.receiver ≠ actor) = true :=
    decide_eq_true ⟨sender, receiverDifferent⟩
  have causal : exactCausal full before causalFallback guard departed = true := by
    simp [exactCausal, ordered, guardSelected, selected, direct]
  refine ⟨candidate, ?_⟩
  simp [exactCover, sides, guardSelected, entrySelected, ordered, causal, returnMissing]

def knownGuard (rows : List Transfer) (choices : Partial)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool) : Bool :=
  (rows.any fun event => departure key owner stop event && knownPresent choices event) &&
  (rows.all fun event => !departure key owner stop event ||
    rows.any fun guard => certificate rows choices key start stop owner actor used before guard event)

def exactGuard (rows : List Transfer) (full : Complete)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool) : Bool :=
  (rows.any fun event => departure key owner stop event && present full event) &&
  (rows.all fun event => !(departure key owner stop event && present full event) ||
    rows.any fun guard => guardCandidate key stop used guard event &&
      exactCover rows full start actor before causalFallback temporaryFallback guard event)

theorem structural_guard_credit_is_valid_on_every_compatible_selected_path
    (rows : List Transfer) (choices : Partial) (full : Complete)
    (compatible : Completes full choices) (key : Key) (start stop owner actor : Nat)
    (used : Key → Bool) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (checked : knownGuard rows choices key start stop owner actor used before = true) :
    exactGuard rows full key start stop owner actor used before causalFallback temporaryFallback = true := by
  rcases Bool.and_eq_true_iff.mp checked with ⟨found, covered⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨event, member, accepted⟩ := List.any_eq_true.mp found
    rcases Bool.and_eq_true_iff.mp accepted with ⟨isDeparture, selected⟩
    exact List.any_eq_true.mpr ⟨event, member, Bool.and_eq_true_iff.mpr
      ⟨isDeparture, known_ancestor_presence_survives_every_completion choices full compatible event selected⟩⟩
  · apply List.all_eq_true.mpr
    intro event member
    cases actual : departure key owner stop event && present full event with
    | false => simp
    | true =>
        rcases Bool.and_eq_true_iff.mp actual with ⟨isDeparture, selected⟩
        have hasGuard := List.all_eq_true.mp covered event member
        have someGuard : rows.any (fun guard =>
            certificate rows choices key start stop owner actor used before guard event) = true := by
          simpa [isDeparture] using hasGuard
        obtain ⟨guard, guardMember, certificate⟩ := List.any_eq_true.mp someGuard
        have accepted := a_certificate_satisfies_the_existing_permanent_guard_branch
          rows choices full compatible key start stop owner actor used before
          causalFallback temporaryFallback guard event isDeparture selected certificate
        have existsGuard : rows.any (fun guard => guardCandidate key stop used guard event &&
            exactCover rows full start actor before causalFallback temporaryFallback guard event) = true :=
          List.any_eq_true.mpr ⟨guard, guardMember, Bool.and_eq_true_iff.mpr accepted⟩
        exact Bool.or_eq_true_iff.mpr (.inr existsGuard)

theorem structural_certificates_supply_the_guard_inclusion_without_an_oracle_assumption
    (rows : List Transfer) (choices : Partial) (full : Complete)
    (compatible : Completes full choices) (key : Key) (start stop owner : Nat)
    (used : Key → Bool) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool) :
    Includes
      (fun actor => knownGuard rows choices key start stop owner actor used before)
      (fun actor => exactGuard rows full key start stop owner actor used before
        causalFallback temporaryFallback) := by
  intro actor checked
  exact structural_guard_credit_is_valid_on_every_compatible_selected_path
    rows choices full compatible key start stop owner actor used before
    causalFallback temporaryFallback checked

theorem successful_structural_scan_permits_the_actual_selected_component
    {source visit} (selected : Selected source visit)
    (rows : List Transfer) (choices : Partial) (full : Complete)
    (compatible : Completes full choices) (key : Key) (start stop owner : Nat)
    (used : Key → Bool) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (after : Marks) (state : State) (valid : Valid state)
    (checked : guardedScan owner
      (fun actor => knownGuard rows choices key start stop owner actor used before)
      source empty = some after) :
    ∃ actualAfter, Permits owner
      (fun actor => exactGuard rows full key start stop owner actor used before
        causalFallback temporaryFallback)
      (exactNeeds (fold visit.events state)) visit empty actualAfter := by
  exact guarded_scan_success_implies_actual_component_permission selected owner _ _
    (structural_certificates_supply_the_guard_inclusion_without_an_oracle_assumption
      rows choices full compatible key start stop owner used before causalFallback temporaryFallback)
    after checked state valid

end Hibana.StructuralPermanentGuard

#print axioms Hibana.StructuralPermanentGuard.known_ancestor_presence_survives_every_completion
#print axioms Hibana.StructuralPermanentGuard.a_positive_exclusion_walk_means_every_ancestor_is_selected
#print axioms Hibana.StructuralPermanentGuard.first_raw_match_is_still_first_when_it_is_present
#print axioms Hibana.StructuralPermanentGuard.a_known_last_prefix_transfer_fixes_the_exact_selected_entry_owner
#print axioms Hibana.StructuralPermanentGuard.a_raw_absence_of_returns_excludes_every_selected_return
#print axioms Hibana.StructuralPermanentGuard.a_certificate_satisfies_the_existing_permanent_guard_branch
#print axioms Hibana.StructuralPermanentGuard.structural_guard_credit_is_valid_on_every_compatible_selected_path
#print axioms Hibana.StructuralPermanentGuard.structural_certificates_supply_the_guard_inclusion_without_an_oracle_assumption
#print axioms Hibana.StructuralPermanentGuard.successful_structural_scan_permits_the_actual_selected_component

/-!
A permanent guard may reach the resource owner through one known-present
relay. The relay sender is one of the guard's two initial physical actors;
its receive is at the departure's physical sender. Both structural order
edges are checked. This is deliberately narrower than a general partial
causal query: unknown relay presence, conditional actors, temporary guards,
or a multi-relay search grant no new shortcut credit.

The concrete first-witness scan below is the existing send-to-send positive
causal scan before its general dependency fallback. Additional rows cannot
overwrite either initial witness. Consequently a certified relay succeeds
on every compatible complete path even if additional selected rows acquire
other witnesses first. The existing OriginPrune proof establishes that the
indexed exclusion skips are exactly inert for this same scan.
-/
namespace Hibana.StructuralRelayedGuard
open OriginBounds PermissionBounds AllOriginPermission CommonCreditPermission GuardedCommonCredit
open StructuralPermanentGuard

abbrev Witnesses := Nat → Option Nat

def initialWitnesses (guard : Transfer) : Witnesses :=
  fun actor => if actor = guard.sender ∨ actor = guard.receiver then some guard.row else none

def RetainsInitial (guard : Transfer) (witnesses : Witnesses) : Prop :=
  witnesses guard.sender = some guard.row ∧ witnesses guard.receiver = some guard.row

theorem both_initial_actor_witnesses_are_present (guard : Transfer) :
    RetainsInitial guard (initialWitnesses guard) := by
  simp [RetainsInitial, initialWitnesses]

def recordFirst (witnesses : Witnesses) (receiver row : Nat) : Witnesses :=
  if witnesses receiver = none then
    fun actor => if actor = receiver then some row else witnesses actor
  else witnesses

theorem recording_a_first_witness_never_overwrites_an_existing_one
    (witnesses : Witnesses) (receiver row actor prior : Nat)
    (known : witnesses actor = some prior) :
    recordFirst witnesses receiver row actor = some prior := by
  by_cases absent : witnesses receiver = none
  · by_cases same : actor = receiver
    · subst actor
      rw [known] at absent
      contradiction
    · simp [recordFirst, absent, same, known]
  · simp [recordFirst, absent, known]

def causalStep (full : Complete) (before : Nat → Nat → Bool)
    (departure event : Transfer) (witnesses : Witnesses) : Option Witnesses :=
  match witnesses event.sender with
  | none => some witnesses
  | some prior =>
      if before prior event.row && present full event then
        if decide (event.receiver = departure.sender) && before event.row departure.row then none
        else some (recordFirst witnesses event.receiver event.row)
      else some witnesses

theorem every_nonterminal_step_retains_both_initial_witnesses
    (full : Complete) (before : Nat → Nat → Bool) (guard departure event : Transfer)
    (witnesses after : Witnesses) (retained : RetainsInitial guard witnesses)
    (continued : causalStep full before departure event witnesses = some after) :
    RetainsInitial guard after := by
  cases found : witnesses event.sender with
  | none =>
      have same : witnesses = after := by simpa [causalStep, found] using continued
      simpa [← same] using retained
  | some prior =>
      cases allowed : before prior event.row && present full event with
      | false =>
          have same : witnesses = after := by simpa [causalStep, found, allowed] using continued
          simpa [← same] using retained
      | true =>
          cases terminal : decide (event.receiver = departure.sender) && before event.row departure.row with
          | true => simp [causalStep, found, allowed, terminal] at continued
          | false =>
              have same : recordFirst witnesses event.receiver event.row = after := by
                simpa [causalStep, found, allowed, terminal] using continued
              rw [← same]
              exact ⟨recording_a_first_witness_never_overwrites_an_existing_one
                witnesses event.receiver event.row guard.sender guard.row retained.1,
                recording_a_first_witness_never_overwrites_an_existing_one
                witnesses event.receiver event.row guard.receiver guard.row retained.2⟩

def causalScan (full : Complete) (before : Nat → Nat → Bool) (departure : Transfer) :
    List Transfer → Witnesses → Bool
  | [], _ => false
  | event :: rest, witnesses =>
      match causalStep full before departure event witnesses with
      | none => true
      | some after => causalScan full before departure rest after

def SelectedRelay (full : Complete) (before : Nat → Nat → Bool)
    (guard departure relay : Transfer) : Prop :=
  (relay.sender = guard.sender ∨ relay.sender = guard.receiver) ∧
  relay.receiver = departure.sender ∧ before guard.row relay.row = true ∧
  before relay.row departure.row = true ∧ present full relay = true

theorem a_selected_relay_terminates_the_existing_scan
    (full : Complete) (before : Nat → Nat → Bool) (guard departure relay : Transfer)
    (witnesses : Witnesses) (retained : RetainsInitial guard witnesses)
    (relayChecked : SelectedRelay full before guard departure relay) :
    causalStep full before departure relay witnesses = none := by
  rcases relayChecked with ⟨initial, receiver, firstEdge, lastEdge, selected⟩
  have found : witnesses relay.sender = some guard.row := by
    rcases initial with origin | receiver
    · simpa [origin] using retained.1
    · simpa [receiver] using retained.2
  simp [causalStep, found, firstEdge, selected, receiver, lastEdge]

theorem a_present_relay_survives_all_extra_scan_rows
    (full : Complete) (before : Nat → Nat → Bool) (guard departure relay : Transfer)
    (rows : List Transfer) (member : relay ∈ rows)
    (relayChecked : SelectedRelay full before guard departure relay)
    (witnesses : Witnesses) (retained : RetainsInitial guard witnesses) :
    causalScan full before departure rows witnesses = true := by
  induction rows generalizing witnesses with
  | nil => simp at member
  | cons event rest ih =>
      rcases List.mem_cons.mp member with first | later
      · subst event
        simp [causalScan, a_selected_relay_terminates_the_existing_scan
          full before guard departure relay witnesses retained relayChecked]
      · cases next : causalStep full before departure event witnesses with
        | none => simp [causalScan, next]
        | some after =>
            simp only [causalScan, next]
            exact ih later after (every_nonterminal_step_retains_both_initial_witnesses
              full before guard departure event witnesses after retained next)

def relayCertificate (choices : Partial) (before : Nat → Nat → Bool)
    (owner : Nat) (guard departure relay : Transfer) : Bool :=
  decide (guard.row < relay.row ∧ relay.row < departure.row ∧
    (relay.sender = guard.sender ∨ relay.sender = guard.receiver) ∧
    relay.receiver = owner ∧ before guard.row relay.row = true ∧
    before relay.row departure.row = true ∧ knownPresent choices relay = true)

theorem a_known_relay_is_selected_on_every_compatible_path
    (choices : Partial) (full : Complete) (compatible : Completes full choices)
    (before : Nat → Nat → Bool) (owner : Nat) (guard departure relay : Transfer)
    (sender : departure.sender = owner)
    (checked : relayCertificate choices before owner guard departure relay = true) :
    guard.row < relay.row ∧ relay.row < departure.row ∧
      SelectedRelay full before guard departure relay := by
  have fields := of_decide_eq_true checked
  rcases fields with ⟨lower, upper, initial, receiver, firstEdge, lastEdge, known⟩
  exact ⟨lower, upper, initial, receiver.trans sender.symm, firstEdge, lastEdge,
    known_ancestor_presence_survives_every_completion choices full compatible relay known⟩

def causalWindow (rows : List Transfer) (guard departure : Transfer) : List Transfer :=
  rows.filter fun event => decide (guard.row < event.row ∧ event.row < departure.row)

theorem a_certified_relay_succeeds_in_the_existing_causal_window
    (rows : List Transfer) (choices : Partial) (full : Complete)
    (compatible : Completes full choices) (before : Nat → Nat → Bool)
    (owner : Nat) (guard departure relay : Transfer) (member : relay ∈ rows)
    (sender : departure.sender = owner)
    (checked : relayCertificate choices before owner guard departure relay = true) :
    causalScan full before departure (causalWindow rows guard departure)
      (initialWitnesses guard) = true := by
  rcases a_known_relay_is_selected_on_every_compatible_path
    choices full compatible before owner guard departure relay sender checked with
    ⟨lower, upper, selected⟩
  apply a_present_relay_survives_all_extra_scan_rows full before guard departure relay
    (causalWindow rows guard departure) _ selected (initialWitnesses guard)
    (both_initial_actor_witnesses_are_present guard)
  exact List.mem_filter.mpr ⟨member, decide_eq_true ⟨lower, upper⟩⟩

/-- This is the old positive first-witness causal scan, followed by the
unchanged general dependency query. The direct actor cases remain in
StructuralPermanentGuard.exactCausal outside this fallback. -/
def relayFallback (wireRows : List Transfer) (full : Complete)
    (before : Nat → Nat → Bool) (fallback : Transfer → Transfer → Bool)
    (guard departure : Transfer) : Bool :=
  if before guard.row departure.row && present full guard && present full departure &&
      causalScan full before departure (causalWindow wireRows guard departure)
        (initialWitnesses guard) then true
  else fallback guard departure

def certificate (rows : List Transfer) (choices : Partial)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool) (guard departure : Transfer) : Bool :=
  decide (guardCandidate key stop used guard departure = true ∧
    actor ≠ owner ∧ guard.sender = actor ∧ guard.receiver ≠ actor ∧
    before guard.row departure.row = true ∧ knownPresent choices guard = true ∧
    knownEntry rows choices guard.key start actor = true ∧
    noPossibleReturn rows guard actor = true ∧
    (guard.receiver = owner ∨
      rows.any (relayCertificate choices before owner guard departure) = true))

theorem every_old_direct_certificate_is_retained
    (rows : List Transfer) (choices : Partial) (key : Key)
    (start stop owner actor : Nat) (used : Key → Bool) (before : Nat → Nat → Bool)
    (guard departure : Transfer)
    (checked : StructuralPermanentGuard.certificate rows choices key start stop owner actor
      used before guard departure = true) :
    certificate rows choices key start stop owner actor used before guard departure = true := by
  have fields := of_decide_eq_true checked
  rcases fields with ⟨candidate, different, sender, receiver, ordered, known, entry, permanent⟩
  apply decide_eq_true
  refine ⟨candidate, different, sender, ?_, ordered, known, entry, permanent, .inl receiver⟩
  simpa [receiver] using Ne.symm different

theorem a_relay_certificate_satisfies_the_unchanged_selected_guard
    (rows wireRows : List Transfer) (subtable : ∀ row ∈ rows, row ∈ wireRows)
    (choices : Partial) (full : Complete) (compatible : Completes full choices)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (guard departed : Transfer)
    (isDeparture : departure key owner stop departed = true)
    (selected : present full departed = true)
    (checked : certificate rows choices key start stop owner actor used before guard departed = true) :
    guardCandidate key stop used guard departed = true ∧
      exactCover rows full start actor before
        (relayFallback wireRows full before causalFallback) temporaryFallback guard departed = true := by
  have fields := of_decide_eq_true checked
  rcases fields with ⟨candidate, _different, sender, receiverDifferent, ordered,
    guardKnown, entry, permanent, causalCertificate⟩
  have departureFields := of_decide_eq_true isDeparture
  have departureSender : departed.sender = owner := departureFields.2.2.1
  have guardSelected := known_ancestor_presence_survives_every_completion
    choices full compatible guard guardKnown
  have entrySelected := a_known_last_prefix_transfer_fixes_the_exact_selected_entry_owner
    rows choices full compatible guard.key start actor entry
  have returnMissing := a_raw_absence_of_returns_excludes_every_selected_return
    rows full guard actor permanent
  have causal : exactCausal full before (relayFallback wireRows full before causalFallback)
      guard departed = true := by
    rcases causalCertificate with direct | relayed
    · have receiver : guard.receiver = departed.sender := direct.trans departureSender.symm
      simp [exactCausal, ordered, guardSelected, selected, receiver]
    · obtain ⟨relay, relayMember, relayChecked⟩ := List.any_eq_true.mp relayed
      have scan := a_certified_relay_succeeds_in_the_existing_causal_window
        wireRows choices full compatible before owner guard departed relay
        (subtable relay relayMember) departureSender relayChecked
      simp [exactCausal, ordered, guardSelected, selected, relayFallback, scan]
  have sides : decide (guard.sender = actor ∧ guard.receiver ≠ actor) = true :=
    decide_eq_true ⟨sender, receiverDifferent⟩
  refine ⟨candidate, ?_⟩
  simp [exactCover, sides, guardSelected, entrySelected, ordered, causal, returnMissing]

def knownGuard (rows : List Transfer) (choices : Partial)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool) : Bool :=
  (rows.any fun event => departure key owner stop event && knownPresent choices event) &&
  (rows.all fun event => !departure key owner stop event ||
    rows.any fun guard => certificate rows choices key start stop owner actor used before guard event)

theorem relayed_guard_credit_is_valid_on_every_compatible_selected_path
    (rows wireRows : List Transfer) (subtable : ∀ row ∈ rows, row ∈ wireRows)
    (choices : Partial) (full : Complete) (compatible : Completes full choices)
    (key : Key) (start stop owner actor : Nat) (used : Key → Bool)
    (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (checked : knownGuard rows choices key start stop owner actor used before = true) :
    exactGuard rows full key start stop owner actor used before
      (relayFallback wireRows full before causalFallback) temporaryFallback = true := by
  rcases Bool.and_eq_true_iff.mp checked with ⟨found, covered⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨event, member, accepted⟩ := List.any_eq_true.mp found
    rcases Bool.and_eq_true_iff.mp accepted with ⟨isDeparture, selected⟩
    exact List.any_eq_true.mpr ⟨event, member, Bool.and_eq_true_iff.mpr
      ⟨isDeparture, known_ancestor_presence_survives_every_completion choices full compatible event selected⟩⟩
  · apply List.all_eq_true.mpr
    intro event member
    cases actual : departure key owner stop event && present full event with
    | false => simp
    | true =>
        rcases Bool.and_eq_true_iff.mp actual with ⟨isDeparture, selected⟩
        have hasGuard := List.all_eq_true.mp covered event member
        have someGuard : rows.any (fun guard =>
            certificate rows choices key start stop owner actor used before guard event) = true := by
          simpa [isDeparture] using hasGuard
        obtain ⟨guard, guardMember, guardChecked⟩ := List.any_eq_true.mp someGuard
        have accepted := a_relay_certificate_satisfies_the_unchanged_selected_guard
          rows wireRows subtable choices full compatible key start stop owner actor used before
          causalFallback temporaryFallback guard event isDeparture selected guardChecked
        exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
          ⟨guard, guardMember, Bool.and_eq_true_iff.mpr accepted⟩))

theorem relayed_certificates_supply_guard_inclusion_without_a_partial_oracle
    (rows wireRows : List Transfer) (subtable : ∀ row ∈ rows, row ∈ wireRows)
    (choices : Partial) (full : Complete) (compatible : Completes full choices)
    (key : Key) (start stop owner : Nat) (used : Key → Bool) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool) :
    Includes
      (fun actor => knownGuard rows choices key start stop owner actor used before)
      (fun actor => exactGuard rows full key start stop owner actor used before
        (relayFallback wireRows full before causalFallback) temporaryFallback) := by
  intro actor checked
  exact relayed_guard_credit_is_valid_on_every_compatible_selected_path rows wireRows subtable
    choices full compatible key start stop owner actor used before
    causalFallback temporaryFallback checked

theorem successful_relayed_scan_permits_the_actual_selected_component
    {source visit} (selected : Selected source visit)
    (rows wireRows : List Transfer) (subtable : ∀ row ∈ rows, row ∈ wireRows)
    (choices : Partial) (full : Complete) (compatible : Completes full choices)
    (key : Key) (start stop owner : Nat) (used : Key → Bool) (before : Nat → Nat → Bool)
    (causalFallback temporaryFallback : Transfer → Transfer → Bool)
    (after : Marks) (state : State) (valid : Valid state)
    (checked : guardedScan owner
      (fun actor => knownGuard rows choices key start stop owner actor used before)
      source empty = some after) :
    ∃ actualAfter, Permits owner
      (fun actor => exactGuard rows full key start stop owner actor used before
        (relayFallback wireRows full before causalFallback) temporaryFallback)
      (exactNeeds (fold visit.events state)) visit empty actualAfter := by
  exact guarded_scan_success_implies_actual_component_permission selected owner _ _
    (relayed_certificates_supply_guard_inclusion_without_a_partial_oracle
      rows wireRows subtable choices full compatible key start stop owner used before
      causalFallback temporaryFallback)
    after checked state valid

theorem unknown_relay_presence_grants_no_certificate
    (choices : Partial) (before : Nat → Nat → Bool) (owner : Nat)
    (guard departure relay : Transfer) (unknown : knownPresent choices relay = false) :
    relayCertificate choices before owner guard departure relay = false := by
  simp [relayCertificate, unknown]

theorem a_parallel_or_unordered_relay_grants_no_certificate
    (choices : Partial) (before : Nat → Nat → Bool) (owner : Nat)
    (guard departure relay : Transfer)
    (unordered : before guard.row relay.row = false ∨ before relay.row departure.row = false) :
    relayCertificate choices before owner guard departure relay = false := by
  rcases unordered with first | last
  · simp [relayCertificate, first]
  · simp [relayCertificate, last]

theorem a_possible_guard_return_keeps_the_exact_fallback
    (rows : List Transfer) (choices : Partial) (key : Key)
    (start stop owner actor : Nat) (used : Key → Bool) (before : Nat → Nat → Bool)
    (guard departure : Transfer) (returned : noPossibleReturn rows guard actor = false) :
    certificate rows choices key start stop owner actor used before guard departure = false := by
  simp [certificate, returned]

theorem an_unrelated_sender_cannot_supply_a_relay
    (choices : Partial) (before : Nat → Nat → Bool) (owner : Nat)
    (guard departure relay : Transfer)
    (notOrigin : relay.sender ≠ guard.sender) (notReceiver : relay.sender ≠ guard.receiver) :
    relayCertificate choices before owner guard departure relay = false := by
  simp [relayCertificate, notOrigin, notReceiver]

end Hibana.StructuralRelayedGuard

#print axioms Hibana.StructuralRelayedGuard.a_present_relay_survives_all_extra_scan_rows
#print axioms Hibana.StructuralRelayedGuard.a_relay_certificate_satisfies_the_unchanged_selected_guard
#print axioms Hibana.StructuralRelayedGuard.relayed_certificates_supply_guard_inclusion_without_a_partial_oracle
#print axioms Hibana.StructuralRelayedGuard.successful_relayed_scan_permits_the_actual_selected_component
