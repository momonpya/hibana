import Std

/-!
Exact singleton-root fast path for the construction-only reentry component
comparison. The Rust checker has two mutable parent arrays and two seeded-root
arrays. `component_root` first follows parents, then compresses the starting
path. If the starting actor already points to itself, neither loop changes an
array entry. Comparing two such actors therefore only compares their seeded
bits. The fallback is the unchanged original comparison.

The model retains both parent maps in the result, rather than proving only an
equal Boolean. Fuel gives a total specification for arbitrary maps, including
cyclic maps; the fast-path equality does not assume that other entries form a
valid forest. Actual finite-u8 representation and the production call site are
checked separately. This is not a claim of general Rust/Lean refinement.
-/

namespace Hibana.CompilerRootComparison

abbrev Parents := Nat → Nat
abbrev Seeds := Nat → Bool

def findRoot : Nat → Parents → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, parents, actor =>
      if parents actor = actor then some actor
      else findRoot fuel parents (parents actor)

def compress : Nat → Parents → Nat → Nat → Parents
  | 0, parents, _, _ => parents
  | fuel + 1, parents, actor, root =>
      if actor = root then parents
      else
        let next := parents actor
        let updated := fun key => if key = actor then root else parents key
        compress fuel updated next root

def componentRoot (fuel : Nat) (parents : Parents) (actor : Nat) :
    Option (Nat × Parents) := do
  let root ← findRoot (fuel + 1) parents actor
  pure (root, compress fuel parents actor root)

structure Forest where
  parents : Parents
  seeds : Seeds

structure Comparison where
  equal : Bool
  left : Forest
  right : Forest

def original (fuel actor : Nat) (left right : Forest) : Option Comparison := do
  let (a, leftParents) ← componentRoot fuel left.parents actor
  let (b, rightParents) ← componentRoot fuel right.parents actor
  pure {
    equal := decide (a = b) && (left.seeds a == right.seeds b)
    left := { left with parents := leftParents }
    right := { right with parents := rightParents }
  }

def singletonResult (actor : Nat) (left right : Forest) : Comparison := {
  equal := left.seeds actor == right.seeds actor
  left := left
  right := right
}

def fast (fuel actor : Nat) (left right : Forest) : Option Comparison :=
  if left.parents actor = actor ∧ right.parents actor = actor then
    some (singletonResult actor left right)
  else original fuel actor left right

theorem find_self_root (fuel actor : Nat) (parents : Parents)
    (root : parents actor = actor) :
    findRoot (fuel + 1) parents actor = some actor := by
  simp [findRoot, root]

theorem compress_self_root (fuel actor : Nat) (parents : Parents) :
    compress fuel parents actor actor = parents := by
  cases fuel <;> simp [compress]

/-- Both original loops are inert at a self-root, including every other entry
of the mutable parent array. -/
theorem component_self_root_preserves_all_parents
    (fuel actor : Nat) (parents : Parents) (root : parents actor = actor) :
    componentRoot fuel parents actor = some (actor, parents) := by
  unfold componentRoot
  rw [find_self_root fuel actor parents root]
  change some (actor, compress fuel parents actor actor) = some (actor, parents)
  rw [compress_self_root]

/-- The original comparison returns the exact original forests at two
self-roots, even when the seed bits differ. -/
theorem original_self_roots_preserve_comparison_and_state
    (fuel actor : Nat) (left right : Forest)
    (leftRoot : left.parents actor = actor)
    (rightRoot : right.parents actor = actor) :
    original fuel actor left right = some (singletonResult actor left right) := by
  unfold original
  rw [component_self_root_preserves_all_parents fuel actor left.parents leftRoot]
  rw [component_self_root_preserves_all_parents fuel actor right.parents rightRoot]
  change some {
    equal := decide (actor = actor) && (left.seeds actor == right.seeds actor)
    left := left
    right := right
  } = some (singletonResult actor left right)
  simp [singletonResult]

/-- All inputs agree, not only inputs selected by a measured application. The
non-singleton case executes exactly the original implementation. -/
theorem fast_comparison_is_exact
    (fuel actor : Nat) (left right : Forest) :
    fast fuel actor left right = original fuel actor left right := by
  unfold fast
  split
  · rename_i roots
    exact (original_self_roots_preserve_comparison_and_state
      fuel actor left right roots.1 roots.2).symm
  · rfl

/-- Any remaining actor scan or permission continuation sees the same result
and the same parent/seed maps. -/
theorem every_continuation_is_unchanged {Result : Type}
    (observe : Option Comparison → Result)
    (fuel actor : Nat) (left right : Forest) :
    observe (fast fuel actor left right) =
      observe (original fuel actor left right) :=
  congrArg observe (fast_comparison_is_exact fuel actor left right)

#print axioms find_self_root
#print axioms compress_self_root
#print axioms component_self_root_preserves_all_parents
#print axioms original_self_roots_preserve_comparison_and_state
#print axioms fast_comparison_is_exact
#print axioms every_continuation_is_unchanged

end Hibana.CompilerRootComparison

namespace Hibana.CompilerRootComparison.ActorDomain

/-- The domain belongs to immutable actual physical event operands. Resource
keys only supply a Boolean seed to an edge; they are not inserted as actors. -/
def used (events : List (Nat × Nat)) (actor : Nat) : Bool :=
  events.any fun pair => pair.1 == actor || pair.2 == actor

/-- Filtering an ascending dense actor scan retains its order. -/
def sparse (events : List (Nat × Nat)) (bound : Nat) : List Nat :=
  (List.range bound).filter (used events)

/-- Pointwise form of marking the two actual event operands in compiler
scratch. Repeated operands keep one membership bit. -/
def markPair (pair : Nat × Nat) (marked : Nat → Bool) : Nat → Bool :=
  fun actor => (pair.1 == actor || pair.2 == actor) || marked actor

def collect : List (Nat × Nat) → (Nat → Bool) → Nat → Bool
  | [], marked => marked
  | pair :: rest, marked => collect rest (markPair pair marked)

theorem collecting_actual_operands_is_exact
    (events : List (Nat × Nat)) (marked : Nat → Bool) (actor : Nat) :
    collect events marked actor = (used events actor || marked actor) := by
  induction events generalizing marked with
  | nil => rfl
  | cons pair rest induction =>
      rw [collect, induction]
      change (used rest actor ||
        ((pair.1 == actor || pair.2 == actor) || marked actor)) =
        (((pair.1 == actor || pair.2 == actor) || used rest actor) || marked actor)
      rw [Bool.or_left_comm]
      simp only [Bool.or_assoc]

/-- The specialization is disabled when any actual event operand is a
conditional reference. The original dense path remains available. -/
def allConcrete : List (Nat × Nat) → Bool
  | [] => true
  | pair :: rest =>
      (decide (pair.1 < 256) && decide (pair.2 < 256)) && allConcrete rest

theorem constant_event_operands_are_bounded (events : List (Nat × Nat))
    (checked : allConcrete events = true) (pair : Nat × Nat)
    (present : pair ∈ events) : pair.1 < 256 ∧ pair.2 < 256 := by
  induction events with
  | nil => cases present
  | cons first rest induction =>
      have checkedParts := Bool.and_eq_true_iff.mp checked
      cases present with
      | head =>
          have firstParts := Bool.and_eq_true_iff.mp checkedParts.1
          exact ⟨of_decide_eq_true firstParts.1, of_decide_eq_true firstParts.2⟩
      | tail _ earlier => exact induction checkedParts.2 earlier

def includeBound (bound reference : Nat) : Nat :=
  if reference < 256 ∧ bound ≤ reference then reference + 1 else bound

theorem including_an_actor_never_lowers_the_bound (bound reference : Nat) :
    bound ≤ includeBound bound reference := by
  unfold includeBound
  split <;> omega

theorem every_included_constant_is_below_the_bound (bound reference : Nat)
    (constant : reference < 256) : reference < includeBound bound reference := by
  unfold includeBound
  by_cases compared : bound ≤ reference
  · rw [if_pos ⟨constant, compared⟩]
    exact Nat.lt_succ_self reference
  · rw [if_neg (fun included => compared included.2)]
    exact Nat.lt_of_not_ge compared

/-- The initial bound can already contain roots from unrelated actor choices.
Every event pair is still included; list order is arbitrary. -/
def boundAfter : List (Nat × Nat) → Nat → Nat
  | [], bound => bound
  | pair :: rest, bound =>
      boundAfter rest (includeBound (includeBound bound pair.1) pair.2)

theorem event_scan_never_lowers_the_bound (events : List (Nat × Nat)) (bound : Nat) :
    bound ≤ boundAfter events bound := by
  induction events generalizing bound with
  | nil => exact Nat.le_refl bound
  | cons pair rest induction =>
      exact Nat.le_trans (including_an_actor_never_lowers_the_bound bound pair.1)
        (Nat.le_trans
          (including_an_actor_never_lowers_the_bound (includeBound bound pair.1) pair.2)
          (induction (includeBound (includeBound bound pair.1) pair.2)))

theorem every_actual_operand_is_inside_the_computed_bound
    (events : List (Nat × Nat)) (bound : Nat) (pair : Nat × Nat)
    (present : pair ∈ events) (constant : pair.1 < 256 ∧ pair.2 < 256) :
    pair.1 < boundAfter events bound ∧ pair.2 < boundAfter events bound := by
  induction events generalizing bound with
  | nil => cases present
  | cons first rest induction =>
      cases present with
      | head =>
          have firstBound := every_included_constant_is_below_the_bound
            bound pair.1 constant.1
          have secondBound := every_included_constant_is_below_the_bound
            (includeBound bound pair.1) pair.2 constant.2
          have restBound := event_scan_never_lowers_the_bound rest
            (includeBound (includeBound bound pair.1) pair.2)
          exact ⟨Nat.lt_of_lt_of_le firstBound
              (Nat.le_trans (including_an_actor_never_lowers_the_bound
                (includeBound bound pair.1) pair.2) restBound),
            Nat.lt_of_lt_of_le secondBound restBound⟩
      | tail _ earlier =>
          exact induction (includeBound (includeBound bound first.1) first.2) earlier

theorem every_real_sender_is_used (events : List (Nat × Nat))
    (pair : Nat × Nat) (present : pair ∈ events) : used events pair.1 = true := by
  induction present with
  | head rest =>
      change ((pair.1 == pair.1 || pair.2 == pair.1) || used rest pair.1) = true
      have self : (pair.1 == pair.1) = true := by
        change decide (pair.1 = pair.1) = true
        exact decide_eq_true rfl
      simp only [self, Bool.true_or]
  | tail first present induction =>
      change ((first.1 == pair.1 || first.2 == pair.1) || used _ pair.1) = true
      rw [induction]
      exact Bool.or_true _

theorem every_real_receiver_is_used (events : List (Nat × Nat))
    (pair : Nat × Nat) (present : pair ∈ events) : used events pair.2 = true := by
  induction present with
  | head rest =>
      change ((pair.1 == pair.2 || pair.2 == pair.2) || used rest pair.2) = true
      have self : (pair.2 == pair.2) = true := by
        change decide (pair.2 = pair.2) = true
        exact decide_eq_true rfl
      simp only [self, Bool.or_true, Bool.true_or]
  | tail first present induction =>
      change ((first.1 == pair.2 || first.2 == pair.2) || used _ pair.2) = true
      rw [induction]
      exact Bool.or_true _

theorem every_bounded_sender_is_in_sparse (events : List (Nat × Nat))
    (pair : Nat × Nat) (present : pair ∈ events) (bound : Nat)
    (bounded : pair.1 < bound) : pair.1 ∈ sparse events bound := by
  exact List.mem_filter.mpr
    ⟨List.mem_range.mpr bounded, every_real_sender_is_used events pair present⟩

theorem every_bounded_receiver_is_in_sparse (events : List (Nat × Nat))
    (pair : Nat × Nat) (present : pair ∈ events) (bound : Nat)
    (bounded : pair.2 < bound) : pair.2 ∈ sparse events bound := by
  exact List.mem_filter.mpr
    ⟨List.mem_range.mpr bounded, every_real_receiver_is_used events pair present⟩

theorem every_concrete_source_operand_is_in_the_sparse_domain
    (events : List (Nat × Nat)) (checked : allConcrete events = true)
    (bound : Nat) (pair : Nat × Nat) (present : pair ∈ events) :
    pair.1 ∈ sparse events (boundAfter events bound) ∧
      pair.2 ∈ sparse events (boundAfter events bound) := by
  have bounded := every_actual_operand_is_inside_the_computed_bound events bound pair
    present (constant_event_operands_are_bounded events checked pair present)
  exact ⟨every_bounded_sender_is_in_sparse events pair present _ bounded.1,
    every_bounded_receiver_is_in_sparse events pair present _ bounded.2⟩

structure ParentFrame (active : Nat → Bool) (parents : Parents) : Prop where
  outside : ∀ actor, active actor = false → parents actor = actor
  inside : ∀ actor, active actor = true → active (parents actor) = true

structure Supported (active : Nat → Bool) (forest : Forest) : Prop where
  parents : ParentFrame active forest.parents
  seeds : ∀ actor, active actor = false → forest.seeds actor = false

def initial : Forest := { parents := id, seeds := fun _ => false }

theorem initial_is_supported (active : Nat → Bool) : Supported active initial := by
  constructor
  · constructor
    · intro actor _
      rfl
    · intro actor included
      exact included
  · intro actor _
    rfl

def writeParent (parents : Parents) (actor root : Nat) : Parents :=
  fun key => if key = actor then root else parents key

theorem active_parent_write_preserves_frame (active : Nat → Bool)
    (parents : Parents) (frame : ParentFrame active parents)
    (actor root : Nat) (actorActive : active actor = true)
    (rootActive : active root = true) :
    ParentFrame active (writeParent parents actor root) := by
  constructor
  · intro key outside
    have distinct : key ≠ actor := by
      intro same
      subst key
      simp [actorActive] at outside
    simp only [writeParent, if_neg distinct]
    exact frame.outside key outside
  · intro key inside
    by_cases same : key = actor
    · subst key
      simpa only [writeParent, if_pos rfl] using rootActive
    · simp only [writeParent, if_neg same]
      exact frame.inside key inside

theorem finding_an_active_root_stays_inside (active : Nat → Bool)
    (fuel : Nat) (parents : Parents) (frame : ParentFrame active parents)
    (actor root : Nat) (actorActive : active actor = true)
    (found : findRoot fuel parents actor = some root) : active root = true := by
  induction fuel generalizing actor with
  | zero => simp [findRoot] at found
  | succ fuel induction =>
      unfold findRoot at found
      split at found
      · have same : actor = root := Option.some.inj found
        exact same ▸ actorActive
      · exact induction (parents actor) (frame.inside actor actorActive) found

theorem compression_preserves_frame (active : Nat → Bool)
    (fuel : Nat) (parents : Parents) (frame : ParentFrame active parents)
    (actor root : Nat) (actorActive : active actor = true)
    (rootActive : active root = true) :
    ParentFrame active (compress fuel parents actor root) := by
  induction fuel generalizing parents actor with
  | zero => exact frame
  | succ fuel induction =>
      unfold compress
      split
      · exact frame
      · exact induction (writeParent parents actor root)
          (active_parent_write_preserves_frame active parents frame
            actor root actorActive rootActive)
          (parents actor) (frame.inside actor actorActive)

theorem component_root_preserves_frame (active : Nat → Bool)
    (fuel actor : Nat) (parents : Parents) (frame : ParentFrame active parents)
    (root : Nat) (result : Parents)
    (returned : componentRoot fuel parents actor = some (root, result)) :
    ParentFrame active result := by
  cases actorActive : active actor with
  | false =>
      rw [component_self_root_preserves_all_parents fuel actor parents
        (frame.outside actor actorActive)] at returned
      have same := Option.some.inj returned
      cases same
      exact frame
  | true =>
      unfold componentRoot at returned
      cases found : findRoot (fuel + 1) parents actor with
      | none => simp [found] at returned
      | some foundRoot =>
          have rootActive := finding_an_active_root_stays_inside active
            (fuel + 1) parents frame actor foundRoot actorActive found
          simp only [found] at returned
          change some (foundRoot, compress fuel parents actor foundRoot) =
            some (root, result) at returned
          have same := Option.some.inj returned
          cases same
          exact compression_preserves_frame active fuel parents frame
            actor root actorActive rootActive

theorem component_root_returns_an_active_root (active : Nat → Bool)
    (fuel actor : Nat) (parents : Parents) (frame : ParentFrame active parents)
    (actorActive : active actor = true) (root : Nat) (result : Parents)
    (returned : componentRoot fuel parents actor = some (root, result)) :
    active root = true := by
  unfold componentRoot at returned
  cases found : findRoot (fuel + 1) parents actor with
  | none => simp [found] at returned
  | some foundRoot =>
      have rootActive := finding_an_active_root_stays_inside active
        (fuel + 1) parents frame actor foundRoot actorActive found
      simp only [found] at returned
      change some (foundRoot, compress fuel parents actor foundRoot) =
        some (root, result) at returned
      have same := Option.some.inj returned
      cases same
      exact rootActive

def writeSeed (seeds : Seeds) (actor : Nat) (value : Bool) : Seeds :=
  fun key => if key = actor then value else seeds key

def joinKnown (forest : Forest) (parents : Parents) (left right : Nat)
    (seed : Bool) : Forest :=
  let marked := seed || forest.seeds left || forest.seeds right
  if left < right then
    { parents := writeParent parents right left
      seeds := writeSeed forest.seeds left marked }
  else
    { parents := writeParent parents left right
      seeds := writeSeed forest.seeds right marked }

theorem joining_active_roots_preserves_support (active : Nat → Bool)
    (forest : Forest) (supported : Supported active forest)
    (parents : Parents) (frame : ParentFrame active parents)
    (left right : Nat) (leftActive : active left = true)
    (rightActive : active right = true) (seed : Bool) :
    Supported active (joinKnown forest parents left right seed) := by
  unfold joinKnown
  split
  · constructor
    · exact active_parent_write_preserves_frame active parents frame
        right left rightActive leftActive
    · intro actor outside
      have distinct : actor ≠ left := by
        intro same
        subst actor
        simp [leftActive] at outside
      simp only [writeSeed, if_neg distinct]
      exact supported.seeds actor outside
  · constructor
    · exact active_parent_write_preserves_frame active parents frame
        left right leftActive rightActive
    · intro actor outside
      have distinct : actor ≠ right := by
        intro same
        subst actor
        simp [rightActive] at outside
      simp only [writeSeed, if_neg distinct]
      exact supported.seeds actor outside

def union (fuel sender receiver : Nat) (seed : Bool) (forest : Forest) :
    Option Forest := do
  let (left, first) ← componentRoot fuel forest.parents sender
  let (right, second) ← componentRoot fuel first receiver
  pure (joinKnown forest second left right seed)

theorem every_real_union_preserves_support (active : Nat → Bool)
    (fuel sender receiver : Nat) (seed : Bool) (forest : Forest)
    (supported : Supported active forest)
    (senderActive : active sender = true) (receiverActive : active receiver = true)
    (result : Forest) (returned : union fuel sender receiver seed forest = some result) :
    Supported active result := by
  unfold union at returned
  cases firstRoot : componentRoot fuel forest.parents sender with
  | none => simp [firstRoot] at returned
  | some firstPair =>
      rcases firstPair with ⟨left, first⟩
      have firstFrame := component_root_preserves_frame active fuel sender
        forest.parents supported.parents left first firstRoot
      have leftActive := component_root_returns_an_active_root active fuel sender
        forest.parents supported.parents senderActive left first firstRoot
      cases secondRoot : componentRoot fuel first receiver with
      | none => simp [firstRoot, secondRoot] at returned
      | some secondPair =>
          rcases secondPair with ⟨right, second⟩
          have secondFrame := component_root_preserves_frame active fuel receiver
            first firstFrame right second secondRoot
          have rightActive := component_root_returns_an_active_root active fuel receiver
            first firstFrame receiverActive right second secondRoot
          rw [firstRoot] at returned
          change (do
            let pair ← componentRoot fuel first receiver
            pure (joinKnown forest pair.2 left pair.1 seed)) = some result at returned
          rw [secondRoot] at returned
          change some (joinKnown forest second left right seed) = some result at returned
          have same := Option.some.inj returned
          cases same
          exact joining_active_roots_preserves_support active forest supported
            second secondFrame left right leftActive rightActive seed

/-- A bounded constant ActorRef decodes to the same u8 value; no choice or
logical-resource identity can supply a different union operand. -/
theorem every_decoded_source_union_preserves_support
    (events : List (Nat × Nat)) (checked : allConcrete events = true)
    (pair : Nat × Nat) (present : pair ∈ events) (fuel : Nat) (seed : Bool)
    (forest result : Forest) (supported : Supported (used events) forest)
    (returned : union fuel (pair.1 % 256) (pair.2 % 256) seed forest = some result) :
    Supported (used events) result := by
  have bounded := constant_event_operands_are_bounded events checked pair present
  rw [Nat.mod_eq_of_lt bounded.1, Nat.mod_eq_of_lt bounded.2] at returned
  exact every_real_union_preserves_support (used events) fuel pair.1 pair.2 seed forest
    supported (every_real_sender_is_used events pair present)
    (every_real_receiver_is_used events pair present) result returned

theorem comparison_preserves_support (active : Nat → Bool)
    (fuel actor : Nat) (left right : Forest)
    (leftSupported : Supported active left) (rightSupported : Supported active right)
    (result : Comparison) (returned : original fuel actor left right = some result) :
    Supported active result.left ∧ Supported active result.right := by
  unfold original at returned
  cases firstRoot : componentRoot fuel left.parents actor with
  | none => simp [firstRoot] at returned
  | some firstPair =>
      rcases firstPair with ⟨a, first⟩
      cases secondRoot : componentRoot fuel right.parents actor with
      | none => simp [firstRoot, secondRoot] at returned
      | some secondPair =>
          rcases secondPair with ⟨b, second⟩
          simp only [firstRoot, secondRoot] at returned
          change some {
            equal := decide (a = b) && (left.seeds a == right.seeds b)
            left := { left with parents := first }
            right := { right with parents := second }
          } = some result at returned
          have same := Option.some.inj returned
          cases same
          exact ⟨
            ⟨component_root_preserves_frame active fuel actor left.parents
              leftSupported.parents a first firstRoot, leftSupported.seeds⟩,
            ⟨component_root_preserves_frame active fuel actor right.parents
              rightSupported.parents b second secondRoot, rightSupported.seeds⟩⟩

def unchanged (left right : Forest) : Comparison :=
  { equal := true, left := left, right := right }

theorem every_omitted_comparison_is_state_inert (active : Nat → Bool)
    (fuel actor : Nat) (left right : Forest)
    (leftSupported : Supported active left) (rightSupported : Supported active right)
    (outside : active actor = false) :
    original fuel actor left right = some (unchanged left right) := by
  rw [original_self_roots_preserve_comparison_and_state fuel actor left right
    (leftSupported.parents.outside actor outside)
    (rightSupported.parents.outside actor outside)]
  simp only [singletonResult, leftSupported.seeds actor outside,
    rightSupported.seeds actor outside, unchanged]
  rfl

def compareAll (fuel : Nat) : List Nat → Forest → Forest → Option Comparison
  | [], left, right => some (unchanged left right)
  | actor :: rest, left, right => do
      let result ← original fuel actor left right
      if result.equal then compareAll fuel rest result.left result.right else pure result

theorem filtering_the_scan_is_exact (active : Nat → Bool)
    (fuel : Nat) (actors : List Nat) (left right : Forest)
    (leftSupported : Supported active left) (rightSupported : Supported active right) :
    compareAll fuel (actors.filter active) left right =
      compareAll fuel actors left right := by
  induction actors generalizing left right with
  | nil => rfl
  | cons actor rest induction =>
      cases included : active actor with
      | false =>
          have inert := every_omitted_comparison_is_state_inert active
            fuel actor left right leftSupported rightSupported included
          simp only [List.filter_cons, included, Bool.false_eq_true, if_false]
          simp only [compareAll, inert]
          change compareAll fuel (rest.filter active) left right =
            compareAll fuel rest left right
          exact induction left right leftSupported rightSupported
      | true =>
          simp only [List.filter_cons, included, if_true, compareAll]
          cases step : original fuel actor left right with
          | none => rfl
          | some result =>
              have frames := comparison_preserves_support active fuel actor
                left right leftSupported rightSupported result step
              change (if result.equal then
                compareAll fuel (rest.filter active) result.left result.right
                else some result) =
                (if result.equal then compareAll fuel rest result.left result.right
                else some result)
              cases passed : result.equal with
              | false => rfl
              | true => exact induction result.left result.right frames.1 frames.2

theorem sparse_ascending_scan_preserves_rejection_and_final_forests
    (events : List (Nat × Nat)) (bound fuel : Nat) (left right : Forest)
    (leftSupported : Supported (used events) left)
    (rightSupported : Supported (used events) right) :
    compareAll fuel (sparse events bound) left right =
      compareAll fuel (List.range bound) left right :=
  filtering_the_scan_is_exact (used events) fuel (List.range bound) left right
    leftSupported rightSupported

def compareFastAll (fuel : Nat) : List Nat → Forest → Forest → Option Comparison
  | [], left, right => some (unchanged left right)
  | actor :: rest, left, right => do
      let result ← fast fuel actor left right
      if result.equal then compareFastAll fuel rest result.left result.right else pure result

theorem the_existing_singleton_shortcut_preserves_the_whole_scan
    (fuel : Nat) (actors : List Nat) (left right : Forest) :
    compareFastAll fuel actors left right = compareAll fuel actors left right := by
  induction actors generalizing left right with
  | nil => rfl
  | cons actor rest induction =>
      simp only [compareFastAll, compareAll, fast_comparison_is_exact]
      cases step : original fuel actor left right with
      | none => rfl
      | some result =>
          change (if result.equal then compareFastAll fuel rest result.left result.right
            else some result) =
            (if result.equal then compareAll fuel rest result.left result.right else some result)
          cases result.equal with
          | false => rfl
          | true => exact induction result.left result.right

theorem optimized_sparse_scan_is_the_original_dense_scan
    (events : List (Nat × Nat)) (bound fuel : Nat) (left right : Forest)
    (leftSupported : Supported (used events) left)
    (rightSupported : Supported (used events) right) :
    compareFastAll fuel (sparse events bound) left right =
      compareAll fuel (List.range bound) left right := by
  rw [the_existing_singleton_shortcut_preserves_the_whole_scan]
  exact sparse_ascending_scan_preserves_rejection_and_final_forests
    events bound fuel left right leftSupported rightSupported

#print axioms every_real_sender_is_used
#print axioms collecting_actual_operands_is_exact
#print axioms every_real_receiver_is_used
#print axioms every_bounded_sender_is_in_sparse
#print axioms every_bounded_receiver_is_in_sparse
#print axioms constant_event_operands_are_bounded
#print axioms including_an_actor_never_lowers_the_bound
#print axioms every_included_constant_is_below_the_bound
#print axioms event_scan_never_lowers_the_bound
#print axioms every_actual_operand_is_inside_the_computed_bound
#print axioms every_concrete_source_operand_is_in_the_sparse_domain
#print axioms initial_is_supported
#print axioms active_parent_write_preserves_frame
#print axioms finding_an_active_root_stays_inside
#print axioms compression_preserves_frame
#print axioms component_root_preserves_frame
#print axioms component_root_returns_an_active_root
#print axioms joining_active_roots_preserves_support
#print axioms every_real_union_preserves_support
#print axioms every_decoded_source_union_preserves_support
#print axioms comparison_preserves_support
#print axioms every_omitted_comparison_is_state_inert
#print axioms filtering_the_scan_is_exact
#print axioms sparse_ascending_scan_preserves_rejection_and_final_forests
#print axioms the_existing_singleton_shortcut_preserves_the_whole_scan
#print axioms optimized_sparse_scan_is_the_original_dense_scan

end Hibana.CompilerRootComparison.ActorDomain
