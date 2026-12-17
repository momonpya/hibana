import Hibana.DescriptorTopology

namespace Hibana.OfferContinuationDiscovery

/-- Original local-row interval of one literal Route arm, including its full
scope identity. These are descriptor facts, not live choice or progress. -/
structure Arm where
  scope : Nat
  branch : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- One source-derived actor-local row. `actorLocal = none` is unresolved;
the normalizer must not turn it into readiness or reject it as foreign. -/
structure Row where
  index : Nat
  view : Nat
  lane : Nat
  completed : Bool
  actorLocal : Option Bool
  arms : List Arm
  deriving DecidableEq, Repr

abbrev Selection := Nat → Option Nat

def excluded (selected : Selection) (arm : Arm) : Bool :=
  match selected arm.scope with
  | none => false
  | some chosen => decide (chosen ≠ arm.branch)

def firstExcluded (selected : Selection) : List Arm → Option Arm
  | [] => none
  | arm :: rest =>
      if excluded selected arm then some arm else firstExcluded selected rest

private theorem firstExcluded_some {selected : Selection} {arms : List Arm} {arm : Arm}
    (found : firstExcluded selected arms = some arm) :
    arm ∈ arms ∧ excluded selected arm = true := by
  induction arms with
  | nil => simp [firstExcluded] at found
  | cons head rest ih =>
      by_cases rejected : excluded selected head = true
      · simp [firstExcluded, rejected] at found
        subst arm
        exact ⟨by simp, rejected⟩
      · have notRejected : excluded selected head = false := by
          cases h : excluded selected head <;> simp_all
        have tailFound : firstExcluded selected rest = some arm := by
          simpa [firstExcluded, notRejected] using found
        obtain ⟨member, bad⟩ := ih tailFound
        exact ⟨by simp [member], bad⟩

private theorem firstExcluded_none {selected : Selection} {arms : List Arm}
    (empty : firstExcluded selected arms = none) :
    ∀ arm ∈ arms, excluded selected arm = false := by
  induction arms with
  | nil => simp
  | cons head rest ih =>
      by_cases rejected : excluded selected head = true
      · simp [firstExcluded, rejected] at empty
      · have notRejected : excluded selected head = false := by
          cases h : excluded selected head <;> simp_all
        have tailEmpty : firstExcluded selected rest = none := by
          simpa [firstExcluded, notRejected] using empty
        intro arm member
        rcases List.mem_cons.mp member with same | later
        · subst arm
          exact notRejected
        · exact ih tailEmpty arm later

def Potential (selected : Selection) (row : Row) : Prop :=
  row.completed = false ∧ firstExcluded selected row.arms = none ∧
    row.actorLocal ≠ some false

/-- Exactly the three existing skip classes, before normal row admission. -/
def Closed (selected : Selection) (row : Row) : Prop :=
  row.completed = true ∨
    (∃ arm ∈ row.arms, excluded selected arm = true) ∨
    row.actorLocal = some false

theorem potential_is_not_closed {selected : Selection} {row : Row}
    (live : Potential selected row) : ¬ Closed selected row := by
  rcases live with ⟨unfinished, compatible, notForeign⟩
  rintro (done | ⟨arm, member, bad⟩ | foreign)
  · simp [unfinished] at done
  · have good := firstExcluded_none compatible arm member
    simp [good] at bad
  · exact notForeign foreign

def Increasing : List Row → Prop
  | [] => True
  | row :: rest => (∀ later ∈ rest, row.index < later.index) ∧ Increasing rest

def ArmBounds (rows : List Row) : Prop :=
  ∀ row ∈ rows, ∀ arm ∈ row.arms, arm.first ≤ row.index ∧ row.index < arm.stop

/-- Exact original arm ranges include every actor-local row inside them,
including other views. A jump is not justified by the current view alone. -/
def ArmCoverage (rows : List Row) : Prop :=
  ∀ row ∈ rows, ∀ arm ∈ row.arms, ∀ later ∈ rows,
    arm.first ≤ later.index → later.index < arm.stop → arm ∈ later.arms

theorem excluded_arm_jump_strictly_advances
    {rows : List Row} (bounds : ArmBounds rows)
    {row : Row} (member : row ∈ rows) {arm : Arm} (inside : arm ∈ row.arms) :
    row.index < arm.stop := (bounds row member arm inside).2

/-- An original excluded-arm jump cannot cross a later compatible target.
The endpoint follows from original interval coverage, not from assuming the
normalizer reaches the target. -/
theorem excluded_arm_jump_cannot_cross_compatible_target
    {selected : Selection} {rows : List Row}
    (bounds : ArmBounds rows) (coverage : ArmCoverage rows)
    {row target : Row} (member : row ∈ rows) (targetMember : target ∈ rows)
    (before : row.index ≤ target.index) {arm : Arm} (inside : arm ∈ row.arms)
    (bad : excluded selected arm = true)
    (compatible : firstExcluded selected target.arms = none) :
    arm.stop ≤ target.index := by
  by_cases bounded : arm.stop ≤ target.index
  · exact bounded
  exfalso
  have first := (bounds row member arm inside).1
  have targetInside : target.index < arm.stop := by omega
  have memberTarget := coverage row member arm inside target targetMember
    (by omega) targetInside
  have good := firstExcluded_none compatible arm memberTarget
  simp [good] at bad

/-- Ordered-slice implementation of find_view_lane_step: a lower-bound skip
models its binary search, while excluded arms can advance that bound. -/
def scan (selected : Selection) : List Row → Nat → Option Row
  | [], _ => none
  | row :: rest, start =>
      if row.index < start then scan selected rest start
      else if row.completed then scan selected rest (row.index + 1)
      else match firstExcluded selected row.arms with
        | some arm => scan selected rest arm.stop
        | none =>
            if row.actorLocal = some false then scan selected rest (row.index + 1)
            else some row

theorem scan_result_is_original_member
    {selected : Selection} {rows : List Row} {start : Nat} {result : Row}
    (found : scan selected rows start = some result) : result ∈ rows := by
  induction rows generalizing start with
  | nil => simp [scan] at found
  | cons row rest ih =>
      by_cases before : row.index < start
      · have tail := ih (by simpa [scan, before] using found)
        exact by simp [tail]
      · by_cases done : row.completed = true
        · have tail := ih (by simpa [scan, before, done] using found)
          exact by simp [tail]
        · have unfinished : row.completed = false := by
            cases h : row.completed <;> simp_all
          cases exclusion : firstExcluded selected row.arms with
          | some arm =>
              have tail := ih (by simpa [scan, before, unfinished, exclusion] using found)
              exact by simp [tail]
          | none =>
              by_cases foreign : row.actorLocal = some false
              · have tail := ih (by simpa [scan, before, unfinished, exclusion, foreign] using found)
                exact by simp [tail]
              · have same : row = result := by
                  simpa [scan, before, unfinished, exclusion, foreign] using found
                subst result
                simp

theorem scan_result_is_potential
    {selected : Selection} {rows : List Row} {start : Nat} {result : Row}
    (found : scan selected rows start = some result) : Potential selected result := by
  induction rows generalizing start with
  | nil => simp [scan] at found
  | cons row rest ih =>
      by_cases before : row.index < start
      · exact ih (by simpa [scan, before] using found)
      · by_cases done : row.completed = true
        · exact ih (by simpa [scan, before, done] using found)
        · have unfinished : row.completed = false := by
            cases h : row.completed <;> simp_all
          cases exclusion : firstExcluded selected row.arms with
          | some arm => exact ih (by simpa [scan, before, unfinished, exclusion] using found)
          | none =>
              by_cases foreign : row.actorLocal = some false
              · exact ih (by simpa [scan, before, unfinished, exclusion, foreign] using found)
              · have same : row = result := by
                  simpa [scan, before, unfinished, exclusion, foreign] using found
                subst result
                exact ⟨unfinished, exclusion, foreign⟩

/-- Every proper-prefix row has a concrete existing skip reason. Neither
candidate discovery nor readiness is a premise. -/
theorem first_potential_row_is_discovered
    {selected : Selection} {rows : List Row}
    (ordered : Increasing rows) (bounds : ArmBounds rows) (coverage : ArmCoverage rows)
    {target : Row} (member : target ∈ rows) (live : Potential selected target)
    {start : Nat} (startsBefore : start ≤ target.index)
    (closedPrefix : ∀ row ∈ rows, start ≤ row.index → row.index < target.index →
      Closed selected row) :
    scan selected rows start = some target := by
  induction rows generalizing start with
  | nil => simp at member
  | cons row rest ih =>
      have orderedRest : Increasing rest := ordered.2
      have boundsRest : ArmBounds rest := by
        intro candidate inRest arm inArm
        exact bounds candidate (by simp [inRest]) arm inArm
      have coverageRest : ArmCoverage rest := by
        intro candidate inRest arm inArm later laterRest first last
        exact coverage candidate (by simp [inRest]) arm inArm later
          (by simp [laterRest]) first last
      rcases List.mem_cons.mp member with same | targetRest
      · subst target
        have notBefore : ¬ row.index < start := by omega
        rcases live with ⟨unfinished, compatible, notForeign⟩
        simp [scan, notBefore, unfinished, compatible, notForeign]
      · have headBefore : row.index < target.index := ordered.1 target targetRest
        have recurse : ∀ next, start ≤ next → next ≤ target.index →
            scan selected rest next = some target := by
          intro next advancing bounded
          apply ih orderedRest boundsRest coverageRest targetRest bounded
          intro earlier earlierRest nextBefore targetAfter
          exact closedPrefix earlier (by simp [earlierRest]) (by omega) targetAfter
        by_cases before : row.index < start
        · simpa [scan, before] using recurse start (by omega) startsBefore
        · have startsAtRow : start ≤ row.index := by omega
          have closed := closedPrefix row (by simp) startsAtRow headBefore
          by_cases done : row.completed = true
          · simpa [scan, before, done] using recurse (row.index + 1) (by omega) (by omega)
          · have unfinished : row.completed = false := by
              cases h : row.completed <;> simp_all
            cases exclusion : firstExcluded selected row.arms with
            | some arm =>
                obtain ⟨inArm, bad⟩ := firstExcluded_some exclusion
                have nextAfter := excluded_arm_jump_strictly_advances bounds
                  (by simp : row ∈ row :: rest) inArm
                have nextBefore := excluded_arm_jump_cannot_cross_compatible_target
                  bounds coverage (by simp : row ∈ row :: rest)
                  (by simp [targetRest] : target ∈ row :: rest)
                  (by omega) inArm bad live.2.1
                simpa [scan, before, unfinished, exclusion] using
                  recurse arm.stop (by omega) nextBefore
            | none =>
                by_cases foreign : row.actorLocal = some false
                · simpa [scan, before, unfinished, exclusion, foreign] using
                    recurse (row.index + 1) (by omega) (by omega)
                · exact False.elim (potential_is_not_closed
                    ⟨unfinished, exclusion, foreign⟩ closed)

def Matches (view lane : Nat) (row : Row) : Prop := row.view = view ∧ row.lane = lane

instance (view lane : Nat) (row : Row) : Decidable (Matches view lane row) :=
  inferInstanceAs (Decidable (row.view = view ∧ row.lane = lane))

def viewLane (rows : List Row) (view lane : Nat) : List Row :=
  rows.filter fun row => decide (Matches view lane row)

theorem view_lane_index_has_exact_members
    {rows : List Row} {view lane : Nat} {row : Row} :
    row ∈ viewLane rows view lane ↔ row ∈ rows ∧ Matches view lane row := by
  simp [viewLane]

theorem view_lane_index_preserves_strict_order
    {rows : List Row} (ordered : Increasing rows) (view lane : Nat) :
    Increasing (viewLane rows view lane) := by
  induction rows with
  | nil => simp [viewLane, Increasing]
  | cons row rest ih =>
      by_cases sameViewLane : Matches view lane row
      · simp only [viewLane, List.filter_cons, sameViewLane, decide_true]
        constructor
        · intro later member
          exact ordered.1 later (view_lane_index_has_exact_members.mp member).1
        · exact ih ordered.2
      · simpa [viewLane, sameViewLane] using ih ordered.2

def normalize (selected : Selection) (rows : List Row) (view lane seed : Nat) : Option Row :=
  scan selected (viewLane rows view lane) seed

theorem normalization_returns_exact_view_lane
    {selected : Selection} {rows : List Row} {view lane seed : Nat} {result : Row}
    (found : normalize selected rows view lane seed = some result) :
    result ∈ rows ∧ Matches view lane result ∧ Potential selected result := by
  have member := scan_result_is_original_member found
  have exactMember := view_lane_index_has_exact_members.mp member
  exact ⟨exactMember.1, exactMember.2, scan_result_is_potential found⟩

theorem normalization_discovers_from_original_seed
    {selected : Selection} {rows : List Row} (ordered : Increasing rows)
    (bounds : ArmBounds rows) (coverage : ArmCoverage rows)
    {view lane seed : Nat} {target : Row} (member : target ∈ rows)
    (sameViewLane : Matches view lane target) (live : Potential selected target)
    (startsBefore : seed ≤ target.index)
    (closedPrefix : ∀ row ∈ rows, Matches view lane row → seed ≤ row.index →
      row.index < target.index → Closed selected row) :
    normalize selected rows view lane seed = some target := by
  apply first_potential_row_is_discovered
      (view_lane_index_preserves_strict_order ordered view lane)
  · intro row present arm inside
    exact bounds row (view_lane_index_has_exact_members.mp present).1 arm inside
  · intro row present arm inside later laterPresent first last
    exact coverage row (view_lane_index_has_exact_members.mp present).1 arm inside later
      (view_lane_index_has_exact_members.mp laterPresent).1 first last
  · exact view_lane_index_has_exact_members.mpr ⟨member, sameViewLane⟩
  · exact live
  · exact startsBefore
  · intro row present first last
    obtain ⟨original, sameLane⟩ := view_lane_index_has_exact_members.mp present
    exact closedPrefix row original sameLane first last

/-- The physical cursor is deliberately absent from normalization's inputs.
This is finite discovery of a potential row, not universal scheduling liveness. -/
theorem a_later_physical_cursor_does_not_hide_the_seed_continuation
    {selected : Selection} {rows : List Row} (ordered : Increasing rows)
    (bounds : ArmBounds rows) (coverage : ArmCoverage rows)
    {view lane seed physical : Nat} {target : Row} (member : target ∈ rows)
    (sameViewLane : Matches view lane target) (live : Potential selected target)
    (startsBefore : seed ≤ target.index) (behindPhysical : target.index < physical)
    (closedPrefix : ∀ row ∈ rows, Matches view lane row → seed ≤ row.index →
      row.index < target.index → Closed selected row) :
    normalize selected rows view lane seed = some target ∧ target.index < physical :=
  ⟨normalization_discovers_from_original_seed ordered bounds coverage member sameViewLane
    live startsBefore closedPrefix, behindPhysical⟩

def candidates (selected : Selection) (rows : List Row) (view lane : Nat)
    (rawHeads : List Nat) : List Nat :=
  rawHeads.flatMap fun seed =>
    seed :: ((normalize selected rows view lane seed).toList.map Row.index)

theorem original_heads_remain_candidates
    {selected : Selection} {rows : List Row} {view lane : Nat} {heads : List Nat}
    {seed : Nat} (member : seed ∈ heads) :
    seed ∈ candidates selected rows view lane heads := by
  apply List.mem_flatMap.mpr
  exact ⟨seed, member, by simp⟩

theorem normalized_continuations_are_added_without_replacing_heads
    {selected : Selection} {rows : List Row} {view lane : Nat} {heads : List Nat}
    {seed : Nat} {row : Row} (member : seed ∈ heads)
    (found : normalize selected rows view lane seed = some row) :
    seed ∈ candidates selected rows view lane heads ∧
      row.index ∈ candidates selected rows view lane heads := by
  constructor
  · exact original_heads_remain_candidates member
  · apply List.mem_flatMap.mpr
    exact ⟨seed, member, by simp [found]⟩

/-- Region, source/branch eligibility, custody and commit revalidation remain
inside the pre-existing gate. A candidate list is not an admission token. -/
def publish (existingGate : Nat → Bool) (offered : List Nat) (row : Nat) : Bool :=
  offered.contains row && existingGate row

theorem every_published_candidate_still_passes_the_existing_gate
    {existingGate : Nat → Bool} {offered : List Nat} {row : Nat}
    (published : publish existingGate offered row = true) : existingGate row = true := by
  cases gate : existingGate row with
  | false => simp [publish, gate] at published
  | true => rfl

theorem rejected_admission_cannot_publish_from_an_enlarged_frontier
    {existingGate : Nat → Bool} (offered : List Nat) {row : Nat}
    (rejected : existingGate row = false) : publish existingGate offered row = false := by
  simp [publish, rejected]

structure Progress where
  physicalCursor : Nat
  completed : List Bool
  epochs : List Nat
  credit : List Bool
  deriving DecidableEq, Repr

def query (selected : Selection) (rows : List Row) (view lane : Nat)
    (heads : List Nat) (progress : Progress) : List Nat × Progress :=
  (candidates selected rows view lane heads, progress)

theorem discovery_does_not_rewind_progress_or_grant_credit
    (selected : Selection) (rows : List Row) (view lane : Nat)
    (heads : List Nat) (progress : Progress) :
    (query selected rows view lane heads progress).2 = progress := rfl

/-- The pre-existing descriptor checker remains the catalogue obligation.
This does not claim a Rust extraction or identify arbitrary bytes with Row. -/
theorem checked_offer_topology_keeps_the_original_roll_head_catalogue
    {image : Hibana.RustDescriptorImage}
    (checked : image.roleOfferTopologyCoherent = true) :
    image.roleRollOfferHeadsCoherent = true :=
  Hibana.offer_topology_binds_roll_offer_heads checked

end Hibana.OfferContinuationDiscovery
