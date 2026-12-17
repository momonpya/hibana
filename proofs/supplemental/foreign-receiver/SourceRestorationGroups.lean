import Hibana.SourceActorWord
import Hibana.SourceTransferAvailability

/-! Finite source/image evidence for the restoration groups.

These checks contain no execution word, common visit counter, or custody
oracle. Source order is tested on the actual ownership source and selected
active rows. The existing translation checks supply the physical actor of
each such row. The accepted finite checks construct SourceOrderGroup, whose
separate history theorem then derives the actual repeated source word.
-/

namespace Hibana.SourceRestorationGroups
open EndpointDelegation

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

def encodedChoices (choices : List (Nat × RouteArm)) : List (Nat × Nat) :=
  choices.map fun entry => (entry.1, encodeRouteArm entry.2)

def pathsMatch (image : RustDescriptorImage) (choreo : Choreo)
    (rows : List Nat) (choices : List (Nat × RouteArm)) : Bool :=
  rows.all fun event =>
    (image.eventEffIndex? event).bind
      (canonicalEventRoutePath? (canonicalProgramSource choreo)) ==
        some (encodedChoices choices)

def choicesMatch (choices : List (Nat × RouteArm)) : Bool :=
  choices.all fun entry =>
    (encodedChoices choices).find? (fun pair => pair.1 == entry.1) ==
      some (entry.1, encodeRouteArm entry.2)

def slotsPresent (image : RustDescriptorImage) (choices : List (Nat × RouteArm)) : Bool :=
  choices.all fun entry => (List.range image.routeScopeCount).any
    (fun slot => image.decodeRouteScope? slot == some entry.1)

def activeTogether (data : DecodedActorOrder) (choreo : Choreo)
    (rows : List Nat) (choices : List (Nat × RouteArm)) : Bool :=
  data.normalized.paths.all fun path =>
    if choices.all (fun entry =>
        sourcePathArm? (canonicalProgramSource choreo).markers path entry.1 == some entry.2) then
      rows.all fun event => (data.activeRows path).any (fun row => row.eventId == event)
    else true

/-- The pair check inspects strict Source.before, not integer order and not
an already-assumed dependency. Actual local precedence is derived below. -/
def orderedActivePair (data : DecodedActorOrder) (path : NormalizedPath)
    (first last : Nat) : Bool :=
  match (data.activeRows path).find? (fun row => row.eventId == first),
      (data.activeRows path).find? (fun row => row.eventId == last) with
  | some before, some after => data.source.before before.actionId.event after.actionId.event
  | _, _ => false

def sourceOrdered (data : DecodedActorOrder) (rows : List Nat) : Bool :=
  data.normalized.paths.all fun path => rows.zipIdx.all fun left =>
    rows.zipIdx.all fun right =>
      if (data.activeRows path).any (fun row => row.eventId == right.1) && left.2 < right.2 then
        orderedActivePair data path left.1 right.1
      else true

def uniformRolls (rolls : List DecodedRollRow) (head : Nat) (tail : List Nat) : Bool :=
  rolls.all fun roll => (head :: tail).all fun event =>
    decide (event ∈ eventRange roll.eventStart roll.eventLength) ==
      decide (head ∈ eventRange roll.eventStart roll.eventLength)

def outsideChoicesStay (choreo : Choreo) (rolls : List DecodedRollRow)
    (head : Nat) (choices : List (Nat × RouteArm)) : Bool :=
  rolls.all fun roll =>
    if decide (head ∈ eventRange roll.eventStart roll.eventLength) then true
    else choices.all fun entry =>
      sourceRollResetsRoute? (canonicalProgramSource choreo) roll.scope entry.1 == some false

def groupCheck (image : RustDescriptorImage) (choreo : Choreo)
    (data : DecodedActorOrder) (rolls : List DecodedRollRow)
    (head : Nat) (tail : List Nat) (choices : List (Nat × RouteArm)) : Bool :=
  decide (head :: tail).Nodup &&
    pathsMatch image choreo (head :: tail) choices &&
    choicesMatch choices && slotsPresent image choices &&
    activeTogether data choreo (head :: tail) choices &&
    sourceOrdered data (head :: tail) && uniformRolls rolls head tail &&
    outsideChoicesStay choreo rolls head choices

theorem a_checked_strict_pair_is_an_actual_source_predecessor
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {path : NormalizedPath} {first last : Nat}
    (translation : image.actorRowsCheck choreo = true)
    (decoded : image.decodeActorOrder? choreo = some data)
    (selected : path ∈ data.normalized.paths)
    (checked : orderedActivePair data path first last = true) :
    first ∈ data.sourcePredecessors path last := by
  cases leftAt : (data.activeRows path).find? (fun row => row.eventId == first) with
  | none => simp [orderedActivePair, leftAt] at checked
  | some before =>
      cases rightAt : (data.activeRows path).find? (fun row => row.eventId == last) with
      | none => simp [orderedActivePair, leftAt, rightAt] at checked
      | some after =>
          have left := List.mem_of_find?_eq_some leftAt
          have right := List.mem_of_find?_eq_some rightAt
          have leftId : before.eventId = first := beq_iff_eq.mp
            (List.find?_some (p := fun row : DecodedActorRow => row.eventId == first) leftAt)
          have rightId : after.eventId = last := beq_iff_eq.mp
            (List.find?_some (p := fun row : DecodedActorRow => row.eventId == last) rightAt)
          have order : data.source.before before.actionId.event after.actionId.event = true := by
            simpa only [orderedActivePair, leftAt, rightAt] using checked
          have predecessor := actor_precedence_is_a_source_predecessor left right
            (source_order_gives_actor_precedence
              (active_decoded_row_has_its_exact_source_action translation decoded selected left)
              (active_decoded_row_has_its_exact_source_action translation decoded selected right) order)
          simpa only [leftId, rightId] using predecessor

/-- All properties here are conclusions of finite checks. In particular
outsideChoices is checked separately; it is not inferred merely from a shared
roll name. The decoder/translation premises are the existing core contract. -/
def checkedGroup (image : RustDescriptorImage) (choreo : Choreo)
    (data : DecodedActorOrder) (rolls : List DecodedRollRow)
    (head : Nat) (tail : List Nat) (choices : List (Nat × RouteArm))
    (translation : image.actorRowsCheck choreo = true)
    (decoded : image.decodeActorOrder? choreo = some data)
    (decodedRolls : image.decodeRollRows? = some rolls)
    (checked : groupCheck image choreo data rolls head tail choices = true) :
    SourceOrderGroup image choreo := by
  have parts : decide (head :: tail).Nodup = true ∧
      pathsMatch image choreo (head :: tail) choices = true ∧
      choicesMatch choices = true ∧ slotsPresent image choices = true ∧
      activeTogether data choreo (head :: tail) choices = true ∧
      sourceOrdered data (head :: tail) = true ∧ uniformRolls rolls head tail = true ∧
      outsideChoicesStay choreo rolls head choices = true := by
    simpa only [groupCheck, Bool.and_eq_true, and_assoc] using checked
  have distinct := parts.1
  have paths := parts.2.1
  have members := parts.2.2.1
  have slots := parts.2.2.2.1
  have active := parts.2.2.2.2.1
  have ordered := parts.2.2.2.2.2.1
  have uniform := parts.2.2.2.2.2.2.1
  have outside := parts.2.2.2.2.2.2.2
  refine {
    rows := head :: tail
    distinct := of_decide_eq_true distinct
    data := data
    rolls := rolls
    choices := choices
    decoded := decoded
    decodedRolls := decodedRolls
    nonempty := by simp
    paths := ?_
    choiceMembers := ?_
    slots := ?_
    active := ?_
    ordered := ?_
    uniformReset := ?_
    outsideChoices := ?_ }
  · intro event member
    exact beq_iff_eq.mp (List.all_eq_true.mp paths event member)
  · intro entry member
    exact beq_iff_eq.mp (List.all_eq_true.mp members entry member)
  · intro entry member
    exact List.all_eq_true.mp slots entry member
  · intro path selected agrees event member
    have one := List.all_eq_true.mp active path selected
    have rows : (head :: tail).all (fun event =>
        (data.activeRows path).any (fun row => row.eventId == event)) = true := by
      simpa only [agrees, if_true] using one
    exact List.all_eq_true.mp rows event member
  · intro path selected left leftMember right rightMember rightActive indexBefore
    have one := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp ordered path selected) left leftMember)
      right rightMember
    have pair : orderedActivePair data path left.1 right.1 = true := by
      simpa only [rightActive, decide_eq_true indexBefore, Bool.and_self, if_true] using one
    exact a_checked_strict_pair_is_an_actual_source_predecessor translation decoded selected pair
  · intro roll rollMember event eventMember
    change event ∈ eventRange roll.eventStart roll.eventLength ↔
      head ∈ eventRange roll.eventStart roll.eventLength
    have one := beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp uniform roll rollMember) event eventMember)
    constructor
    · intro inside
      apply of_decide_eq_true
      rw [← one]
      exact decide_eq_true inside
    · intro inside
      apply of_decide_eq_true
      rw [one]
      exact decide_eq_true inside
  · intro roll rollMember notInside entry entryMember
    change head ∉ eventRange roll.eventStart roll.eventLength at notInside
    have one := List.all_eq_true.mp outside roll rollMember
    have entries : choices.all (fun entry =>
        sourceRollResetsRoute? (canonicalProgramSource choreo) roll.scope entry.1 == some false) = true := by
      simpa only [decide_eq_false notInside, Bool.false_eq_true, if_false] using one
    exact beq_iff_eq.mp (List.all_eq_true.mp entries entry entryMember)

theorem a_scope_with_a_split_reset_declines_the_group
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {rolls : List DecodedRollRow} {head event : Nat} {tail : List Nat}
    {choices : List (Nat × RouteArm)} {roll : DecodedRollRow}
    (translation : image.actorRowsCheck choreo = true)
    (decoded : image.decodeActorOrder? choreo = some data)
    (decodedRolls : image.decodeRollRows? = some rolls)
    (member : roll ∈ rolls) (row : event ∈ head :: tail)
    (split : ¬ (event ∈ eventRange roll.eventStart roll.eventLength ↔
      head ∈ eventRange roll.eventStart roll.eventLength)) :
    groupCheck image choreo data rolls head tail choices ≠ true := by
  intro accepted
  let group := checkedGroup image choreo data rolls head tail choices
    translation decoded decodedRolls accepted
  exact split (group.uniformReset roll member event row)

theorem an_outside_roll_that_resets_a_group_choice_declines
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {rolls : List DecodedRollRow} {head : Nat} {tail : List Nat}
    {choices : List (Nat × RouteArm)} {roll : DecodedRollRow} {choice : Nat × RouteArm}
    (translation : image.actorRowsCheck choreo = true)
    (decoded : image.decodeActorOrder? choreo = some data)
    (decodedRolls : image.decodeRollRows? = some rolls)
    (member : roll ∈ rolls) (outside : head ∉ eventRange roll.eventStart roll.eventLength)
    (choiceMember : choice ∈ choices)
    (clears : sourceRollResetsRoute? (canonicalProgramSource choreo) roll.scope choice.1 = some true) :
    groupCheck image choreo data rolls head tail choices ≠ true := by
  intro accepted
  let group := checkedGroup image choreo data rolls head tail choices
    translation decoded decodedRolls accepted
  have retained := group.outsideChoices roll member outside choice choiceMember
  rw [clears] at retained
  contradiction

theorem a_checked_restoration_group_derives_its_real_acceptance_inclusive_word
    {images : Nat → RustDescriptorImage} {choreo : Choreo} {session actor : Nat}
    {data : DecodedActorOrder} {rolls : List DecodedRollRow}
    {head : Nat} {tail : List Nat} {choices : List (Nat × RouteArm)}
    {first last : DistributedSourceCut} {word : List DistributedCallBoundary}
    {entries pending : List SourceAcceptance} {published : List (SourceAcceptance × ActorCommitRecord)}
    (translation : (images actor).actorRowsCheck choreo = true)
    (decoded : (images actor).decodeActorOrder? choreo = some data)
    (decodedRolls : (images actor).decodeRollRows? = some rolls)
    (accepted : groupCheck (images actor) choreo data rolls head tail choices = true)
    (execution : DistributedCallExecution images choreo session first last word entries published pending)
    (initial : ∀ event ∈ head :: tail, (first.actors actor).1.doneState.done event = false)
    (identity : (images actor).sourceRowIdentityCheck = true) :
    sourceFrameWord (head :: tail)
      (word.filterMap fun boundary =>
        (boundary.sourceLetter? actor).bind fun event =>
          if event ∈ head :: tail then some event else none) := by
  let group := checkedGroup (images actor) choreo data rolls head tail choices
    translation decoded decodedRolls accepted
  exact a_distributed_call_execution_has_its_acceptance_inclusive_source_group_word
    (group := group) execution initial identity

end Hibana.SourceRestorationGroups
