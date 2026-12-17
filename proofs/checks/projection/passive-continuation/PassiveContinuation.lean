import Std

/-! A receiver may omit a locally empty choice without publishing a choice.

The certificate is made of source order, fixed physical actors, and route-path
inclusion. It does not assume that the continuation is safe. The safety result
is derived from ordinary actor-local predecessors and send/receive causality.
Static source IDs identify messages; an occurrence ordinal belongs only to the
proof model. An erased visit contributes no local action or route publication.
-/
namespace Hibana.PassiveContinuation

inductive Side where
  | send
  | receive
  deriving DecidableEq, BEq

structure Point where
  event : Nat
  side : Side
  deriving DecidableEq, BEq

abbrev Path := List (Nat × Bool)

def selected (choices : Nat → Bool) (path : Path) : Prop :=
  ∀ binding ∈ path, choices binding.1 = binding.2

def pathIncluded (smaller larger : Path) : Prop :=
  ∀ binding ∈ smaller, binding ∈ larger

theorem included_path_is_present {choices : Nat → Bool} {smaller larger : Path}
    (included : pathIncluded smaller larger) (present : selected choices larger) :
    selected choices smaller :=
  fun binding member => present binding (included binding member)

theorem path_inclusion_refl (path : Path) : pathIncluded path path :=
  fun _ member => member

theorem path_inclusion_trans {first middle last : Path}
    (left : pathIncluded first middle) (right : pathIncluded middle last) :
    pathIncluded first last :=
  fun binding member => right binding (left binding member)

structure Program where
  sender : Nat → Nat
  receiver : Nat → Nat
  routePath : Nat → Path
  before : Nat → Nat → Prop

def actor (program : Program) (point : Point) : Nat :=
  match point.side with
  | .send => program.sender point.event
  | .receive => program.receiver point.event

def present (program : Program) (choices : Nat → Bool) (point : Point) : Prop :=
  selected choices (program.routePath point.event)

/-- The only primitive causal edges are an actual message's send/receipt and
same-actor structural source order. In particular, parallel preorder alone is
not an edge. These are the existing projected-source execution obligations. -/
def edge (program : Program) (first last : Point) : Prop :=
  (first.event = last.event ∧ first.side = .send ∧ last.side = .receive) ∨
  (program.before first.event last.event ∧ actor program first = actor program last)

abbrev Cut := Point → Bool

structure ValidCut (program : Program) (choices : Nat → Bool) (cut : Cut) : Prop where
  admitted : ∀ point, cut point = true → present program choices point
  predecessors : ∀ first last, present program choices first →
    edge program first last → cut last = true → cut first = true

def ready (program : Program) (choices : Nat → Bool) (cut : Cut) (point : Point) : Prop :=
  present program choices point ∧ cut point = false ∧
  ∀ first, present program choices first → edge program first point → cut first = true

def advance (cut : Cut) (point : Point) : Cut :=
  fun candidate => if candidate = point then true else cut candidate

theorem advance_preserves_observation (cut : Cut) (point candidate : Point)
    (observed : cut candidate = true) : advance cut point candidate = true := by
  by_cases same : candidate = point <;> simp [advance, same, observed]

theorem advance_observes_exact_point (cut : Cut) (point : Point) :
    advance cut point point = true := by simp [advance]

theorem advance_preserves_other_points (cut : Cut) (point candidate : Point)
    (different : candidate ≠ point) : advance cut point candidate = cut candidate := by
  simp [advance, different]

theorem empty_cut_valid (program : Program) (choices : Nat → Bool) :
    ValidCut program choices (fun _ => false) := by
  constructor
  · intro point observed
    contradiction
  · intro first last firstPresent ordered observed
    contradiction

theorem ordinary_admission_preserves_valid_cut
    {program : Program} {choices : Nat → Bool} {cut : Cut} {point : Point}
    (valid : ValidCut program choices cut) (allowed : ready program choices cut point) :
    ValidCut program choices (advance cut point) := by
  constructor
  · intro candidate observed
    by_cases same : candidate = point
    · simpa [same] using allowed.1
    · exact valid.admitted candidate (by simpa [advance, same] using observed)
  · intro first last firstPresent ordered observed
    by_cases same : last = point
    · subst last
      exact advance_preserves_observation cut point first
        (allowed.2.2 first firstPresent ordered)
    · exact advance_preserves_observation cut point first
        (valid.predecessors first last firstPresent ordered
          (by simpa [advance, same] using observed))

/-- A concrete return covers one observer action. Its route path is weaker
than that action's path, so the return cannot disappear on an unselected route.
The return may be one of several incomparable parallel sends. -/
structure ReturnCover (program : Program) (observer controller first last following : Nat)
    (point : Point) where
  receipt : Nat
  inBody : first ≤ receipt ∧ receipt < last
  sender : program.sender receipt = observer
  receiver : program.receiver receipt = controller
  path : pathIncluded (program.routePath receipt) (program.routePath point.event)
  afterAction : point = ⟨receipt, .send⟩ ∨ program.before point.event receipt
  beforeFollowing : program.before receipt following

structure ContinuationCertificate (program : Program)
    (observer controller first last following : Nat) : Prop where
  bounds : first < last ∧ last ≤ following
  incoming : program.sender following = controller ∧ program.receiver following = observer
  covers : ∀ point, first ≤ point.event → point.event < last →
    actor program point = observer →
    Nonempty (ReturnCover program observer controller first last following point)

theorem covered_return_is_present
    {program : Program} {choices : Nat → Bool} {observer controller first last following : Nat}
    {point : Point}
    (cover : ReturnCover program observer controller first last following point)
    (active : present program choices point) :
    present program choices ⟨cover.receipt, .send⟩ ∧
      present program choices ⟨cover.receipt, .receive⟩ := by
  have included := included_path_is_present cover.path active
  exact ⟨included, included⟩

theorem an_actual_continuation_covers_the_observer_action
    {program : Program} {choices : Nat → Bool} {cut : Cut}
    {observer controller first last following : Nat} {point : Point}
    (valid : ValidCut program choices cut)
    (certificate : ContinuationCertificate program observer controller first last following)
    (inside : first ≤ point.event ∧ point.event < last)
    (owned : actor program point = observer)
    (active : present program choices point)
    (received : cut ⟨following, .receive⟩ = true) : cut point = true := by
  obtain ⟨cover⟩ := certificate.covers point inside.1 inside.2 owned
  have followingPresent := valid.admitted ⟨following, .receive⟩ received
  have sent := valid.predecessors ⟨following, .send⟩ ⟨following, .receive⟩
    followingPresent (.inl ⟨rfl, rfl, rfl⟩) received
  have coverPresent := covered_return_is_present cover active
  have returned := valid.predecessors ⟨cover.receipt, .receive⟩ ⟨following, .send⟩
    coverPresent.2 (.inr ⟨cover.beforeFollowing, by
      simp only [actor]
      exact cover.receiver.trans certificate.incoming.1.symm⟩) sent
  have returnSent := valid.predecessors ⟨cover.receipt, .send⟩ ⟨cover.receipt, .receive⟩
    coverPresent.1 (.inl ⟨rfl, rfl, rfl⟩) returned
  rcases cover.afterAction with same | before
  · simpa [same] using returnSent
  · exact valid.predecessors point ⟨cover.receipt, .send⟩ active
      (.inr ⟨before, by simpa only [actor] using owned.trans cover.sender.symm⟩) returnSent

theorem a_pending_present_action_refuses_continuation_evidence
    {program : Program} {choices : Nat → Bool} {cut : Cut}
    {observer controller first last following : Nat} {point : Point}
    (valid : ValidCut program choices cut)
    (certificate : ContinuationCertificate program observer controller first last following)
    (inside : first ≤ point.event ∧ point.event < last)
    (owned : actor program point = observer)
    (active : present program choices point)
    (pending : cut point = false) : cut ⟨following, .receive⟩ = false := by
  cases observed : cut ⟨following, .receive⟩ with
  | false => rfl
  | true =>
    have done := an_actual_continuation_covers_the_observer_action valid certificate
      inside owned active observed
    simp [pending] at done

theorem unobserved_present_arm_cannot_be_selected
    {program : Program} {choices : Nat → Bool} {cut : Cut}
    {observer controller first last following scope : Nat} {arm : Bool} {head : Point}
    (valid : ValidCut program choices cut)
    (certificate : ContinuationCertificate program observer controller first last following)
    (inside : first ≤ head.event ∧ head.event < last)
    (owned : actor program head = observer)
    (headPresent : choices scope = arm → present program choices head)
    (unobserved : cut head = false)
    (received : cut ⟨following, .receive⟩ = true) : choices scope ≠ arm := by
  intro chosen
  have refused := a_pending_present_action_refuses_continuation_evidence valid certificate
    inside owned (headPresent chosen) unobserved
  simp [received] at refused

theorem independent_sender_is_not_a_certificate
    {program : Program} {observer controller first last following : Nat}
    (different : program.sender following ≠ controller) :
    ¬ ContinuationCertificate program observer controller first last following :=
  fun certificate => different certificate.incoming.1

theorem same_static_body_event_is_not_continuation_evidence
    {program : Program} {observer controller first last following : Nat}
    (inside : following < last) :
    ¬ ContinuationCertificate program observer controller first last following := by
  intro certificate
  exact Nat.not_le_of_lt inside certificate.bounds.2

theorem unordered_returns_cannot_certify_a_continuation
    {program : Program} {observer controller first last following : Nat} {point : Point}
    (inside : first ≤ point.event ∧ point.event < last)
    (owned : actor program point = observer)
    (unordered : ∀ receipt, first ≤ receipt → receipt < last →
      ¬ program.before receipt following) :
    ¬ ContinuationCertificate program observer controller first last following := by
  intro certificate
  obtain ⟨cover⟩ := certificate.covers point inside.1 inside.2 owned
  exact unordered cover.receipt cover.inBody.1 cover.inBody.2 cover.beforeFollowing

/-- Read-only admission can use the certified actual suffix. The existing
choice map and completion cut are unchanged until that actual receive commits.
No selection or quiet local visit is published by the skipped interval. -/
structure LocalState where
  done : Cut
  choices : Nat → Option Bool
  publications : List (Nat × Bool)

def commitOrdinary (state : LocalState) (point : Point) : LocalState :=
  { state with done := advance state.done point }

theorem ordinary_continuation_does_not_publish_an_empty_arm
    (state : LocalState) (following : Nat) :
    (commitOrdinary state ⟨following, .receive⟩).publications = state.publications := rfl

theorem ordinary_continuation_preserves_unknown_and_known_choices
    (state : LocalState) (following scope : Nat) :
    (commitOrdinary state ⟨following, .receive⟩).choices scope = state.choices scope := rfl

theorem ordinary_continuation_preserves_other_completion
    (state : LocalState) (following : Nat) (point : Point)
    (different : point ≠ ⟨following, .receive⟩) :
    (commitOrdinary state ⟨following, .receive⟩).done point = state.done point :=
  advance_preserves_other_points _ _ _ different

def localWord (observer : Nat) (word : List (Nat × Nat)) : List Nat :=
  (word.filter fun operation => operation.1 == observer).map Prod.snd

theorem local_word_append (observer : Nat) (left right : List (Nat × Nat)) :
    localWord observer (left ++ right) = localWord observer left ++ localWord observer right := by
  simp [localWord]

theorem an_erased_visit_stutters (observer : Nat) (before quiet after : List (Nat × Nat))
    (erased : localWord observer quiet = []) :
    localWord observer (before ++ quiet ++ after) = localWord observer (before ++ after) := by
  simp [local_word_append, erased]

theorem arbitrarily_many_erased_visits_stutter (observer : Nat)
    (visits : List (List (Nat × Nat)))
    (erased : ∀ visit ∈ visits, localWord observer visit = []) :
    localWord observer visits.flatten = [] := by
  induction visits with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.flatten_cons, local_word_append]
    rw [erased first (by simp), ih (fun visit member => erased visit (by simp [member]))]
    rfl

structure FrameKey where
  sourceEvent : Nat
  logicalSender : Nat
  logicalReceiver : Nat
  lane : Nat
  deriving DecidableEq, BEq

theorem exact_incoming_key_preserves_source_event {expected received : FrameKey}
    (matched : received = expected) : received.sourceEvent = expected.sourceEvent :=
  congrArg FrameKey.sourceEvent matched

theorem another_static_event_cannot_match_the_certificate
    {expected received : FrameKey}
    (different : received.sourceEvent ≠ expected.sourceEvent) : received ≠ expected :=
  fun same => different (exact_incoming_key_preserves_source_event same)

theorem another_view_or_lane_cannot_match_the_certificate
    {expected received : FrameKey}
    (different : received.logicalReceiver ≠ expected.logicalReceiver ∨
      received.lane ≠ expected.lane) : received ≠ expected := by
  intro same
  subst received
  simp at different

end Hibana.PassiveContinuation

/-! Occurrence-aware boundary. Earlier source visits may be silent at this
observer. Their actions are nevertheless distinct points in the causal word.
The once-only continuation is the suffix of the finite source-ordered prefix;
its actual receipt is not evidence about a later, freshly entered visit. -/
namespace Hibana.PassiveContinuation

structure OccurrencePoint where
  visit : Nat
  event : Nat
  side : Side
  deriving DecidableEq, BEq

def OccurrencePoint.static (point : OccurrencePoint) : Point := ⟨point.event, point.side⟩

def occurrenceBefore (program : Program) (first last : OccurrencePoint) : Prop :=
  first.visit ≤ last.visit ∧ program.before first.event last.event

def occurrencePresent (program : Program) (choices : Nat → Nat → Bool)
    (point : OccurrencePoint) : Prop :=
  present program (choices point.visit) point.static

def occurrenceEdge (program : Program) (first last : OccurrencePoint) : Prop :=
  (first.visit = last.visit ∧ first.event = last.event ∧
    first.side = .send ∧ last.side = .receive) ∨
  (occurrenceBefore program first last ∧ actor program first.static = actor program last.static)

structure OccurrenceCutValid (program : Program) (choices : Nat → Nat → Bool)
    (observed : OccurrencePoint → Bool) : Prop where
  admitted : ∀ point, observed point = true → occurrencePresent program choices point
  predecessors : ∀ first last, occurrencePresent program choices first →
    occurrenceEdge program first last → observed last = true → observed first = true

/-- The static return certificate lifts separately in each actually selected
earlier visit. Acknowledgements are taken from that same visit, not from an
older occurrence with equal static IDs. The suffix's physical sender must have
received every such return before its actual send. -/
theorem a_once_only_suffix_covers_each_earlier_selected_visit
    {program : Program} {choices : Nat → Nat → Bool} {observed : OccurrencePoint → Bool}
    {observer controller first last following visit suffixVisit : Nat} {point : Point}
    (valid : OccurrenceCutValid program choices observed)
    (certificate : ContinuationCertificate program observer controller first last following)
    (inside : first ≤ point.event ∧ point.event < last)
    (owned : actor program point = observer)
    (active : present program (choices visit) point)
    (earlierVisit : visit < suffixVisit)
    (received : observed ⟨suffixVisit, following, .receive⟩ = true) :
    observed ⟨visit, point.event, point.side⟩ = true := by
  obtain ⟨cover⟩ := certificate.covers point inside.1 inside.2 owned
  have followingPresent := valid.admitted ⟨suffixVisit, following, .receive⟩ received
  have sent := valid.predecessors
    ⟨suffixVisit, following, .send⟩ ⟨suffixVisit, following, .receive⟩
    followingPresent (.inl ⟨rfl, rfl, rfl, rfl⟩) received
  have covered := covered_return_is_present cover active
  have receiptPresent : occurrencePresent program choices ⟨visit, cover.receipt, .receive⟩ := covered.2
  have sendPresent : occurrencePresent program choices ⟨visit, cover.receipt, .send⟩ := covered.1
  have returned := valid.predecessors
    ⟨visit, cover.receipt, .receive⟩ ⟨suffixVisit, following, .send⟩
    receiptPresent (.inr ⟨⟨Nat.le_of_lt earlierVisit, cover.beforeFollowing⟩, by
      simp only [OccurrencePoint.static, actor]
      exact cover.receiver.trans certificate.incoming.1.symm⟩) sent
  have returnSent := valid.predecessors
    ⟨visit, cover.receipt, .send⟩ ⟨visit, cover.receipt, .receive⟩
    sendPresent (.inl ⟨rfl, rfl, rfl, rfl⟩) returned
  rcases cover.afterAction with same | before
  · have sameEvent := congrArg Point.event same
    have sameSide := congrArg Point.side same
    simpa only [sameEvent, sameSide] using returnSent
  · exact valid.predecessors
      ⟨visit, point.event, point.side⟩ ⟨visit, cover.receipt, .send⟩
      active (.inr ⟨⟨Nat.le_refl visit, before⟩, by
        simpa only [OccurrencePoint.static, actor] using owned.trans cover.sender.symm⟩) returnSent

theorem a_static_header_does_not_identify_the_visit
    (event firstVisit secondVisit : Nat) (side : Side)
    (different : firstVisit ≠ secondVisit) :
    (OccurrencePoint.mk firstVisit event side).static =
      (OccurrencePoint.mk secondVisit event side).static ∧
    OccurrencePoint.mk firstVisit event side ≠ OccurrencePoint.mk secondVisit event side := by
  refine ⟨rfl, ?_⟩
  intro same
  exact different (congrArg OccurrencePoint.visit same)

theorem an_old_suffix_is_not_an_earlier_visit_certificate
    (freshVisit oldSuffixVisit : Nat) (fresh : oldSuffixVisit ≤ freshVisit) :
    ¬ freshVisit < oldSuffixVisit := Nat.not_lt_of_ge fresh

theorem ordered_visits_still_require_structural_source_order
    {program : Program} {first last : OccurrencePoint}
    (ordered : occurrenceBefore program first last) :
    program.before first.event last.event := ordered.2

theorem parallel_source_actions_stay_unordered_across_visits
    {program : Program} {first last : OccurrencePoint}
    (parallel : ¬ program.before first.event last.event) :
    ¬ occurrenceBefore program first last := fun ordered => parallel ordered.2

theorem distinct_visit_receipts_are_distinct_points
    {firstVisit secondVisit event : Nat} (different : firstVisit ≠ secondVisit) :
    OccurrencePoint.mk firstVisit event .receive ≠
      OccurrencePoint.mk secondVisit event .receive :=
  fun same => different (congrArg OccurrencePoint.visit same)

/-- Actual carrier positions bind receipts. Static frame labels are merely
their erasure and cannot choose another accepted occurrence. -/
structure ReceiptHistory where
  accepted : List OccurrencePoint
  delivered : Nat

def ReceiptHistory.head (history : ReceiptHistory) : Option OccurrencePoint :=
  history.accepted[history.delivered]?

def ReceiptHistory.consume (history : ReceiptHistory) : ReceiptHistory :=
  { history with delivered := history.delivered + 1 }

theorem a_receipt_binds_the_actual_carrier_head
    {history : ReceiptHistory} {first second : OccurrencePoint}
    (firstHead : history.head = some first) (secondHead : history.head = some second) :
    first = second := Option.some.inj (firstHead.symm.trans secondHead)

theorem receipt_consumption_advances_only_the_real_carrier_position
    (history : ReceiptHistory) :
    history.consume.accepted = history.accepted ∧
      history.consume.delivered = history.delivered + 1 := ⟨rfl, rfl⟩

theorem receipt_consumption_cannot_reuse_the_same_position (history : ReceiptHistory) :
    history.consume.delivered ≠ history.delivered := by
  simp only [ReceiptHistory.consume]
  omega

theorem equal_frame_labels_cannot_replace_a_carrier_head
    {history : ReceiptHistory} {actual other : OccurrencePoint}
    (head : history.head = some actual) (different : actual ≠ other) :
    history.head ≠ some other :=
  fun another => different (a_receipt_binds_the_actual_carrier_head head another)

def observeOccurrence (observed : OccurrencePoint → Bool) (actual : OccurrencePoint) :
    OccurrencePoint → Bool := fun point => if point = actual then true else observed point

theorem consuming_a_suffix_does_not_mark_a_fresh_visit_complete
    (observed : OccurrencePoint → Bool) (actual fresh : OccurrencePoint)
    (differentVisit : actual.visit ≠ fresh.visit) :
    observeOccurrence observed actual fresh = observed fresh := by
  have different : fresh ≠ actual := by
    intro same
    exact differentVisit (congrArg OccurrencePoint.visit same).symm
  simp [observeOccurrence, different]

theorem observing_a_suffix_preserves_every_unrelated_source_event
    (observed : OccurrencePoint → Bool) (actual other : OccurrencePoint)
    (different : actual.event ≠ other.event) :
    observeOccurrence observed actual other = observed other := by
  have unequal : other ≠ actual := by
    intro same
    exact different (congrArg OccurrencePoint.event same).symm
  simp [observeOccurrence, unequal]

end Hibana.PassiveContinuation
