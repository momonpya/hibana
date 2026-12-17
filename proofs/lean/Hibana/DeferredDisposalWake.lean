import Hibana.OwnedRetirement

set_option autoImplicit false

namespace Hibana.DeferredDisposalWake

/- A proof-only product presentation of the ten Rust access variants. The
   boolean is encoded by a variant, not a new resident field. No transition
   uses a global count or a wrapping epoch. -/
inductive Access where
  | available (pending : Bool)
  | registry (pending : Bool)
  | scratch (pending : Bool)
  | operation (actor : Nat) (pending : Bool)
  | operationScratch (actor : Nat) (pending : Bool)
  deriving DecidableEq

def Access.pending : Access → Bool
  | .available p | .registry p | .scratch p | .operation _ p | .operationScratch _ p => p

def Access.request : Access → Access
  | .available _ => .available true
  | .registry _ => .registry true
  | .scratch _ => .scratch true
  | .operation a _ => .operation a true
  | .operationScratch a _ => .operationScratch a true

def Access.withoutWake : Access → Access
  | .available _ => .available false
  | .registry _ => .registry false
  | .scratch _ => .scratch false
  | .operation a _ => .operation a false
  | .operationScratch a _ => .operationScratch a false

def Access.beginOperation (actor : Nat) : Access → Option Access
  | .available p => some (.operation actor p)
  | _ => none

def Access.finishOperation (actor : Nat) : Access → Option Access
  | .operation owner p => if owner = actor then some (.available p) else none
  | _ => none

def Access.beginScratch : Access → Option Access
  | .available p => some (.scratch p)
  | .operation a p => some (.operationScratch a p)
  | _ => none

def Access.finishScratch : Access → Option Access
  | .scratch p => some (.available p)
  | .operationScratch a p => some (.operation a p)
  | _ => none

def Access.beginRegistry : Access → Option Access
  | .available p => some (.registry p)
  | _ => none

def Access.finishRegistry : Access → Option Access
  | .registry p => some (.available p)
  | _ => none

/- Only the released dirty variant starts a sweep. The flag is consumed before
   arbitrary Waker callbacks. A busy access never clears a pending request. -/
def Access.beginFlush : Access → Access × Bool
  | .available true => (.available false, true)
  | a => (a, false)

theorem request_is_idempotent (a : Access) : a.request.request = a.request := by
  cases a <;> rfl

theorem request_preserves_exclusive_access (a : Access) :
    a.request.withoutWake = a.withoutWake := by
  cases a <;> rfl

theorem request_is_sticky (a : Access) : a.request.pending = true := by
  cases a <;> rfl

theorem operation_acquire_preserves_notification (a b : Access) (actor : Nat)
    (accepted : a.beginOperation actor = some b) : b.pending = a.pending := by
  cases a <;> cases b <;> simp_all [Access.beginOperation, Access.pending]

theorem operation_release_preserves_notification (a b : Access) (actor : Nat)
    (accepted : a.finishOperation actor = some b) : b.pending = a.pending := by
  cases a <;> cases b <;> simp_all [Access.finishOperation, Access.pending]

theorem wrong_actor_cannot_release (owner actor : Nat) (p : Bool) (different : owner ≠ actor) :
    (Access.operation owner p).finishOperation actor = none := by
  simp [Access.finishOperation, different]

theorem scratch_request_survives_return_to_operation (actor : Nat) (p : Bool) :
    ((Access.operationScratch actor p).request).finishScratch =
      some ((Access.operation actor p).request) := by
  rfl

theorem scratch_request_survives_return_to_available (p : Bool) :
    ((Access.scratch p).request).finishScratch = some ((Access.available p).request) := by
  rfl

theorem nested_scratch_retains_parent_actor (a b : Access)
    (accepted : a.beginScratch = some b) : b.finishScratch = some a := by
  cases a <;> cases b <;> simp_all [Access.beginScratch, Access.finishScratch]

theorem nested_scratch_retains_new_request (a b : Access)
    (accepted : a.beginScratch = some b) : b.request.finishScratch = some a.request := by
  cases a <;> cases b <;> simp_all [Access.beginScratch, Access.finishScratch, Access.request]

theorem registry_request_survives_release (p : Bool) :
    ((Access.registry p).request).finishRegistry = some (.available true) := by
  rfl

theorem registry_acquire_preserves_notification (p : Bool) :
    (Access.available p).beginRegistry = some (.registry p) := by
  rfl

theorem callback_dispatch_requires_released_access (a : Access)
    (dispatch : a.beginFlush.2 = true) : a = .available true := by
  cases a <;> simp_all [Access.beginFlush]
  split at dispatch <;> simp_all

theorem flush_clears_before_callbacks :
    (Access.available true).beginFlush = (.available false, true) := by
  rfl

theorem blocked_flush_preserves_request (a : Access)
    (blocked : a.beginFlush.2 = false) : a.beginFlush.1 = a := by
  cases a <;> simp_all [Access.beginFlush]
  split at blocked <;> simp_all

theorem unchanged_pending_does_not_dispatch :
    (Access.available false).beginFlush = (.available false, false) := by
  rfl

theorem newly_reentrant_request_is_not_erased :
    (Access.available true).beginFlush.1.request = .available true := by
  rfl

/- Exact six-state publication encoding. Pending wake is possible only for
   published generations. It does not change publication or sealed membership. -/
inductive Publication where
  | vacant
  | reserved
  | published (pending : Bool)
  | sealed (pending : Bool)
  deriving DecidableEq

def Publication.isPublished : Publication → Bool
  | .published _ | .sealed _ => true
  | _ => false

def Publication.pending : Publication → Bool
  | .published p | .sealed p => p
  | _ => false

def Publication.request : Publication → Publication
  | .published _ => .published true
  | .sealed _ => .sealed true
  | p => p

def Publication.clear : Publication → Publication
  | .published _ => .published false
  | .sealed _ => .sealed false
  | p => p

def Publication.seal : Publication → Option Publication
  | .published p | .sealed p => some (.sealed p)
  | _ => none

theorem slot_request_preserves_publication (p : Publication) :
    p.request.isPublished = p.isPublished := by
  cases p <;> rfl

theorem slot_clear_preserves_publication (p : Publication) :
    p.clear.isPublished = p.isPublished := by
  cases p <;> rfl

theorem marked_slot_is_published (p : Publication) (pending : p.pending = true) :
    p.isPublished = true := by
  cases p <;> simp_all [Publication.pending, Publication.isPublished]

theorem seal_preserves_notification (p q : Publication) (accepted : p.seal = some q) :
    q.pending = p.pending := by
  cases p <;> cases q <;> simp_all [Publication.seal, Publication.pending]

theorem sealing_commutes_with_marking (p : Publication) :
    p.request.seal = p.seal.map Publication.request := by
  cases p <;> rfl

theorem sealing_commutes_with_consumption (p : Publication) :
    p.clear.seal = p.seal.map Publication.clear := by
  cases p <;> rfl

structure Slot where
  index : Nat
  generation : Nat
  session : Nat
  state : Publication
  deriving DecidableEq

def valid (index generation : Nat) (s : Slot) : Prop :=
  s.index = index ∧ s.generation = generation ∧ s.state.isPublished = true

instance (index generation : Nat) (s : Slot) : Decidable (valid index generation s) := by
  unfold valid
  infer_instance

def requestSlot (index generation : Nat) (a : Access) (s : Slot) : Access × Slot :=
  if valid index generation s then
    (a.request, { s with state := s.state.request })
  else (a, s)

theorem valid_disposal_marks_actor (index generation : Nat) (a : Access) (s : Slot)
    (live : valid index generation s) :
    (requestSlot index generation a s).2.state.pending = true ∧
      (requestSlot index generation a s).1.pending = true := by
  have published := live.2.2
  cases h : s.state <;> simp_all [requestSlot, Publication.request, Publication.pending,
    Publication.isPublished, request_is_sticky]

theorem unrelated_actor_is_unchanged (index generation : Nat) (a : Access) (s : Slot)
    (different : s.index ≠ index) : requestSlot index generation a s = (a, s) := by
  simp [requestSlot, valid, different]

theorem stale_generation_is_unchanged (index generation : Nat) (a : Access) (s : Slot)
    (stale : s.generation ≠ generation) : requestSlot index generation a s = (a, s) := by
  simp [requestSlot, valid, stale]

theorem unpublished_storage_is_unchanged (index generation : Nat) (a : Access) (s : Slot)
    (unpublished : s.state.isPublished = false) : requestSlot index generation a s = (a, s) := by
  simp [requestSlot, valid, unpublished]

theorem request_preserves_actor_identity (index generation : Nat) (a : Access) (s : Slot) :
    (requestSlot index generation a s).2.index = s.index ∧
    (requestSlot index generation a s).2.generation = s.generation ∧
    (requestSlot index generation a s).2.session = s.session := by
  unfold requestSlot
  split <;> simp

/- The actual bounded scan reloads a slot immediately before examining it.
   This pure step models that observation; callbacks run after its clear. -/
def takeSlot (s : Slot) : Slot × Option (Nat × Nat) :=
  if s.state.pending then
    ({ s with state := s.state.clear }, some (s.index, s.generation))
  else (s, none)

theorem clean_actor_is_not_woken (s : Slot) (clean : s.state.pending = false) :
    (takeSlot s).2 = none := by
  simp [takeSlot, clean]

theorem dirty_actor_is_selected_exactly (s : Slot) (dirty : s.state.pending = true) :
    (takeSlot s).2 = some (s.index, s.generation) := by
  simp [takeSlot, dirty]

theorem selected_actor_was_marked (s : Slot) (key : Nat × Nat)
    (selected : (takeSlot s).2 = some key) :
    s.state.pending = true ∧ key = (s.index, s.generation) := by
  unfold takeSlot at selected
  split at selected <;> simp_all

theorem notification_consumed_before_callback (s : Slot) :
    (takeSlot s).1.state.pending = false := by
  cases h : s.state with
  | vacant => simp [takeSlot, h, Publication.pending]
  | reserved => simp [takeSlot, h, Publication.pending]
  | published pending => cases pending <;> simp [takeSlot, h, Publication.pending, Publication.clear]
  | sealed pending => cases pending <;> simp [takeSlot, h, Publication.pending, Publication.clear]

def selected (slots : List Slot) : List (Nat × Nat) :=
  slots.filterMap (fun s => (takeSlot s).2)

theorem scan_reaches_every_marked_actor (slots : List Slot) (s : Slot)
    (resident : s ∈ slots) (marked : s.state.pending = true) :
    (s.index, s.generation) ∈ selected slots := by
  apply List.mem_filterMap.mpr
  exact ⟨s, resident, dirty_actor_is_selected_exactly s marked⟩

theorem scan_selects_only_marked_residents (slots : List Slot) (key : Nat × Nat)
    (chosen : key ∈ selected slots) :
    ∃ s ∈ slots, s.state.pending = true ∧ key = (s.index, s.generation) := by
  obtain ⟨s, resident, accepted⟩ := List.mem_filterMap.mp chosen
  exact ⟨s, resident, selected_actor_was_marked s key accepted⟩

theorem no_unrelated_session_wake (slots : List Slot) (key : Nat × Nat) (session : Nat)
    (markedOnly : ∀ s ∈ slots, s.state.pending = true → s.session = session)
    (chosen : key ∈ selected slots) :
    ∃ s ∈ slots, key = (s.index, s.generation) ∧ s.session = session := by
  obtain ⟨s, resident, pending, keyEq⟩ := scan_selects_only_marked_residents slots key chosen
  exact ⟨s, resident, keyEq, markedOnly s resident pending⟩

theorem bounded_scan_has_no_internal_livelock (slots : List Slot) :
    (selected slots).length ≤ slots.length := by
  exact List.length_filterMap_le _ _

/- The extra Ready notification is emitted only if this same actor was not
   already covered by a disposal sweep. A different actor's wake cannot cancel
   the current actor's Ready notification. -/
def extraReadyWake (ready fault notifiedCurrent : Bool) : Bool :=
  !notifiedCurrent && (ready || fault)

theorem unchanged_pending_has_no_self_wake : extraReadyWake false false false = false := by
  rfl

theorem existing_ready_wake_is_preserved (fault : Bool) :
    extraReadyWake true fault false = true := by
  rfl

theorem covered_ready_wake_is_not_duplicated (ready fault : Bool) :
    extraReadyWake ready fault true = false := by
  rfl

theorem unrelated_actor_wake_does_not_cancel_ready (fault : Bool) :
    extraReadyWake true fault false = true := by
  rfl

/- Reentrancy is represented by separate rendezvous states. A callback's
   attachment elsewhere cannot compensate or clear this rendezvous's bit. -/
def updateRendezvous (world : Nat → Access) (rv : Nat) (next : Access) : Nat → Access :=
  fun query => if query = rv then next else world query

theorem other_rendezvous_cannot_cancel_notification (world : Nat → Access)
    (here other : Nat) (next : Access) (different : here ≠ other) :
    updateRendezvous world other next here = world here := by
  simp [updateRendezvous, different]

theorem disposal_request_cannot_be_count_compensated (a : Access) :
    a.request.pending = true := by
  exact request_is_sticky a

/- If a Waker unwinds, the current generation is conditionally remarked and
   the RV summary is always retained, even if that actor was destroyed while
   later marked actors remain. This does not assume a panicking Waker returns. -/
def interruptedSweep (index generation : Nat) (a : Access) (s : Slot) : Access × Slot :=
  let marked := requestSlot index generation a s
  (marked.1.request, marked.2)

theorem interrupted_sweep_never_loses_summary (index generation : Nat) (a : Access) (s : Slot) :
    (interruptedSweep index generation a s).1.pending = true := by
  exact request_is_sticky (requestSlot index generation a s).1

theorem interrupted_sweep_never_marks_replacement (index generation : Nat) (a : Access) (s : Slot)
    (stale : s.generation ≠ generation) :
    (interruptedSweep index generation a s).2 = s := by
  simp [interruptedSweep, stale_generation_is_unchanged index generation a s stale]

end Hibana.DeferredDisposalWake
