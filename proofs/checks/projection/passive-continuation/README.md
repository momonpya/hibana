# Proof to code — passive continuation certificate

This certificate supports one locally erased route arm when a real, mandatory,
nonrepeating incoming continuation proves that every possible local operation
in the other arm has returned. The compiler and runtime use the same source
structure, physical actor bindings and return coverage.

## What the new predicate actually checks

Construction still applies the original equal-participation rule, controller
selection rule, all per-arm forward-knowledge checks, and conditional-ownership
fallback. Only a concrete physical actor, with no conditional actor references,
can use this additional alternative. Exactly one complete route arm must have
no action for that actor. The other arm's first local action must be incoming;
the existing fixed_arm traversal must still prove every send knows its branch.

The construction helper finds a real incoming suffix outside all source rolls.
It must be structurally after both ends of the route, and its actor binding
must be controller→observer. A flattened event index is insufficient. The
Source tree query returns false across parallel or route siblings. The suffix
must be mandatory under the complete route's containing source context. Every
later observer send must have a preceding certified receive whose route path
is required by that send's path. No application resolver or semantic label is
used to supply missing knowledge.

For every possible observer action in the present arm, the helper finds a real
observer→controller return in that same arm. The return must be the action's
actual send itself or structurally after the action. Its route requirements
must be a subset of the action's requirements, so an unrelated optional return
does not count. It must also precede the suffix send. Separate parallel final
returns can cover separate actions. All conditional arms are covered without
guessing which will be selected.

The compiler consumes the canonical ActorImage produced from the original
full EndpointKey/component ownership proof. The new certificate reasons about
those physical actor operands only. It does not equate distinct logical views,
replace a key, or relax any ownership/receive-color/selector gate.

## Runtime correspondence

CompiledProgramRef::source_erased_observer_continuation repeats the same
structural certificate over immutable original source bounds and actor bindings.
It uses source_precedes and source_routes_required_in_context, and requires
source_nonrepeating for the incoming suffix. The route must still have exactly
one locally empty arm. Conditional actor decisions retain the old behavior.

EventCursor::passive_continuation_predecessor_end is read-only. It refuses a
known route choice and any present-arm interval with a completed local row.
The current target must be an actual incoming row outside the source interval,
or a later operation must be preceded by an already completed certified suffix
receive. Cached suffixes are never repeating source events. The ordinary offer
and receive path still checks the exact source-event frame ID, logical sender,
logical receiver/view, lane, active borrow region, physical actor, affine FIFO
position and ordinary event eligibility before it can consume the frame.

The helper can discharge a target-specific predecessor interval or a final
view-completion query. It changes no choice, completion bit, wire field, roll
credit, epoch, or endpoint state. The ordinary receive commit changes only its
actual incoming event. In particular, no empty-arm publication is emitted.
The original roll-completion queries with no target, reset logic and
retained_outgoing_predecessors_done implementation remain unchanged. The helper
does not make a repeating continuation site eligible.

## Formal obligations

The final PassiveContinuation module contains 36 claims: the original 24 causal,
path-inclusion, exact-frame and erasure claims plus 12 occurrence/carrier claims.
The causal result is derived by three ordinary edges: observer return send→its
actual receipt by the controller, controller receipt→suffix send, and suffix
send→actual receipt by the observer. Earlier observer actions precede the real
return by the same actor's structural order. No safe-continuation premise is
assumed. Source-path inclusion proves the return is present on every compatible
path where its covered action is present.

Occurrence points include a proof-only source visit. Distinct visits with the
same frame label remain distinct. The corrected occurrenceBefore requires
both a compatible earlier prefix and structural source order; smaller visit
numbers alone do not order parallel work. A carrier receipt binds the actual
accepted head, and consuming a suffix does not mark another event/visit done.
These lemmas do not make a frame label into a runtime visit identifier.

ResumedSuffix imports the existing Hibana.SourceResumptionProgress and adds 4
claims. A CurrentReturnContext names the actual unfolded resumed scope, the
current committed actor-local entry, its current return occurrence and the
suffix acceptance. The public resumptionDepends definition derives the return
dependency from those concrete facts. resumptionReady then requires the exact
current return; an older completed return cannot replace it. Production's
existing current-prefix sender check is preserved, rather than bypassed.

Both modules are compiled and checked as complete fresh Lean objects. The
registered modules contain 36 and 4 claims respectively. The whole-module
audits require HIBANA_COMPILED_AXIOMS=0 and check imported artifacts.

## Regression coverage and boundary

The normal passive_continuation integration target covers the ordinary const
constructor, an original pending incoming Future and cancellation, silent
visits (a finite three-plus-two fixture), mixed present and erased visits,
multiple real parallel returns, independent-sender and parallel negatives,
and the existing rejection of a repeatable outbound alias.

The fresh-work negative first consumes the suffix after zero visible work or
after an old completed visit, then receives a new Work and attempts a
suffix-side send before the new reply. Both variants refuse and later finish
normally. Current-prefix activation and return accounting are preserved.

The physical-actor regression uses actual logical views 44, 45 and 53 on
physical actors 67 and 49, a Stage8 loan, parallel real returns, and the
original pending view-45 Future. The closure remains unavailable before the
Stage8 return and before the second required reply. It then completes with
all owned endpoints returned. These ten tests also run under strict-provenance
Miri; adjacent resolver, incoming-offer and send-authority suites check the
existing public behavior.

The certificate accepts only a nonrepeating incoming suffix. It does not infer
which silent visit occurred, publish an empty arm, or admit a repeating
continuation. Full application source validity and its consumer gates remain
separate obligations.
