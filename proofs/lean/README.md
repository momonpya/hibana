# Lean models

This package models Hibana protocols and their execution. The definitions in
`Hibana/` are shared by the general theorems, the independent descriptor
checkers and the generated-input checks.

## Physical protocol family

The ordinary production artifact is regenerated and checked with
`bash .github/scripts/check_lean_proofs.sh --production`. This narrower entry
runs the same measured Rust cursor exporter and 491-theorem production audit
used by the full workflow. The source-ordered roster retains 475 original
theorem terms verbatim, states the four refuted structural assertions with
their actual negative polarity, and qualifies the cyclic protocol's physical
projection against source-derived lane and handoff checks. All eight family
entries and the final assumption-indexed production theorem are included.
The exporter writes the structural input beside the qualified theorem family
as `target/lean-proof/GeneratedStructuralLegacy.lean`. The audit compares the
475 retained bodies there and checks the qualified statements against the
committed theorem signatures.

From the repository root, run `bash .github/scripts/check_lean_proofs.sh --physical`
to regenerate the eight-member protocol family from the Rust exporter and check
the 21 declarations in `PhysicalProtocolFamilyGenerated.lean`. The
`--generated` gate also checks this artifact. Each member selects its descriptor
check explicitly. The cyclic member uses the receive-lane coloring model on its
admitted source shape.
The physical-only command compiles the production exporter with the generated-protocol
test harness. It uses the same cursor and serializer as the library test suite.

The physical family audit compares all printed theorem types with the committed
claim surface. Seventeen declarations use kernel proofs. Four depend on the
single native decision owned by `physicalFamilySourceChecks`, which checks the
source obligations of all eight members. The checker audits the axiom closure
of each declaration.

## Protocol and projection

`Syntax`, `GlobalSyntax`, `StaticProjectability` and `DescriptorImage` define
the protocol language, local operations and compiled protocol data. The
descriptor checkers validate the exact data exported by Rust tests. Their
results apply to those accepted inputs, rather than assuming that every Rust
projection has been proved correct.

`EndpointOwnership` models initial ownership, transfers and source order.
The [ownership harness](../checks/projection/endpoint-delegation/README.md)
executes the production Rust validator and checks its output independently.
`SourceOccurrenceProjection` and `SourceOccurrenceProgress` describe finite
unfoldings in which each send, publication and receive has its own occurrence.
Independent roles and parallel fragments need not advance repetitions together.
For `roll(par(A, B))`, the occurrence model also admits separate finite
unfoldings of the two children when their selected physical participants are
disjoint. Every selected cut checks this separation after delegation binding;
different logical role names do not establish it. `IndependentParallelVisits`
checks the resource-return regression against this rule and retains the
original resource actor and source positions. This does not establish that a
bounded candidate enumerator includes every legal finite prefix.

`GlobalSemantics` and `DistributedProgress` also contain a model with a common
repetition boundary. Results using that boundary have that explicit scope.
The occurrence model is used for asynchronous, pipelined repetition.

`OccurrenceReplay.checkUnfolding` checks
an ordered word against every accepted route path in a supplied finite
unfolding. The caller supplies the observation function. The checker can
therefore hide the iteration number while preserving the phase and message
identity. `checkUnfolding_exact` proves equivalence with an actual
`SourceOccurrenceExecution`. Quantifying over unfoldings gives the exact
finite-word language of that source model. `OccurrenceBounds.finite_plan_bound`
bounds the length of runs using any one fixed expansion.

`CarrierOccurrenceLifting.lift_every_carrier_run` reconstructs an elastic
occurrence history for every finite execution of the FIFO transport model.
It requires a descriptor encoding for accepted wire labels and recovers each
received occurrence from the queue. Applying either result to every deployed
Rust execution still requires a proof that its observed operations, descriptor
images, runtime states and source unfoldings remain related.

## Ownership and transport

`OwnedCallHistory`, `SourceCallHistory` and `DistributedCallExecution` distinguish
transport acceptance from sender publication. Independent sends by one actor
can overlap and publish in a different order from their acceptance.
`DistributedPhysicalExecution` relates those calls to the same FIFO receipts,
ordinary frames, close, abort and local faults.

`OccurrenceResourceOrigin`, `ResourceOccurrenceCausality` and
`OccurrenceResourceCustody` relate that history to the resource authority held
in application values, pending futures or accepted frames. Authority is affine:
at most one usable right exists. A sender's record of an accepted transfer is
not another right to operate the resource.

The theorem
[`a_joint_occurrence_execution_has_retained_resource_authority_and_source_progress`](Hibana/OccurrenceResourceCustody.lean)
combines source progress, FIFO correspondence and retained resource authority
over one qualified execution of an accepted finite unfolding. Its retention
condition excludes retiring the resource needed for the next operation.
The version allowing retirement reports an actual completion or fault boundary.
A transport error alone is not evidence that ownership has been released.

Carrier assumptions include peer and direction binding, FIFO delivery,
nonduplication, replay exclusion, session-run isolation and receive continuity
when the holder changes. Normal close preserves accepted frames until they
are received. Abort and fencing have separate rules. Neither a deadline nor
`Offline` proves non-delivery or authorizes ownership recovery.

`OfferDelegation.commit_after_requeues` connects the ordered carrier's
preview/requeue transitions with affine endpoint receipt. Starting with one
issued binding, a finite sequence of successful preview/requeue pairs on
one channel, with no intervening carrier operation, exposes the same head.
Committing its matching in-flight receipt leaves exactly one usable receiver
view and no residual receipt for that binding. Applying this to arbitrary Rust
`RouteBranch` destructors requires proving their actual receipt disposition
and the provenance of the frame at the implementation boundary.

## Correspondence with Rust

### Nullable admission query equivalence

Three local models prove the semantic equivalence of the nullable admission
query changes, including their error exits:

- [NullableDeparturePrefix](Hibana/NullableDeparturePrefix.lean) proves that
  departures before the target cannot contribute a containing head or a
  current departure. Their existing control flow continues, so raising the
  scan start to `max(stop, target)` preserves the complete preflight result.
- [NullableTerminalShortCircuit](Hibana/NullableTerminalShortCircuit.lean)
  proves that an incomplete, nonquiet body can reject before the full-origins
  query. Quiet success still requires origins; complete success still requires
  the same receipts and foreign-child closure. The result equality also
  covers the bounded later-closure calls.
- [MarkerQueryHoist](Hibana/MarkerQueryHoist.lean) derives valid raw marker
  scopes from the all-row constructor layout check and proves that the two
  direct marker queries return the same results. It retains the full scope
  key, first matching enter, exact nullable bit and missing-enter invariant.

These results apply to checked immutable images and pure, total queries over
the same runtime snapshot. Source correspondence, Rust tests and application
gates connect the models to the implementation. The static package gate
checks all 36 additional theorem types and their compiled axiom closures;
the proofs do not by themselves establish a performance improvement or
completion of every application execution.

[NullableHardEdgeBounds](Hibana/NullableHardEdgeBounds.lean) proves that the
terminal hard-edge query may test its original interval bounds before the
existing full-scope minimum lookup. The selected enter makes that immutable
lookup total, including duplicate keys and sentinel bounds; crossing rows
retain its original first-match result. The same source-order guard, first
blocking marker and visited prefix are preserved, and full-scope query calls
cannot increase. Its 14 theorems do not assume universal enter uniqueness or
change the constructor's accepted domain. The work bound counts queries,
not CPU instructions or elapsed time.

[SourceRollGetterPrefilter](Hibana/SourceRollGetterPrefilter.lean) proves that
the source Roll getter may test raw tag and kind before scope decoding under
the unchanged constructor's full-scope validation. It preserves the absent
sentinel, out-of-range result, selected full scope, indexed bounds, current
minimum bit and missing-index invariant. The same checked marker range permits
sharing an owned image's header base. Its 22 theorems cover the complete getter,
unchanged consumers, field arithmetic and non-increasing scope-decoder calls;
this operation count does not claim a measured CPU speedup.

### Nullable ancestor traversal

[NullableHardEdgeAncestors](Hibana/NullableHardEdgeAncestors.lean) models the
accepted marker constructor, primary-enter coverage, mixed live scopes and
immutable Roll ancestry used by the terminal hard-edge query.
[ConstructiveScopeCodec](Hibana/ConstructiveScopeCodec.lean) supplies the literal
scope-key, local-ordinal and sentinel-word representation proofs.
[NullableHardEdgeWords](Hibana/NullableHardEdgeWords.lean) connects the shared
word table, including binary writes, recorded heads and finite parent readback
to that query. The original precedence guard, full-key first-enter minimum
lookup and constructor acceptance conditions remain part of the correspondence.

These are models of checked immutable images and their construction/readback.
They preserve selected-row bounds totality and distinguish sentinel or phantom
rows from real live ancestors. They do not assume all enters/exits are unique,
that numeric IDs follow opening order, or that a local ordinal is a full key.
Changing the outer traversal from all marker rows to enclosing Roll ancestors
still leaves the original full-key minimum queries; it is not an unconditional
O(depth) bound or a measured CPU speedup. Original native/application gates
remain separate obligations, as does a theorem about arbitrary Rust execution.

### Nullable source boundaries and receipt construction

The common package also imports the nullable source, expansion and receipt
models that support the runtime admission rules. Their original model
definitions and theorem statements are retained when they are registered under
`Hibana.*`; registration does not make a source-level correspondence assumption
into a theorem about arbitrary Rust executions.

- [NullableLaterComposition](Hibana/NullableLaterComposition.lean) combines a
  strictly later source body, every original potential head's actual departure,
  covered positive children and the current ownership cut. Its leaf certificate
  ranges over all original paths, including alternatives that have not been
  selected. [NullableLeafContext](Hibana/NullableLeafContext.lean) constructs that
  certificate without requiring the earlier body to lie in the internal route
  arm containing the later body's first atom. It retains the actual source,
  occurrence, receipt and custody premises and gives held-head and partial
  receipt counterexamples to weaker conditions.
- [NullableHeadWithdrawal](Hibana/NullableHeadWithdrawal.lean) connects an actual
  nonrepeating, received withdrawal to preservation of an earlier body's
  custody. [NullableWithdrawalContext](Hibana/NullableWithdrawalContext.lean)
  supplies its full source and history premises without the same internal-arm
  requirement. Unconditional one-time execution, whole-body full-key absence,
  original potential-head membership and actual received retirement remain
  required. Later-body resource cuts and selected-route admission still belong
  to the implementation correspondence.
- [NullableExpansionAdapter](Hibana/NullableExpansionAdapter.lean),
  [NullableOccurrenceOnce](Hibana/NullableOccurrenceOnce.lean) and
  [NullableObservedHeadPrefix](Hibana/NullableObservedHeadPrefix.lean) connect
  selected semantic occurrences, immutable layout positions and observed
  original-message prefixes. The expansion, graft and weave modules keep
  original identity, source scope and enclosing invocation information across
  finite nullable unfoldings.
- [ReceiptConstruction](Hibana/ReceiptConstruction.lean) and its receipt
  frontier, binding, return, path and source-boundary imports derive the
  selected receipt obligations from the original source and physical identity.
  Their hypotheses distinguish transport acceptance from actual receipt and
  keep alternative and foreign ownership cases explicit.
- [ReceiptPositionConstructive](Hibana/ReceiptPositionConstructive.lean) uses a
  finite search of complete selected occurrences. It proves the actual row
  membership and the zero default, then proves agreement with every exact
  original-row locator on the whole unique-identity domain. The original
  source derivation supplies uniqueness through
  [SelectedIdentityUniqueness](Hibana/SelectedIdentityUniqueness.lean).
- [NullablePresenceFact](Hibana/NullablePresenceFact.lean) justifies the immutable
  presence summary used to skip scans whose source has no nullable roll.
  [RoleScopeKey](Hibana/RoleScopeKey.lean) proves that, after the unchanged
  constructor validates every row, raw scope-key lookup returns the same key as
  the fully decoded row. Invalid rows and invalid suffixes still prevent image
  publication; the optimization supplies no unchecked-image premise.
- [OrdinaryPreviewAdmission](Hibana/OrdinaryPreviewAdmission.lean) proves that
  ordinary offer preparation uses the same arm query as candidate discovery.
  Live and parked previews keep priority; an ordinary row without a conflict
  can recover its actual committed prerequisite choice after a completed
  reentrant arm is masked from fresh preview. Opposite-arm reentry, unknown
  or withdrawn evidence, metadata rejection and entry custody remain guarded.
  The local control-flow proof preserves the existing eligibility and custody
  checks and connects historical choice to the current outgoing receipt rule;
  it does not claim full Rust refinement or eventual runtime completion.

These modules are included in `Hibana.lean` and the same source inventory,
printed-type snapshot and compiled axiom audit as the other common models.
The gate retains its original restriction to `propext` and `Quot.sound` for
named model theorems. Actual Endpoint regressions and the original application
matrix separately check the implementation and its progress.

### Completed disposal and quiet nullable completion

- [RetiredViewCustody](Hibana/RetiredViewCustody.lean) derives a positive
  disposal certificate from the actual affine transfer/retirement model.
  A retired nonce alone is insufficient: a live published actor, absent
  original session guard, drained cleanup and no fault distinguish disposal
  from transfer. The resulting zero authority cannot be recreated by an
  allowed future transfer.
- [DeferredDisposalWake](Hibana/DeferredDisposalWake.lean) checks actor/generation
  scoped notification marking, preservation across operation/registry/scratch
  leases, release before callbacks, consumption before reentrant callbacks,
  unchanged Pending polls, session isolation and unwind retention. A finite
  notification scan does not imply fair executor scheduling or arbitrary
  whole-program liveness.
- [RouteSlotSupport](Hibana/RouteSlotSupport.lean) derives exact kind/slot support
  from accepted raw u16 decoding and checked constructor writes. A pure route
  conjunction can enumerate immutable route slots once, with the original
  marker fallback for sparse IDs. The original full keys and accepted input
  behavior remain unchanged; this is not an arbitrary descendant-scan rule.
- [NullableViewCompletion](Hibana/NullableViewCompletion.lean) composes the
  existing quiet origin and retired-head certificates with view completion.
  Every original blocker needs its own containing minimum-zero body. The
  unchanged terminal cut excludes pending reset, unpublished acceptance and
  staged input. Current accepted work cannot disappear, and a fresh invocation
  cannot use permanently retired original heads. The query creates no done
  bits or sender-publication receipts. Nonquiet terminal receipt completion
  is deliberately outside this additional rule.

The last extension adds a quiet certificate branch to the runtime completion
query. `OwnedRetirement.sourceViewComplete?` still describes the original
strict structural checker; its theorems must not be cited as if an unexecuted
optional row became done. The new branch has its separate explicit composition
in `NullableViewCompletion`. The actual descriptor/Binding/current-history
adapter and the existing affine transport/no-restore contract remain required.

- [NullableParallelFrontier](Hibana/NullableParallelFrontier.lean) proves a
  separate read-only frontier rule for a quiet minimum-zero source prefix.
  Its actual source-roll catalogue yields a complete source subtree; the
  existing last-row query then implies order of every original body row before
  the candidate parallel group. The unchanged full terminal cut excludes reset,
  unpublished acceptance, staged input and any actual entry anywhere in that
  body. An independent sibling or a mandatory body cannot use this exception.
  Scan soundness and constructive availability retain an actual inside witness
  and every outside-row check. Discovery changes no progress, operation
  admission, ownership, completion bit or visit credit. Permanent entry-carrier
  retirement is not required for this current zero-visit alternative. Native
  retained-completion checks remain an additional conservative guard; completed
  visits may still use the existing completion alternatives. The checked
  expansion/Binding/current-history correspondence remains a premise, and a
  later first visit still requires its original entry-admission proof. These
  claims do not establish arbitrary Rust execution correspondence or global
  scheduling liveness.
- [NullableActorRepresentation](Hibana/NullableActorRepresentation.lean)
  derives identity actor bindings for no-delegation sources using the existing
  ownership elaborator and original message occurrences. A checked ordinary
  image can therefore omit its ownership columns while nullable queries still
  return the actual normalized sender and receiver. The query validates the
  event bound first. Explicit ownership images keep their exact existing
  results and sender-before-receiver callback state, including missing rows
  and unresolved decisions; those failures never receive a logical-role
  fallback. Source-to-image occurrence correspondence and the existing sealed
  byte/decision-DAG constructor remain required.
- [NullableCutDepartureFilter](Hibana/NullableCutDepartureFilter.lean) proves
  exact result and callback-state preservation when the retrospective EPF
  departure scan checks its necessary physical sender and immutable Endpoint
  payload tag before the unchanged full source-discharge predicate. The
  existing actor/owner/body-use conditions remain in the scan. Its original
  source derivation bounds every positive-layout origin, including dormant
  metadata and both route arms; finite population preserves each indexed
  origin. These facts make the earlier source-row read safe on the checked
  path. Ordered scans preserve the first failing departure, cut and role,
  together with every effect of the unchanged history-dependent remainder.
  The proof assumes no absence of transfers and does not admit a cut or
  establish capture acceptance. The sealed native source/index constructor
  correspondence and independent complete replay remain required.

- [NullableInactiveArmProposal](Hibana/NullableInactiveArmProposal.lean)
  proves stable relocation of a whole inactive route arm in an observed EPF
  proposal. The same checked original selection supplies every slot, full
  token, Dormant context and selected occurrence. The selected schedule and
  ownership fold stay equal. Callback timestamps are placement preferences;
  they supply no operation, admission, visit or completion credit. Repeated
  moves keep the same original selection. Native copying, error propagation
  and resource bounds remain explicit implementation correspondences, and
  every prospective selection still requires the full independent checker.
- [FiniteResolverHistory](Hibana/FiniteResolverHistory.lean)
  derives a necessary rejection condition for a finite original route that
  overlaps no original roll. Source ancestry determines its actual address,
  empty enclosing context and selected arm. Checked producer ranks put an
  earlier genuine same-actor commit in the query prefix. A prospective
  selection cannot preserve that commit while selecting an opposite-arm
  positive query. Polls and callbacks give no committed operation credit.
  Checked source decoding, origin attribution and rank construction remain
  native correspondences; the theorem does not equate arbitrary numeric
  route spans. Existing earlier input errors and a declined guard retain their
  behavior, without a claim about later unexecuted error priorities.
- [SourceParallelRestriction](Hibana/SourceParallelRestriction.lean)
  proves literal postorder restriction of a Sequence/Parallel proposal to
  four source-slot regions and reconstruction as prefix; (left | right);
  suffix. The full slot permutation, distinctness, metadata and selected
  occurrence lookup survive. Within-region order is exact and opposite-arm
  order disappears; new prefix/suffix edges are stated explicitly. Required
  source edges are preserved under the existing source-order/context
  correspondence and unchanged discharge predicate. The checked result-cache
  fold computes the restriction, and the resulting tree fits the existing
  node and map bounds. Native input reachability, emission and expanded
  Parallel decoding require review. Complete source-edge, cut, ownership,
  prospective-history and capture checks remain the acceptance authority.
  No unconditional candidate success, termination or performance is claimed.
- [SourceParallelAncestorChain](Hibana/SourceParallelAncestorChain.lean)
  composes a finite sequence of successful four-range reconstructions while
  preserving all literal slots, full tokens, contexts and the same original
  selected occurrences. Containing Parallel ancestors preserve the exact
  induced order inside the initial span, so the inner opposite-arm relations
  stay absent. Required edges use one common Source, genuine context/Parallel
  witnesses and the unchanged discharged-cut predicate. Every nonempty
  successful prefix preserves node count; explicit cached-entry bounds keep
  the cache and result map within the original storage capacity. Actual
  decoder ancestry, cache lifetimes, skipped non-Parallel contexts and native
  emission remain implementation obligations. Full geometry, source/cut,
  ownership, prospective-history and execution checks remain authoritative;
  no unconditional success, readiness, termination or performance is claimed.

- [SourceParallelForest](Hibana/SourceParallelForest.lean)
  extends successful restoration to finite lists of compatible Parallel
  boundaries. A later containing or disjoint boundary classifies the whole
  earlier span uniformly, so every processed boundary keeps both opposite-arm
  relations absent. A protected interval retains its exact internal order when
  every successful pass classifies the complete interval into one part. These
  are explicit premises; a resolver observation supplies no admission credit
  or proof of protection. Native source traversal, ancestor closure, sorting,
  target completeness and scratch lifetimes remain implementation obligations.
  Outside-block preview placement, readiness, ownership, unconditional success,
  termination and performance are not established by these three claims; the
  unchanged full independent checker remains necessary.

- [SourceInactiveFrontier](Hibana/SourceInactiveFrontier.lean) proves the
  existing stable whole-inactive-arm relocation at a frontier checked on its
  actual current input. Every incident required source edge is repaired and
  every already-satisfied required edge is retained. Every outside literal,
  including other inactive and Dormant contexts, participates in the frontier.
  A finite list establishes all required edges only with its explicit initial
  or moved-arm coverage premise. The independent checked-arm condition retains
  selected erasure, original ownership normalization, literal-slot permutation
  and every old Parallel block. A private pointwise specialization proves that
  later genuine source-Parallel restriction retains each already-present
  required edge; its mathematical pair selector is never a native cut.
  Native span decoding, exact immutable source order, finite storage checks and
  whole-arm enumeration remain implementation correspondences. Feasibility,
  complete coverage, callback readiness and full audit acceptance are not
  inferred; the unchanged complete checker remains authoritative.

- [SourceInactiveCutFrontier](Hibana/SourceInactiveCutFrontier.lean) directly
  instantiates the accepted frontier order theorems at immutable source-before
  and absence of an existing cut discharge. All literal slots remain quantified.
  The original whole-arm, internal-order and finite coverage premises remain;
  selected erasure and ownership keep their separate checked-arm conditions.
  Native must use the existing discharge predicate and the same original path
  and cut catalogue, filtering individual pairs before union accumulation.
  This does not certify a raw cut, prohibit every additional edge, or establish
  callback completeness. Independent cut binding and full checking remain required.

- [SourceParallelSafeForest](Hibana/SourceParallelSafeForest.lean) proves that
  a unique global list of identity-or-constant actions inherits a common
  invariant from safe order-preserving subchains covering all its IDs. Every
  chain uses the same initial state. The exact structural reconstruction
  relation is its pair-action fold; therefore a successful forest adds no
  initially absent pair selected by a common policy checked on every adopted
  chain. Target descent marks exactly all incoming literal edges when the
  layout is unique and the target exists. Native checked decoding, immutable
  IDs, complete ancestry, unique closure, postorder embedding, common actual
  input and the complete pair policy remain explicit obligations. These
  geometry results do not replace genuine-source required-edge preservation,
  ownership, readiness, prefix replay or full application acceptance.


- [SourceCutBodyPrefilter](Hibana/SourceCutBodyPrefilter.lean) proves that an
  exact negative body prefilter leaves the existing cut discharge and frontier
  Required relation unchanged. Both searches use the same optional binding of
  every original cut anchor and the same bound-cut body predicate. False body
  eligibility can skip full discharge evaluation; true eligibility supplies
  no discharge or admission. Existing CutSite discharge has precisely this
  body-and-tail form. Three universe-general proofs remain private; their
  three direct Type0 public instances cover the actual native values without
  restricting the cut list, original literal IDs, unselected or Dormant slots.
  Native predecessor pairs must key eligibility by before, successor pairs by
  event, and any cached bit must preserve exact immutable-ID body membership.
  Pair filtering still precedes union accumulation. Original cut checks,
  geometry, ownership, readiness, replay and complete acceptance remain required.


- [SourceBatchRefinement](Hibana/SourceBatchRefinement.lean) proves the local
  Seq(Par(A,C),B) to Par(Seq(A,B),C) batch refinement and its empty-A case.
  The transformation adds no before pair. Every removed C-to-B pair must be
  absent from the required relation of the same immutable source and cut
  catalogue, checked over all literal leaves including inactive and Dormant
  slots. Sequence/Parallel associativity and Parallel commutation support
  exposing whole subtrees; context lifting and finite certified composition
  retain the required edges and literal/selected metadata inventories.
  Exact old selected execution order, readiness monotonicity, ownership or
  capture acceptance are not inferred from this geometry. Native decoding and
  partition correspondence, the original source/cut/ownership checks, query
  reselection and prefix replay, and complete execution checking remain required.


- [SourceBatchDualRefinement](Hibana/SourceBatchDualRefinement.lean) proves the
  exact opposite-order view used for a second finite batch-refinement sweep.
  Sequence children are reversed; Parallel child order and literal IDs remain.
  Before is reversed exactly. The required guard reverses both source-before
  and the same original cut-discharge arguments, for every literal. Transport
  back adds no candidate edge and retains every required input edge. The two
  finite sweeps preserve full layout and selected metadata inventories.
  Native oriented read/write, array traversal, checked budgets and re-emission
  remain correspondence obligations. There is no fixed-point, readiness or
  capture-acceptance claim; the original full checker and prefix replay remain
  required.


- [SourceBatchGrouping](Hibana/SourceBatchGrouping.lean) proves a general
  partition of the whole Parallel components on either side of a Sequence.
  Each group retains its components intact and keeps its left-to-right
  Sequence; distinct groups become Parallel. Exact component permutations
  and the same all-literal source/cut guard derive no added pair and retention
  of every required input pair, with full layout and selected metadata
  preserved. Finite representative relabeling preserves earlier equalities,
  so differently labeled scanned pairs have passed the guard. Nonempty groups
  reuse exactly k−1 connectors and the planned scratch fits the existing
  bounds. Complete component enumeration, array/group emission and composition
  with the existing sweeps remain native correspondence obligations. This
  does not establish a particular graph split, query readiness, global search
  completeness or capture acceptance; full checking and prefix replay remain
  required.


- [SourceBatchRounds](Hibana/SourceBatchRounds.lean) gives a finite measure
  for repeated source-batch refinement. With unique original literals, the
  structural pair potential equals the number of distinct ordered pairs.
  Refinement cannot increase that potential, and equal potential preserves
  the complete input order relation. A successful round executor that
  recursively continues only on strict potential decrease makes at most the
  initial potential plus one round invocations. Assuming each successful
  round independently refines the same fixed required relation, the composed
  result introduces no order pair, retains required input pairs, and
  preserves uniqueness, full layout and selected metadata permutations.
  These bounds count round calls rather than native rewrite steps. Exact
  source/cut correspondence, all-literal guards, checked arithmetic, native
  tree and scratch validation, and each round's refinement remain native
  obligations. Equal potential does not establish an AST fixed point,
  rewrite saturation, search completeness, a practical deadline or capture
  acceptance; full checking and prefix replay remain required.


### Generated observations and runtime assumptions

The generated-input checks read real projection data and operation observations
from production tests. They check selection, dependencies, cursor changes,
operation slots, pending sends, ownership and physical receipts against the
models. Accepted observations are evidence for those executions. Completeness
of arbitrary Rust instrumentation and all reachable Rust states is not a theorem
of this package.

The compiled `endpointConformance` executable compares Rust and model decisions
over bounded schedules. Input comes from public `project` and actual Endpoint
operations. It checks both kinds of disagreement, stalled cuts, split transport
acceptance and completion, and close/abort schedules. Mutation controls check
that lost ownership, lost dependencies and unnecessary serialization are detected.
Schedules are JSON input, rather than generated Lean declarations.

Production Rust ownership and borrowing, native tests, Miri and bounded Kani
checks complement these models. The implementation remains responsible for
making a legitimately held Endpoint callable and preserving accepted frames
across holder changes. The model does not assume success of the Rust call that
the implementation is meant to justify.

Participants must invoke the permitted continuation, retain authority-bearing
values and futures until completion or ordinary drop, and drive independent
fragments when required. The executor must poll those futures. These are
application and executor assumptions. A theorem that a model transition exists
is not a theorem that arbitrary Rust code eventually executes it.

## Run and audit

Use the toolchain in [`lean-toolchain`](lean-toolchain). From the repository root:

```sh
TOOLCHAIN=stable bash .github/scripts/lib/resource_guard.sh \
  bash .github/scripts/check_lean_proofs.sh
```

The gate builds the common package serially, checks theorem types and permitted
axioms against [`claims/`](claims), regenerates Rust inputs, and checks them with
the Lean kernel or compiled conformance executable. Missing or extra claims,
failed generators, malformed inputs and forbidden axioms are errors.
The audit separates three kinds of checks:

| Check | Trusted computation |
| --- | --- |
| Common model theorems and generated artifacts audited with `--kernel` | Lean kernel; only `propext` and `Quot.sound` are permitted |
| Finite acceptance certificates and their derived sample claims in `Generated.lean` | `native_decide`, which also trusts Lean's compiler and native runtime |
| JSON schedule comparisons | The compiled Lean oracle, used as an executable test |

`DistributedSemanticsExamples.lean` and `StaticProjectabilityExamples.lean` also
use `native_decide` for finite anonymous regression examples. They export no
named model theorems. Other common model files cannot use `native_decide`.

The Rust [certificate exporter](../../src/test_support/lean_proof_export/projection_certificate.rs)
generates the finite projectability and verified-protocol acceptance checks.
Their consequences for those concrete inputs inherit that native trust. They
must not be described as kernel-only certificates. The
[generated-claim auditor](../../.github/ci-tests/check_generated_lean_axioms.rs)
checks the exact native decision owners and their dependency closure, and
rejects any native dependency in a kernel-only claim. `sorry` and undeclared
axioms are rejected in every category.

The [standalone implementation checks](../checks/README.md) run separately from
this package's inventory. Their dependency output can also include
`Classical.choice`, as in the [lowest-bit proof](../checks/runtime/pending-events/Scan.lean).

Generated input and logs belong to build or temporary directories. They are not
protocol state, and are never used to authorize application operations.
