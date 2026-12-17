# Preserve an inherited dependency across a locally empty join

## Proven condition

`InheritedJoinPrefix.lean` preserves the first identity-only interval proof.
`UnconditionalJoinPrefix.lean` proves the second finite transformation used
by `DependencyCursor::process_join`. A saved input and a new joined interval
may be combined only when the saved input ends exactly where the joined
interval begins, and either their marker identities are equal or both existing
conflict guards are `Unconditional`. Both intervals are nonempty.
Under these conditions the resulting rows are exactly their union, and the
resulting guarded requirement is exactly the conjunction of the two original
requirements. No row outside those intervals is added. A gap, or different
markers without two unconditional guards, leaves the joined interval unchanged.
Even two equal conditional guards on different markers are not merged.
The current third rule additionally retains an unconditional saved input in
an adjacent joined interval with an existing `RouteArm` guard. Its separate
proof and the precise conditional obligation are described below.

This matters when a source branch has no active local rows. The body alone
can then be satisfied without carrying the mandatory input transitively.
The model includes that counterexample and proves that the repaired guard
rejects the missing input even in that case.

## Correspondence to Rust

| Model | Existing compiler representation |
| --- | --- |
| `Candidate.marker` | `CandidateKey.marker_index`, the exact primary source marker |
| `Candidate.first`, `Candidate.last` | Half-open local row interval `local_start..local_end` |
| Nonempty interval premises | `CandidateKey::new` rejects empty, reversed and out-of-range intervals |
| Compatible guard premise | Identical marker, or two existing `ScopeFacts::conflict` values both `Unconditional`; an absent/sentinel marker cannot enable the latter rule |
| Exact adjacency premise | `input.barrier.local_end as usize == row.start()` |
| `repair` | Only the new candidate's start changes to the saved input's start; its marker and end are retained |
| `selected`, `active`, `done` | Abstract existing conflict guard, selected local rows and completed local rows; the theorem holds for all such predicates |

Marker identity preserves the same existing scope/conflict guard. The new rule
also permits an adjacent inherited outer input when both actual guards are
unconditional. It does not identify conditional scopes and does not cross an
intervening sibling interval. The existing `CandidateKey::later` rule, lane
summary, source-order validator, source ownership checks and runtime are
unchanged by this repair. There is no new runtime state or public API.

This is a theorem about the checked compiler transformation, with an explicit
representation correspondence. It is not a translation of the Rust compiler
into Lean or a claim that every possible dependency shape is now accepted.

## Proof before implementation

The exact Lean source SHA-256 is
`d5e5f7ab5f0dea9270678a6fc284d12d44bbf73d8b55df1a996b83b03e2c5dfe`.
It was checked with Lean 4.30.0 before the Rust edit. The existing whole-module
compiled-axiom audit then passed with `HIBANA_COMPILED_AXIOMS=0`, including
private and unprinted declarations. Printed theorem dependencies use only the
standard logical axioms `propext`, `Classical.choice` and `Quot.sound`.

The original accepted application source failed the unchanged actor source
order validator: actor49's mandatory bootstrap row0 was absent from row27's
dependency after an optional local body. On the isolated repaired compiler,
the same source reports `diagnosis=None`, source order valid, and no witness.
Its 13 actual Endpoint schedules complete their real65 return, terminal241
receive and all 23 handoffs. The old-read negative control still rejects with
zero frames. These are finite regression observations, not whole-application
Wasm or physical-effect qualification. The application's independent
photo/public lifetime factoring is a separate source change.

The development distribution preserves the before/after Rust source and
these exact logs under `integration/public_pattern/evidence/` in
`join-proof02`, `join-audit01`, `join-candidate01` and
`photo-scope-candidate01`. Normal repository gates remain separate.

## The second inherited-input witness and proof

The owned45 source exposed a second preexisting omission, present with both
the original compiler and the first identity-only repair. In physical actor37,
mandatory bootstrap row2 (actual37-to32 Loan35) was missing from row31's
dependency before PatternMaterialClosed. The saved input was `[0,3)` under
marker0, and two later joins emitted `[3,31)` under markers43 and27. All three
existing guards were unconditional. The exact diagnostic replay matched every
output of an untouched cursor; it did not replace the original validator.

`UnconditionalJoinPrefix.lean`, SHA256
`2e46b4ef05bdbf05b3e487409f1fef3bb9289bc08d8309c7479eb7a5b85ced80`,
was checked and fully audited with `HIBANA_COMPILED_AXIOMS=0` before the second
Rust rule was written. It proves the current condition, preservation of the
join's marker/end, exact union, equal guarded obligations for every supplied
visit state, and rejection of gaps and different-marker conditional aliases.
Runtime admission consults the existing conflict guard and row range; each
row's existing liveness/repetition check remains unchanged. The dependency's
scope metadata does not itself select a runtime visit. The compiler retains
the current marker and its original candidate ranking behavior.

On the isolated candidate, the exact Stage40 validator, the D43 actor49
validator and three legal small source/control shapes pass unchanged.
The first native45 build hit the unchanged memory limit, without a runtime
verdict. Removing only unused pure fixture declarations and constructed trees
produced an identical complete Program type and byte-identical full projected
TAP streams for all34 entered roles. The native async body remained bytewise
unchanged. The resulting two native Profile conditions passed all23 real
returns, retaining the same original70 and6 Futures as Pending with zero
frames during foreign45 custody and until actual45 receipt. The GRate/Profile
overlap and stale publication refusal remain checked. These are component
conditions; whole15M and its final37 conditions remain separate.

Second-repair production dependency source SHA256:
`9c1cc16bb15619e34ebacd03e11dd71b333daba9afdbf343b44db7130d72c179`.
The isolated inputs and proof chronology are in development evidence
`unconditional-proof02`, `stage40-trace01`, `unconditional-candidate01` and
`integration/stage/evidence/power45-native06`. The generic cursor tests check
semantic admission for the adjacent unconditional outer prefix, retain the
sibling-gap control, and add a conditional-scope control. The canonical
second-repair run `evidence/core19-second02` passed1000 unit tests, with12
ignored and0 failed, and reaudited both registered Lean modules with
compiled_axioms=0. All1265 recorded inputs remained unchanged.

The earlier second01 run failed a new test's unnecessary `[0,3)` packed-range
assertion: the explicitly unchanged candidate ranking can choose the outer
`[1,3)` after the join, with identical admission because its mandatory inner
rows already require the prefix. The corrected test checks all source-closed
cuts and sibling independence, without prescribing one equivalent encoding.
That first failure remains preserved. Production Rust was unchanged; the
earlier999-unit result on the first repair is also kept under its own hash.

## Third repair: an unconditional input under an existing route arm

The optional-P / independent-DEP-exit source exposed the same omitted actor37
bootstrap, with an unconditional saved input `[0,3)` and an adjacent joined
body `[3,31)` guarded by the existing route16 arm0. The unchanged validator
rejected the missing row2. `GuardedInheritedPrefix.lean` was compiled and its
entire module audited with `HIBANA_COMPILED_AXIOMS=0` before the Rust edit.
Its SHA256 is `bcc3888e388c79f47e7ce02a88922446e58dbc0434a400b293e6b3fdd6eda675`.

Only the joined candidate start is widened. The input must be unconditional;
the joined guard may be unconditional or its existing `RouteArm`; intervals
must be adjacent. Marker, end, candidate ranking, saved sibling input and all
validators remain unchanged. Different conditional inputs, `SharedRoute` and
gaps do not gain this rule. Under a selected arm the widened obligation is
exactly the input and body conjunction. Under an unselected or unresolved arm
the guarded candidate imposes no obligation. The separate saved composition
input remains required outside that arm; the theorem does not incorrectly
claim that a conditional candidate alone enforces an unconditional prefix.

The isolated dependency suite passed all11 tests, including576 selected,
unselected and unresolved cuts and independent-sibling/gap controls. Every
one of34 original projections passed the unchanged validator. The native15
positive session, with zero actual P work, received actual resource14 at15
before any P EOF or late194, and completed all23 final resource returns.
The prior stale-E/A checks still rejected with zero sends. A fresh terminal
session rejected the old A operation with exact `OutOfOrder`, zero additional
Endpoint_SEND records and zero actual transport acceptances. It intentionally
claims no remaining returns after that terminal protocol error. Native14's
incorrect expectation of a recoverable error remains preserved as a failure.

The reviewed pure candidate, without diagnostic appendices, is now adopted
in canonical source. Current production dependency SHA256:
`6e2405861fdbb1125b980944ba55e16ea9117515756b3839cec7927a1f284c8b`.
Canonical whole-unit/registered-three-proof validation in
`evidence/core19-third01` passed1002 unit tests, with0 failed and12 ignored.
All three registered Lean modules passed the whole-module axiom audit with
compiled_axioms=0. All1584 recorded source inputs remained unchanged; peak
guarded memory was2,023,747,584 bytes. Isolated results are not relabeled as canonical
or as whole-application, EPF, Wasm or physical-effect qualification.

## Recheck

From this repository, run `bash proofs/supplemental/join-prefix/check.sh`.
It checks the source binding and uses the existing compiled-module axiom
auditor. The normal implementation-proof gate invokes the same entry point.
Use the task resource guard around the command when running in the shared
development environment.
