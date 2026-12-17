# Reentry dependency demand pruning

This experiment starts from Hibana `df3faa0d5dba0a30c1d41f222d48f9ddc19a370f`.
The unchanged ChoreoFix 16M unit harness reached Rust 1.100.1's forbidden
`long_running_const_eval` lint in `Checker::dependency_prefix`, while
instantiating `project::<REGISTRY_OWNER>(&pipeline())`. The original diagnostic
is in ChoreoFix's `output/verification/15m16h-20261206/16h/data-tests-3.log`.

## Change

Before resolving a conditional endpoint actor, `dependency_event` now checks
whether the event has no seed and neither endpoint can belong to the incoming
actor demand under any completion of the currently selected source choices.
If both are absent, that event leaves the dependency state unchanged. The check
uses the existing conservative `may_use_actor` traversal. Concrete actor pairs
retain the previous direct bitset path.

The production change is confined to this early return. It changes neither
the number of const intervals, capacities, the forbidden const-evaluation lint,
source protocol, runtime state, nor operation admission. A choice that might
affect the dependency still follows the original resolution path.

## Proof before implementation

`proofs/lean/Hibana/ReentryDemandPruning.lean` was checked by Lean 4.30.0 before
the production Rust edit. The six theorems establish conservative actor-choice
membership, preservation of absence under path refinement, the identity
transfer for an unseeded event without endpoint demand, and equivalence of the
pruned transfer for every compatible complete path. The composition theorem
states that equal event transfers preserve a backward fold.

The proof is a semantic model of the compiler transfer, not a theorem about
arbitrary Rust machine code. The Rust representation uses a validated acyclic
actor-choice graph and a four-word actor set. Differential Rust checks connect
that representation to the model, including the full `u8` actor domain's upper
boundary and nested source choices.

`proof-before-rust.log` lists all six theorem axiom dependencies: only the
standard `propext` and `Quot.sound` axioms. There are no admitted theorems or
custom axioms. `proof-before-rust.at`, the exact `.lean` copy and SHA-256 files
record the proof-first ordering; `rust-patch.at` records the later Rust edit.

## Validation status

Core regression tests and the unchanged ChoreoFix unit harness are queued.
No claim that the const-evaluation failure is resolved is made until their
actual outputs are recorded. `core-reentry-first-tests.log` is an initial
invocation without the repository's internal-test cfg and is not counted as
the core regression gate. `core-reentry-tests.log` is the intended gate with
`RUSTFLAGS=--cfg hibana_repo_tests`.

The new event-level test covers 32,768 complete combinations of endpoint
assignments, incoming actor sets, seed bits and selected arms, plus the
unselected-path guard. A second test checks nested choices that are partly
selected. Existing whole-source closure, causal-path and reentry fixtures are
left intact and included in the internal reentry test filter.
