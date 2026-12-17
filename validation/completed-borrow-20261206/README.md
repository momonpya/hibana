# Completed parallel-view candidates and forward cleanup

## Observed defect

ChoreoFix 15M's ordinary cross-reference execution completed all 28 physical
effects with no simulator violations, then failed its protocol at the final
three-FILE parallel return. A separately labelled, source-bound `hibana_profile`
run established that `split_parallel` selected the old publication group
`[1380,1451)` (split 1442, origin=None), even though all three forward return
operations 1520/1521/1522 were admitted. The selected group had two fragments;
the requested three-fragment borrow correctly rejected that wrong selection.

The observational source was restored byte-for-byte before this repair. Its
patch, hashes, capture extraction and restoration record are in ChoreoFix's
`output/verification/15m16h-20261206/core-probe/cleanup-profile`. The diagnostic
runner's attempted profile harness compile was SIGKILLed before execution; the
subsequent diagnostic used the previously saved identical test case/harness
with the new profile application binary. Neither is a normal qualification.

An actual Endpoint reproduction uses four actors and one genuinely transferred
FILE. One declined outer visit precedes an authorized visit with a repeated
update choice, a Finish and a three-arm continuation returning that FILE. The
unchanged core rejects the final par after the declined visit. A normal first
authorized visit succeeds. The native fixture and original failure remain in
the application's `core-probe/cleanup-lab` and `cleanup-small-original.log`.

## Proof before implementation

`Hibana/CompletedBorrowPreference.lean` passed Lean 4.30.0 before the Rust edit.
The 15 theorems use existing decoded actor rows, selected source paths and
`ActorProgressObservation` completion bits. A completed participating row has
no current source candidate, so an admitted occurrence needs a fresh visit.
Completing the conservative possible-row domain implies completion on every
compatible selected source path; unknown choices/owners are not erased.

The selection lemmas retain a candidate from the original source list and
preserve its existing eligibility predicate, including frontier and parked
frame ownership. An eligible unfinished group wins over completed repetition;
without one, the original repeat candidate remains available, including an
origin of None. No new axiom or sorry is present; printed dependencies are
only propext and Quot.sound. The logs, source hash and UTC timestamp are the
`completed-borrow-proof-before-rust.*` files. `rust-change.at` is later.

This proves the stated selection and current/fresh distinction. Connecting
Rust descriptor decoding and the conservative completion scan to the model is
an implementation correspondence obligation, exercised by the regressions;
it is not a proof of arbitrary Rust or operating-system behavior.

## Minimal implementation

`parallel.rs` now classifies a source-group candidate as a repeat fallback if
it has its existing reentry origin **or this logical view is already complete
in that group under committed choices**. The existing complete-view query
keeps unknown guards and actor bindings as possible participants. The old
candidate and its original origin are retained; no artificial roll origin is
created. The first eligible unfinished group is still preferred.

The borrow frontier, materialized-preview ownership, source bounds, aliases,
width, operation leases and actual send/receive/owned-payload admission checks
are unchanged. Requested width never selects a source group. In particular,
the new forward three-arm group is still rejected when two arms are requested.

## Verification

The reduced actual Endpoint reproduction passed all four declined/authorized
and update-branch combinations after the repair. The focused suites passed
35 tests (32 nested_parallel_reentry and 3 enclosing_roll_parallel), with no
ignored tests; compilation took 19.23s and peaked at 469,364,736 bytes under the
unchanged 2,750,000,000-byte guard. The new regression additionally covers eight
combinations including a materialized incoming preview, the current Finish
prefix, the real FILE transfer and both child message contracts. The final
requested-width negative assertion passed its follow-up run in 11.73s, at
473,300,992 bytes. The larger actual three-FILE reproduction also passed all
eight combinations of prior decline, update outcome and Finish ordering.

The generator and partition unit suites passed 134 tests (130 generator and
4 partition tests). These check the catalog machinery, not execution of the
new generated population. The full logs remain under ChoreoFix's fixed output
directory, `output/verification/15m16h-20261206/core-probe`.

Generated contract case 44 adds the source structure to the existing protocol
catalog and CI partitioning, with the existing contract aliases and visit
schedules. The catalog count increases from 44 to 45; no prior case is removed.
Generated population, complete core gates and fresh source-bound application
results are recorded separately under ChoreoFix output. This report records
the focused results and does not claim those further gates have passed.
