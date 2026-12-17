# Retained sequential successors and parallel borrowing

## Observed problem

ChoreoFix 16H can compile and publish both components, migrate, receive a real
failed QA result, and rebuild. Its second registry publication then failed at
`publisher.par()` with `PhaseInvariant`. The unchanged security-only rebuild
control passed. A source-bound diagnostic used the existing tap under
`hibana_profile`; those extra records are diagnostic and are not normal EPF
qualification.

For the actual failed call, candidate publication source region `[358, 360)`
had no fresh reentry origin. Source event 485 (a future MigrationOrder send)
was admitted outside that region and caused the frontier rejection. Source
484 (the already used initial order) was invariant-excluded. Exact diagnostic
records are preserved in ChoreoFix's fixed output area at
`output/verification/15m16h-20261206/core-probe/parallel-profile/`:

- ordinal 6141: `[6141,65280,257,0,2]` — begin two-way split;
- ordinal 6191: `[6191,65285,257,358,65535]` — no reentry origin;
- ordinal 6211: `[6211,65305,257,23462248,484]` — initial order excluded;
- ordinal 6212: `[6212,65300,257,23462248,485]` — future order admitted;
- ordinal 6213: `[6213,65287,257,23462248,485]` — frontier rejection;
- ordinal 6368: `[6368,65290,257,0,0]` — no borrow group found.

`23462248 = 358 * 65536 + 360`. The instrumented parallel.rs was restored
byte-for-byte before this change; restoration.log verifies its original hash.

## Proof before implementation

`proof-before-rust.at`, `.log`, and `.sha256` record the checked Lean 4.30.0
module before the Rust edit recorded by `rust-patch.at`. Ten theorems use the
existing `EndpointDelegation.Source.before` and candidate-admission semantics.
They establish strict source order, preservation under arbitrary seq/par/route/
roll contexts, exclusion of independent parallel siblings, the retained-bit and
whole-region containment conditions, direction independence of this structural
classification, and the unchanged current-visit requirement for outgoing
operation admission. There are no new axioms or sorry obligations; the listed
kernel axioms are propext and Quot.sound where needed.

This is a proof of the source rule, not whole-Rust refinement. Descriptor scope
bounds and retained bits still depend on the implementation and its regressions.

## Focused change

The only production behavior change removes the receive-direction restriction
from `retained_roll_continuation_after`, which is used only to classify a borrow
frontier. It still requires a retained completed enclosing roll, complete
containment of the proposed parallel region, and strict source precedence over
the outside operation. It cannot discard an independent parallel sibling.
Borrowing itself sends and receives no message. The outgoing admission code is
unchanged: `retained_roll_predecessor_end` still permits retained completion only
for an incoming operation, not for a fresh send.

The four-event cursor fixture covers both directions, both retained states,
empty/contained/overlarge ranges, both body events, the sequential successor and
an independent sibling. It also checks that classifying the outgoing successor
does not admit its send while the current parallel visit is unfinished.

## Validation and limits

After the change, all 34 real Endpoint regressions in `nested_parallel_reentry`
(31) and `enclosing_roll_parallel` (3) passed under Rust 1.100.1. This includes
outgoing tails, independent siblings, late reentry, real Endpoint transfers,
cross-lane prefixes and current-visit loan requirements. The guarded build took
28.08 seconds, with peak measured process memory 466,403,328 bytes. The complete
log is in the same fixed ChoreoFix output area as
`core-probe/retained-borrow-endpoint-tests.log`.

Smaller public-Endpoint diagnostic variants did not reproduce the original
failure, including actual store loans, routes and a later parallel order stream.
Their preserved logs are deliberately marked as nonreproductions; the observed
application failure is the actual diagnostic08 trace. The changed cursor checks,
full core suite and fresh normal-flags 16H Wasm cases must be reported from their
own subsequent logs. Passing these 34 regressions alone is not 16H qualification.
