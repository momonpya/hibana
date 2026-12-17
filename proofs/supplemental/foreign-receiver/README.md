# All-raw restoration certificate: proof to implementation

## Exact boundary

This candidate adds one sufficient, conservative source certificate for one foreign wire origin. The previously adopted guards, ownership analysis, route splitting, borrow checks, and current-roll checks remain in place. The certificate grants no permission to another event by the same actor and creates no runtime table, protocol message, public API, or shared visit counter.

The proof establishes a conditional theorem about the actual checked source and physical transfer chronology. The Rust implementation below checks its finite source conditions. The Rust compiler is not itself translated into Lean; correspondence with the existing source descriptor, operation lease, transport, and retirement rules remains the explicit implementation boundary. The native tests and original constructor checks cover those concrete paths separately.

The exact prior proof is `RestorationTransportCuts.lean`, SHA-256 `baa88f004cc456cd6b7a3442bacf58f71436b4edb29e6d64fa8fad10fd984615`. Its compiled object has SHA-256 `6cca2f2cabef98511d1ecd1d4c5b90e1ca5f89aa992a3fc722672f97a7ac7563`. The ordinary module audit completed with 17 public claims, all private helpers audited, zero compiled axioms, and 105 unchanged imports. `prior-proof.json` records this evidence before the Rust edits.

Here R is the queried reentry resource, G the exact logical sending view of the old wire origin, A the physical origin actor, and O the checked entry owner of R. Names and numbers from the application are not present in the Rust certificate.

## The three production edits

| Rust change | Finite condition or runtime observation | Lean correspondence |
| --- | --- | --- |
| `reentry/foreign_receiver.rs`: `restoration_actors_fixed`, `raw_transfer`, and the final catalogue comparison | Every raw R/G transfer, including unselected arms and intra-actor boundaries, uses its full endpoint key and concrete physical actors. Each G receipt/return and each A-side R receipt/return is represented exactly once. Extra or duplicate boundaries decline. | `RawRestorationCatalogue.allRawTransfersFixed`, `partitionCheck`; complete raw source partition and actual receipt/acceptance count projections. |
| `restoration_return`, `nested_resource_receipt`, `restoration_group` | Exact reverse logical keys and physical actors; actual strict source order; identical route ancestry and membership in every source roll. A nested group is exactly receive R, receive G, return G, return R. | `SourceRestorationGroups.groupCheck`; `NestedExcursion`; actual nested source word, partial-prefix and count theorems. |
| `restoration_context` | Route and roll membership are checked in the same full source tree, not only in flattened projected intervals. For every containing roll, each common route either encloses the roll or is enclosed by it. A roll outside the group cannot reset a shared route ancestor. | `outsideChoicesStay` and `retainedChoicesCovered`, including `sourceChildRetainsRoute`. The laminar source ancestry supplies these exact relationships; retaining an unknown choice is never assumed. |
| `dose_return_precedes_departures` | For each R-carried G pair, the real G return structurally precedes **every** R departure from O, or the pair and departure lie in opposite arms of the same source route. This includes the final R handoff to a third actor. | `PendingRestorationLoan.departureAfterReturn`; `an_admitted_departure_closes_every_committed_Dose_pair`; current real return, never a prior visit's done bit. |
| `custody_guarded_origin` | Wire payload only; exact foreign receiver R; concrete source sender A and receiver O; G is an actual transferred view and is not transferred in the queried body; its actual entry owner is A. Actual initial ownership queries establish that neither R nor G began at A. | `initialG`, `initialR`, fixed source/image identity, and the complete catalogue hypotheses of `every_live_catalogued_G_during_R_absence_has_R_custody_or_retirement` and the retirement theorem. |
| `reentry.rs`: the `permission_event` fallback | The new positive answer applies to this exact event only. It does **not** set the existing actor-wide guard cache. Unknown source choices still return their existing scope obligation. | The proof protects one G-to-R wire origin under its concrete source/image identity. It does not establish permission for every send by A. |
| `owned.rs`: `preflight_roll_entry_views` | During actual roll reentry, an old wire send whose checked receiver is foreign declines recoverably when that receiver's existing affine header has a live local generation. It reads the existing resident view and does not mutate it. | Live local R custody is observable through the existing header. `every_live_catalogued_G_during_R_absence_has_R_custody_or_retirement` supplies the custody/retirement disjunction. Existing actual retirement with the source-required R return pending disables publication. |

The Dose transport cut additionally uses the existing all-slot payload reservation, pending Send/BranchSend leases, source admission, physical transfer observations, and matching per-channel FIFO. Those implementations are unchanged. The proof rules out an unpublished carried Dose send while the real R value is reserved or absent. It does not assume a safe-reentry predicate.

At runtime, the immutable compiled event atom supplies the target role and its checked physical actor binding. The current operation must be the atom's sending view, its physical sender must be the current actor, and its receiver must be a different fixed actor. `actor.views.get(atom.to)` then queries that target role in the **current actual resident actor**, with the same `generation() != 0` issuance meaning already used by the surrounding preflight. This is the existing source-key-to-compiled-role projection, not a new role-only replacement for the source full-key checks. The compiler certificate still compares full component/role keys before any projected runtime lookup is relevant.

The retirement branch is not an assumption that users never drop endpoints. Every A-side R boundary belongs to an ordered group whose actual outgoing endpoint payload requires R. At its first checked local disposal, the actual group return is pending and the existing source-completion/fault rule disables publication. The public drop regression exercises this branch.

## Conservative rejection and fallback

The new certificate declines when any relevant actor is conditional; any full key or logical return direction differs; any raw receipt or return is missing, duplicated, or sent through an unsupported third holder; R or G initially belongs to A; G moves inside the queried body; a group crosses a parallel boundary, a different route arm, or a roll reset; or any Dose return fails the all-departure order test. An unresolved entry owner retains the ordinary scope split.

A return-first order, receive R / receive G / return R / return G, was accepted by the earlier **unadopted** candidate03. The new nested proof does not cover that order. `evidence/constructor-controls01` confirms a normal `ReentryResourceKnowledge` decline, and controls02 preserves that explicit limit. This is not a regression of canonical core16; candidate03 was never adopted.

The ordinary existing guard is tried first. Its positive result and cache behavior remain unchanged. The new certificate is attempted only after that guard returns `Ok(false)`; unresolved ordinary paths retain the existing error/split path. Failed new checks grant nothing. Runtime preflight still performs its original epoch, preserved-child, payload-borrow, selected-owner and receipt checks.

## Reproduction from this distribution

From the Hibana repository root, run:

```sh
bash proofs/supplemental/foreign-receiver/check.sh
cargo test --locked --test foreign_receiver_restoration -- --test-threads=1
```

The proof entry point is also registered in the normal implementation proof
gate. It builds the 84 required unchanged model modules serially, then compiles
and audits all 16 preserved new source modules in dependency order. Its exact
132-public-claim inventory includes the 17 final transport/custody claims.
Every module is checked by the existing whole-module compiled-axiom auditor,
including private and unused declarations. It uses the repository's Lean pin,
one compiler process at a time, and no network or model call.

`modules.txt`, `claims.txt`, `sources.sha256`, and `base-sources.sha256` bind the
closed proof chain. The runtime checks cover direct and borrowed current peer,
fresh received occurrences, required-return drop, omitted raw arms, duplicate
R boundaries, wrong holders, different roll resets, and event-local permission.
The four focused runtime tests are the direct, held-peer, fresh-occurrence and
required-return-drop tests in `tests/foreign_receiver_restoration.rs`.

The proof states sufficient source/transport conditions. It does not assert
that arbitrary Rust code or every possible transport follows those conditions.
The distribution contains no application-specific API or protocol flags.

## Current source binding

[Current source correspondence](CURRENT-SOURCE-CORRESPONDENCE.md) records the
exact adopted-source provenance for the renewed whole-file Rust pins. It maps
the unchanged event-local certificate and runtime live-peer guard through the
separately proved index, traversal and first-nullable-entry changes. It also
explains why an outstanding required R return remains blocked under the new
quiet nullable completion query; the older strict completion theorem is not
silently generalized. The proof inventory, axiom policy and before/after
source-integrity checks remain unchanged.
