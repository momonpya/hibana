# Current source binding and quiet-completion composition

This review renews two whole-file source bindings after previously adopted
changes. It changes no Rust operation, Lean theorem statement, public claim
inventory, axiom policy or gate algorithm. The same three complete Rust files
remain mandatory before-and-after inputs of `check.sh`.

## Exact prior and current sources

The previous `owned.rs` and `reentry.rs` bytes were recovered from the saved
`canonical-adoption157/before` source tree and match their former pins exactly.
The current bytes are identical to the salvaged canonical workspace and
predate the disposal/wake/quiet-completion work. The actual original `--models`
exit 96 exposed this stale binding; that failed receipt is retained.

| Source | Former SHA-256 | Reviewed current SHA-256 |
| --- | --- | --- |
| `src/endpoint/kernel/core/owned.rs` | `1ccd843a0511901a0c21e35f29afdc53fd061299d0a002b01c9a6cc3c5a12096` | `7cda23e81b1bde82fcbd5bc4d5d0dc7da7fb7f6360e941313e6dba5af307cf13` |
| `src/g/source/ownership/actors/reentry.rs` | `e1cc07e9dfe43873e894fc88e213a7bd953ab53edad73ce92d08e065553bac9d` | `032157ac89d00b78b0757ba3eab0e452f6bfdbdeab80a2ff39337000b36a6ec1` |

`reentry/foreign_receiver.rs` is byte-identical to its original pinned source,
SHA-256 `b329611e368e7f264d713169661860b871d6bf5f5e8912a6e99b6c642831ecf4`.
The source-binding review packet preserves the exact old/current sources,
complete diffs, function comparisons, original proof sources and their actual
successful compiled-module receipts. These independent proof receipts are
not extra claims in the common static theorem inventory.

## Compiler-side correspondence

`permission_event` and `permission_prefix` are byte-identical to the pinned
version. The foreign certificate is still attempted only after the ordinary
guard returns `Ok(false)`; its success grants only the exact event and does not
set actor-wide guard permission. `guarded_departures`, `entry_owner`, `owner`,
`first_role_transfer`, `message_at`, `side`, `present_at`, `transfers_from`,
`uses_in` and `guard_covers_departure` also retain their complete bodies.

The changed semantic dependencies have their own established correspondence:

| Changed dependency | Preserved result and proof support |
| --- | --- |
| `index_scopes` | All old route/exclusion records and inherited links are written exactly as before. New nonrepeating and nullable columns are separate fields. `NonrepeatingIndex.indexed_is_exact_for_every_source_ordinal` and `NullableIntervalIndex.encoded_column_is_exact` / `indexed_equals_body_local` bind those added columns to their original tree queries. |
| `before` | `BeforeAncestor.actual_indexed_parents_increase` derives increasing nonzero parents from the actual Seq/Par/Route/Roll writes. `complete_original_loop_and_early_loop_agree` closes the bounded traversal, and `original_before_bounds_and_result_are_unchanged` preserves the complete result, including the original bounds rejection. This covers `restoration_group` and its ordering checks, not an arbitrary unvalidated parent table. |
| `collect_entry_owners`, body-use scratch | Existing owner insertions are unchanged. A separate full-key use summary covers the exact original body interval and every arm. `BodyUseSummary.exact_interval_query_preserves_the_original` and `source_body_scan_answers_the_exact_full_key` preserve component collisions and the conservative fallback. In both replaced callers the former interval ends at `body.start + body.source.event_count()`. |
| `excluded_until` | `OuterObstacle.indexed_parent_chain_has_the_same_complete_result` retains the same full `Result`, first unresolved scope and exclusion bound; an outer obstacle still masks inner answers. |
| `origins_graph` | The former Send effect is factored unchanged into `origins_graph_event`. The sequential fast path visits the same original ascending leaves. `SequentialOrigins.the_guarded_dispatcher_preserves_the_complete_original_observation` retains every scratch effect and the first error; nonsequential parent logic is unchanged. |
| Receiver candidates | `ReceiverIndex.concrete_receiver_window_keeps_first_scope_and_all_scratch` and `ReceiverStart.linked_source_construction_has_the_same_candidate` preserve the exact ordered window, lower-bound match, sentinel and conditional dense fallback. No route choice or owner fact is invented. |
| Resource-key partitioning and lazy owner scratch | `ReentryKeyPartitions.partitioned_callbacks_keep_the_full_original_verdict_and_path` retains every original full-key obligation and restored path; the bounded stride visits each eligible symbol in exactly one band. The pure owner summary is created only at its first actual use. The original diagnostic traversal remains separately available. |

The added nullable-origin check is an additional obligation after the existing
selected-body check. Its first-entry and source-cut correctness belong to the
separately adopted nullable proofs; they are not claimed as consequences of
the restoration certificate. Test/profile-only comparison routines do not
participate in normal admission. The nine independent support modules named
above retain their original successful proof receipts with zero added axioms.

## Runtime preflight correspondence

The saved adoption157 record already binds the exact old/current `owned.rs`
pair to the public-source-cut adoption. The old actual-reentry path still
selects the same scope and checks the same available epoch. It now calls
`preflight_entry_views_at(..., resetting=true)`; the foreign wire-origin/live
local receiver guard is byte-identical and precedes the body-row loop.

`preflight_nullable_event` and the source-cut obstruction can add recoverable
rejection. On actual reentry, the first-entry-only role skip is disabled and
the retained-child condition reduces to the old predicate. Payload-borrow,
selected-owner and receipt checks remain. Therefore, for the same stable
observed state, successful actual reentry passes the former restoration guard.
The `resetting=false` first-nullable-entry path has its separate nullable
justification and is not silently identified with an old reset.

## Required R returns remain an obstruction to quiet completion

The final restoration theorem uses the strict
`OwnedRetirement.sourceViewComplete?` observation. Current runtime completion
has an additional quiet nullable-body certificate. The strict theorem is not
silently reinterpreted to cover that new branch. Its required-return case has
the following concrete composition with the new checker.

1. Under the existing complete raw R catalogue, actual physical history and
   initial-custody premises, the first real local R disposal has an outstanding
   nested group with source word
   `[receivedR, receivedG, returnedG, returnedR]`. The proof of
   `an_outstanding_R_group_has_its_actual_pending_return` already derives a
   current prefix position `0 < position < 4`. Its `sourceFramePrefix` witness
   at index zero gives `done receivedR = true`; its existing conclusion gives
   `done returnedR = false`. This is a current retained partial prefix, not
   credit borrowed from a completed earlier invocation.
2. The unchanged `restoration_context` checks identical membership in **every
   original source Roll** for all four group rows. The corresponding
   `SourceOrderGroup.uniformReset`, derived by `checkedGroup`, puts `receivedR`
   in every possible Roll containing `returnedR`. This includes nullable
   ancestors around a positive nested roll.
3. `nullable_body_quiet` scans all current actor-local rows in those exact
   source bounds and rejects retained completion. The actual local received-R
   row therefore makes every such covering body nonquiet, even when the R
   header has already retired during Drop or another logical view carried the
   communication. Header retirement does not erase that actor's done row.
4. `nullable_quiet_event_is_retired` requires quietness before checking retired
   heads and the terminal cut. Consequently it cannot discharge this required
   pending return. With no nullable ancestor the new callback also grants
   nothing. Every original return blocker is retained, so the existing
   pending-source/fault rule still disables publication in this restoration
   domain.

This argument uses the existing source-prefix and uniform-membership facts;
it adds no theorem axiom or unchecked permission. The general
`NullableViewCompletion` results independently retain each original blocker,
reject nonquiet/current accepted work and preserve the full invocation
identity. `RetiredViewCustody` does not turn a pending required return into
completion; its disposal certificate requires the already drained, fault-free
retirement boundary. Deferred wake delivery likewise creates no receipt or
source progress.

The original descriptor-to-row correspondence, actual retained-history and
affine transport premises remain explicit. This finite source review does not
assert an extraction theorem for all Rust instructions or unconditional
executor progress.

## Validation boundary

The source pins are renewed only for the exact reviewed full files. The
16-module, 132-public-claim supplemental inventory, proof sources, base-module
pins, whole-module axiom audit and before/after source checks remain unchanged.
Run the original `proofs/supplemental/foreign-receiver/check.sh` on these bytes
and retain its actual result. A successful focused run does not retroactively
change the earlier original `--models` exit 96 into a full pass.
