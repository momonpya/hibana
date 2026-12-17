# Common receive credit and structural permanent guards

`OriginBounds.lean` proves the construction-only positive attempt in
`src/g/source/ownership/actors/reentry.rs`, retaining the original exact
component and resource-guard search whenever the attempt is inconclusive.
The original 39 claims and definitions are unchanged. Eight guarded-flow claims
and nine structural-certificate claims extend the same registered module, for
56 claims in total, with only `Std` as a dependency.

The extended module was compiled and freshly audited before the corresponding
Rust edit. The audit checks the complete module's declarations and theorem
axioms; its successful result introduces no compiled axioms, holes, native
decision procedure or new trust rule. The ordered proof and edit receipts are
kept with the release's validation evidence.

## Common source scan

For concrete physical actors, `origins` first checks the source with
`common_permission_prefix`. A sender must be the resource's entry owner, have
received earlier in the same possible visit, or have the permanent structural
guard described below. A successful scan permits the existing exact resource
obligation. Every false or unresolved result starts the original exact graph
and guarded permission calculation with fresh scratch arrays.

| Source case | Receive-credit behavior |
| --- | --- |
| Send | Check the actual sender before recording the actual receiver. |
| Seq | Pass the first child's credit to the second child. |
| Par | Start both children from the same incoming credit; union only after both complete. |
| Known Route | Visit the selected arm under the existing context. |
| Unknown Route | Check both arms from the same incoming credit; retain only their intersection. |
| Roll | Apply the same rule to the body's selected visit. |

Only a fully concrete actor image enables the shortcut. Unresolved operands
and conditional actor bindings use the original exact search. No source limit,
runtime admission rule, public API, session field or resource-guard predicate
changes. The four-u64 guard cache is compiler scratch for one immutable
body/owner/path query, rather than receive credit or runtime progress.

## Structural guard certificate

The shortcut never infers that an arbitrary positive partial guard-oracle
answer remains positive. It establishes a narrower certificate directly from
the immutable source, covering every compatible complete choice assignment.

| Implementation | Required fact and proof correspondence |
| --- | --- |
| `known_prefix_owner` | Walk the role-transfer index backwards before body entry and inspect the latest raw full-key transfer. Its receiver must be the guarded actor and its entire ancestor path must be known present. No unknown or excluded later transfer is skipped. Filtering completed choices cannot introduce a later transfer. |
| `possible_guard_return` | Inspect every raw same-key transfer strictly after the guard. Any possible return to the actor refuses the certificate. Branches are not filtered away, and a conditional receiver refuses conservatively. Raw absence therefore implies absence on every completed path. |
| `permanent_direct_guard` | The guard is an actual Endpoint transfer at or after body end, before the departure, with a different full key used in the body. Its sender is the guarded actor and its receiver is the resource owner. Structural `before`, known ancestor presence, known entry owner and raw no-return are all required. |
| `structural_guarded_departures` | Every possible full-key owner departure after body end must have such a guard, including unselected or unknown arms. At least one departure must be known present. Empty or entirely unresolved suffixes cannot succeed. |
| Existing exact guard | On every selected completed path, both the guard and the selected departure are present. The guard's receiver is the departure's sender, giving the existing direct causal edge. The exact entry owner agrees and the selected return search yields none, so the existing permanent branch succeeds. |

Every resource comparison includes both component and logical role;
role-specific buckets are only indexes. Only actual Endpoint payloads count.
The structural order check does not treat preorder position across independent
parallel siblings as causality. More general indirect causal and temporary
guards retain the exact fallback.

The positive ancestor walk theorem connects `present_at == Ok(true)` to every
enclosing route being selected. The prefix theorem connects the last raw
full-key handoff to the selected entry-owner query; existing validated prefix
and cached entry-owner contracts are reused. The no-return and direct-causal
facts then prove guard inclusion for every compatible completion. The guarded
source induction combines that inclusion with actual receive credit and the
original all-row-to-exact-component permission result.

## Validation boundary

Source decoding, full-key transfer indexes, physical actor binding, structural
order, cached prefix queries and the existing selected-body search remain
explicit implementation correspondence obligations. This model is not a
machine translation of the entire Rust compiler or proof of application
effects. Frozen Rust tests compare the optimized checker with its original
exact path, preserving acceptance and rejection.

Focused regressions cover concrete actors across all four bitset words,
completed route alternatives, independent parallel retirement, indirect causal
guards, temporary returns, same-role/different-component resources and unknown
guard presence. Existing union/find oracle, receive-credit, conditional actor,
parallel and reentry checks remain active. Normal const construction keeps its
existing evaluation limit and resource guard; native speed measurements alone
do not establish projection or application acceptance.
