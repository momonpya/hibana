# Temporary resolver refusal before ordinary Wire admission

`TemporaryUnavailable.lean` models the checked source/image boundary for
`ResolverError::unavailable()`. Its 32 claims passed before the corresponding
Rust edit. This is a distinct recoverable refusal; `ResolverError::reject()`
retains its terminal meaning.

## Checked domain and implementation correspondence

The model consumes the existing decoded source, `RustDescriptorImage`, actor
snapshot and public operation cut. It does not replace the sealed program
validation or manufacture a logical-role authority table.

| Model check | Production boundary |
| --- | --- |
| `scopeCheck` | Existing validated image, exact resolver registry dispatch and current actor kernel lease; current scope certificate and resolver id; fault-free observation. |
| `rowCheck` | `declared_send_candidates(view,label)`, exact payload schema, immutable logical view, the operation's source interval and owned lane. |
| `headCheck` | Actual `source_route_bounds` and `source_event_is_head` for either arm, with the selected physical source owner equal to the current actor. |
| `borrowCheck` | Ordinary `PublicActiveOp::Send`, issued view/header, same actor, and no overlapping active operation in an owned lane. |
| `ScopeObservation` | Existing `selected_live_arm_for_scope` and `parked_preview_arm_for_scope`. A completed older roll visit can still have a raw saved selection. That saved selection is neither erased nor treated as a live new visit. |
| `decode` | Only qualified `ClusterError::ResolverUnavailable` becomes the private `ControllerSendPreview::Unavailable`; other contexts retain `ResolverReject`. |
| `Errors` | Existing preview error cell and its last-error ordering are unchanged. A separate local Boolean records qualified refusal, and every existing error wins over it. |
| `faultFirst` | Existing session fault is checked both before preview and after callback invocation. A callback cannot hide a concurrent/reentrant fault with temporary refusal. |
| `finish` | Existing ordinary send error completion restores Idle and releases the operation's pending input/waiter without admitting a send. No new persistent protocol state is added. |

The implementation is in `send_preview.rs`, `send_preview_authority.rs`, and
`decision_resolver/impls/send.rs`. Dynamic dispatch preserves the new callback
error kind until that exact pre-admission boundary. Offer selection maps it to
the existing terminal rejection. Materialized branch sends and live selected
visits keep their original authority and do not reconsult the callback.

## What is established

The accepted refusal has an actual decoded outgoing Wire row, matching complete
contract and source head owned by the live actor. Endpoint payloads, other
operation modes, retired views, overlapping operations, live selections and
parked selections do not qualify. No successful operation or authority is
added. Existing successes and errors for an old-only answer sequence are
unchanged. Temporary refusal cannot override an existing fatal result. It does
not select a route, reset a roll, encode a payload, prepare ownership transfer,
poll transport or commit source progress. A later new ordinary operation can
use the existing successful admission path after actual application data changes.

## Boundaries retained from existing proofs and code

Sealed image decoding, source-head query correctness, valid actor snapshots,
current kernel lease and resolver registry binding are premises established by
the existing implementation/model boundary. The live-selection completion query
is not re-proved here. The model explicitly records its result. Arbitrary
application callback side effects, resolver audit emission and session-membership
sealing are outside the claim of unchanged protocol progress. No fairness,
automatic retry or same-Future Pending guarantee is introduced.

The audit result is `0xfe`, distinct from successful arms `0`/`1` and terminal
rejection `0xff`. It is not a choice and does not advance a source visit. The
existing audit record carries actor/session/scope/policy, but no candidate row or
send-mode identity. Therefore exact ordinary-Wire qualification is a core
model/native/Miri obligation; an external trace checker can independently check
only the evidence its format actually carries.

## Proof-first evidence

The accepted pre-edit source SHA-256 is
`07a8af5b748e264128639f41e5243e0d64e2b6e0a35284b50772b7d9cbaeddd1`;
its fresh compiled object is
`2dffdf8655d771088054cc3923a0d2b8cc16b2a6760f16a16d207c1e39da5442`.
All 32 printed claims use only `propext`/`Quot.sound` or no axioms, and the
whole-module compiled declaration audit passed. The original proof01 elaboration
failure is preserved separately. Normal supplemental-proof discovery includes
this checked source; final normal qualification must use the final Rust bytes.
