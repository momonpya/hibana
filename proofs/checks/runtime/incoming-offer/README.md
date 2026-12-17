# Incoming-only offer selection

IncomingOffer.lean proves 26 laws for the selection filter used by
Endpoint::offer_incoming and EndpointBorrow::offer_incoming. Its external
proof03 passed before the Rust change. The exact proof source is unchanged.

The existing select_observed_ingress classifier and event-admission predicate
remain mandatory. read_offer_frontier_for_mode preserves the same transport
lane mask while removing autonomous candidates and their unframed priority.
select_scope checks real ingress and errors before restricting its no-frame
fallback. publish_public_route_branch checks both retained and fresh previews
for WireRecv. Legacy offer() passes Mode::All and keeps its original behavior.

These theorems are about those selection rules, not a complete Rust refinement
or a fairness/memory-safety claim. tests/incoming_offer.rs connects cancellation,
original-future wakeup, preview retention, shared public labels, real Endpoint
loan/return, parallel borrows and rejection paths to the actual implementation.
The same eight tests are included in the strict-provenance Miri contract.
