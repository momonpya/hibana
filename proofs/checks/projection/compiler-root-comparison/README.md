# Exact reentry component comparison

`RootComparison.lean` proves the construction-only optimization in
`src/g/source/ownership/actors/reentry.rs::Checker::origins_graph`.
The route-summary loop compares component representatives and seeded bits.
Its first optimization skips the two root searches only when both actors
already point to themselves. Its second compares only the ascending set of
actual event actors when all event operands are concrete references.

In that case, both `component_root` loops are inert: the representative is the
same actor and path compression writes no parent entry. The model includes
both complete parent maps and both seed maps in its result. The six theorems
show exact result/state equality and preservation for any continuation. The
fallback is the original comparison.

The `ActorDomain` namespace adds 26 claims for the second optimization. It
connects marking every event sender and receiver to the complete membership
set, proves every concrete operand lies below the existing computed bound,
and proves support preservation under both root compressions and every real
union. Outside-domain actors remain self-rooted and unseeded; active parent
chains remain inside the domain. An omitted comparison therefore returns
equal without changing either complete forest. Filtering the original
ascending loop preserves the first rejection, all compression side effects
and both final forests. The final theorem composes this result with the
singleton-root shortcut.

The production domain is private construction scratch. `Checker::new` marks
both physical operands from every immutable event pair, including unchosen
source arms, and collects the marked actors in ascending order. Its u16 count
represents all 256 possible u8 actors. Any event operand at or above 256
disables the specialization and retains the original dense actor bound,
including actor-choice leaves. Unused choice rows do not disable a concrete
event image, and their unused actors are not inserted into its sparse domain.
Logical sender/receiver/Endpoint-payload keys only select a seed Boolean;
they do not provide physical union operands.

The source correspondence is narrow and explicit: `origins_graph::Send`
obtains both union operands through `side(start, 0/1, path)`. That function
reads the same immutable event pair and calls `ActorRef::resolve`; a concrete
reference returns its own u8 value without inspecting any choice. All forest
mutations are initialization, copying, `component_root`, or `join_component`,
which are the modeled operations. The source does not acquire a relaxed
acceptance rule, runtime state, API, application-specific bound or budget.

Fuel totalizes the model on arbitrary parent maps, including malformed cycles;
the equality covers all such inputs because the special case terminates in
one root check and all other cases use the original model. This does not claim
a new Rust termination rule or general compiler refinement. The sparse
comparison additionally requires the proved support invariant, established
from the real event operands and initialization. The production arrays retain
their existing u8 representation and the exact prior comparison operation.

The normal standalone implementation-theorem collector includes this module.
The existing native three-edge reachability, merged-versus-selected-path and
full-u8 component tests exercise the production traversal independently.
Additional native fixtures cover unused choice leaves, duplicated operands,
all 256 actors, conditional fallback, and complete sparse/dense returned
states across 24,576 cases. The exact application constructor that motivated
the work is measured separately under its original forbidden-long-const-
evaluation lint; that measurement is not assumed by the theorem.
