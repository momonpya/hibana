//! Native measurements of source lowering, enabled with `--cfg hibana_profile`.
//! The source and actor image use the same constants as `project`. Lane
//! assignment runs natively so host profilers can inspect its call stacks.
//! A normal build still checks projection through const evaluation.

use super::ProgramShape;
use crate::runtime::program::Projectable;

/// Work performed while assigning receive lanes to one source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceProfile {
    /// Number of source events and structural markers.
    pub source_rows: usize,
    /// Bytes of compiler workspace used by the local dependency scan.
    pub dependency_workspace_bytes: usize,
    /// Number of messages in the global protocol.
    pub events: usize,
    /// Number of conditional owner expressions in the compiled protocol.
    pub actor_decisions: usize,
    /// Number of lanes used by the assigned source.
    pub lanes: usize,
    /// Whether the assigned lanes preserve receive order.
    pub receive_causal: bool,
    /// Complete builds of the logical receiver/direction index.
    pub receive_index_builds: usize,
    /// Source event rows visited by the direct receive-color constructor.
    pub refinement_event_visits: usize,
    /// Sender adjacency entries visited by the direct receive-color constructor.
    pub refinement_neighbor_visits: usize,
    /// Inspections that start at the beginning of the source.
    pub full_inspections: usize,
    /// Inspections that resume at a previously rejected receive.
    pub resumed_inspections: usize,
    /// Attempts to assign new lanes to an arm or individual event.
    pub alignment_attempts: usize,
    /// Successful changes to the lane assignment.
    pub recolorings: usize,
    /// Pointwise causal queries while checking proposed lane assignments.
    pub alignment_pair_queries: usize,
    /// Receive candidates inspected while refining proposed lane assignments.
    pub alignment_candidate_inspections: usize,
}

pub(crate) struct Counters {
    pub receive_index_builds: usize,
    pub refinement_event_visits: usize,
    pub refinement_neighbor_visits: usize,
    pub full_inspections: usize,
    pub resumed_inspections: usize,
    pub alignment_attempts: usize,
    pub recolorings: usize,
    pub alignment_pair_queries: usize,
    pub alignment_candidate_inspections: usize,
}

impl Counters {
    pub(crate) const fn new() -> Self {
        Self {
            receive_index_builds: 0,
            refinement_event_visits: 0,
            refinement_neighbor_visits: 0,
            full_inspections: 0,
            resumed_inspections: 0,
            alignment_attempts: 0,
            recolorings: 0,
            alignment_pair_queries: 0,
            alignment_candidate_inspections: 0,
        }
    }
}

/// Measure lane-assignment work for the same source used by `project`.
///
/// Time this call externally with `std::time::Instant` and pass the input and
/// output through `std::hint::black_box`. Cached source emission and actor-image
/// construction happen at compile time and are outside this native measurement.
pub fn source<P: Projectable>(program: &P) -> SourceProfile {
    let _ = program;
    let lower: fn() -> SourceProfile = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(
            rows,
            |CAPACITY| super::source::profile::<P::Steps, CAPACITY>
        )
    };
    lower()
}

/// Rerun source emission with the compiled actor bindings.
pub fn source_emission(program: &impl Projectable) -> bool {
    construction_pass(program, SourcePass::Emission)
}

/// Rebuild the source's actor bindings from the typed protocol.
pub fn actor_image(program: &impl Projectable) -> bool {
    construction_pass(program, SourcePass::Actors)
}

/// Check resource-dependent repetition using the retained ownership facts.
/// Source ownership compilation remains outside this native measurement.
pub fn reentry_knowledge(program: &impl Projectable) -> bool {
    construction_pass(program, SourcePass::Reentry)
}

/// Locate the first rejected roll and resource using the production checker.
/// The tuple is (source start, source component, logical resource role).
/// This diagnostic adds no runtime state and is compiled only for profiling.
pub fn reentry_conflict<P: Projectable>(_program: &P) -> Option<(usize, u16, u8)> {
    let inspect: fn() -> Option<(usize, u16, u8)> = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| super::source::profile_reentry_conflict::<
            P::Steps,
            CAPACITY,
        >)
    };
    inspect()
}

#[cfg(test)]
mod reentry_diagnostics_tests {
    use super::*;
    use crate::{Endpoint, g};

    #[test]
    fn a_conflict_names_the_production_rejected_roll_and_resource() {
        type Loan<'run> = g::Msg<1, Endpoint<'run, 10>>;
        type Ready = g::Msg<2, ()>;
        type Tick = g::Msg<3, ()>;
        type Read = g::Msg<4, u32>;
        let source = g::seq(
            g::send::<0, 1, Loan>(),
            g::seq(
                g::send::<1, 2, Ready>(),
                g::seq(
                    g::seq(g::send::<2, 1, Tick>(), g::send::<10, 4, Read>()).roll(),
                    g::send::<1, 5, Loan>(),
                ),
            ),
        );
        assert!(!reentry_knowledge(&source));
        assert_eq!(reentry_conflict(&source), Some((2, 0, 10)));
    }

    #[test]
    fn same_visit_permission_and_sources_without_loans_have_no_conflict() {
        type Loan<'run> = g::Msg<1, Endpoint<'run, 10>>;
        type Permit = g::Msg<2, ()>;
        type Tick = g::Msg<3, ()>;
        type Read = g::Msg<4, u32>;
        let source = g::seq(
            g::send::<0, 1, Loan>(),
            g::seq(
                g::seq(
                    g::send::<1, 2, Permit>(),
                    g::seq(g::send::<2, 1, Tick>(), g::send::<10, 4, Read>()),
                )
                .roll(),
                g::send::<1, 5, Loan>(),
            ),
        );
        assert!(reentry_knowledge(&source));
        assert_eq!(reentry_conflict(&source), None);
        let ordinary = g::send::<0, 1, Tick>().roll();
        assert!(reentry_knowledge(&ordinary));
        assert_eq!(reentry_conflict(&ordinary), None);
    }
}

/// Rebuild the shared scope information used by local projection.
pub fn scope_facts(program: &impl Projectable) -> bool {
    construction_pass(program, SourcePass::Scopes)
}

pub(super) enum SourcePass {
    Emission,
    Actors,
    Reentry,
    Scopes,
}

fn construction_pass<P: Projectable>(_program: &P, pass: SourcePass) -> bool {
    let run: fn(SourcePass) -> bool = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| super::source::profile_construction::<
            P::Steps,
            CAPACITY,
        >)
    };
    run(pass)
}

/// Rerun source-order validation for one projected participant.
///
/// This runs the same validator as projection, natively over the compiled image.
/// Source emission, image construction and the other projection checks remain
/// compile-time work. Time the call externally and sample it in a separate run.
pub fn operation_order<const ROLE: u8>(program: &impl Projectable) -> bool {
    local_pass::<ROLE, _, 0>(program)
}

/// Rerun local image planning and compare its size with the compiled image.
///
/// Source emission, actor rows and role counts are cached at compile time.
pub fn role_plan<const ROLE: u8>(program: &impl Projectable) -> bool {
    local_pass::<ROLE, _, 1>(program)
}

/// Rewrite the local image using the same buffer size as normal projection.
///
/// Planning, source emission and actor rows are cached at compile time.
pub fn image_emission<const ROLE: u8>(program: &impl Projectable) -> bool {
    local_pass::<ROLE, _, 3>(program)
}

/// Rerun the compiled image's event and ownership validation.
///
/// This uses the same immutable image accepted by normal projection.
pub fn resident_validation<const ROLE: u8>(program: &impl Projectable) -> bool {
    local_pass::<ROLE, _, 2>(program)
}

fn local_pass<const ROLE: u8, P: Projectable, const PASS: u8>(_program: &P) -> bool {
    let validate: fn() -> bool = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(
            rows,
            |CAPACITY| super::role_projection::profile_local_pass::<ROLE, P::Steps, CAPACITY, PASS>
        )
    };
    validate()
}

#[cfg(test)]
mod tests {
    use super::{
        actor_image, image_emission, operation_order, resident_validation, role_plan, scope_facts,
        source, source_emission,
    };
    use crate::{Endpoint, g};

    #[test]
    fn operation_order_uses_the_projected_actor_for_delegated_roles() {
        type Loan = g::Msg<1, Endpoint<'static, 2>>;
        let global = g::seq(
            g::send::<0, 1, Loan>(),
            g::seq(g::send::<2, 3, g::Msg<2, ()>>(), g::send::<1, 0, Loan>()),
        );
        assert!(source_emission(&global));
        assert!(actor_image(&global));
        assert!(scope_facts(&global));
        assert!(operation_order::<0>(&global));
        assert!(operation_order::<1>(&global));
        assert!(operation_order::<2>(&global));
        assert!(operation_order::<3>(&global));
        assert!(role_plan::<0>(&global));
        assert!(role_plan::<1>(&global));
        assert!(role_plan::<2>(&global));
        assert!(role_plan::<3>(&global));
        assert!(image_emission::<0>(&global));
        assert!(image_emission::<1>(&global));
        assert!(image_emission::<2>(&global));
        assert!(image_emission::<3>(&global));
        assert!(resident_validation::<0>(&global));
        assert!(resident_validation::<1>(&global));
        assert!(resident_validation::<2>(&global));
        assert!(resident_validation::<3>(&global));
    }

    #[test]
    fn ordinary_source_needs_only_one_receive_index() {
        let global = g::seq(
            g::send::<0, 1, g::Msg<1, u32>>(),
            g::send::<1, 0, g::Msg<2, u32>>(),
        );
        let result = source(&global);
        assert!(result.receive_causal);
        assert_eq!((result.source_rows, result.events, result.lanes), (2, 2, 1));
        assert_eq!(result.receive_index_builds, 1);
        assert_eq!(result.refinement_event_visits, 0);
        assert_eq!(result.full_inspections, 0);
        assert_eq!(result.resumed_inspections, 0);
        assert_eq!(result.alignment_attempts, 0);
        assert_eq!(result.recolorings, 0);
    }

    #[test]
    fn ordinary_recoloring_counts_the_direct_constructor_work() {
        let global = g::seq(
            g::send::<0, 2, g::Msg<1, ()>>(),
            g::send::<1, 2, g::Msg<2, ()>>(),
        );
        let result = source(&global);
        assert!(result.receive_causal);
        assert_eq!((result.events, result.lanes), (2, 2));
        assert_eq!(result.receive_index_builds, 2);
        assert_eq!(result.refinement_event_visits, 6);
        assert_eq!(result.refinement_neighbor_visits, 6);
        assert_eq!(result.full_inspections, 0);
        assert_eq!(result.resumed_inspections, 0);
        assert_eq!(result.recolorings, 1);
    }

    #[test]
    fn delegated_source_reports_repairs_and_final_validation() {
        type Loan = g::Msg<240, Endpoint<'static, 36>>;
        let global = g::seq(
            g::send::<3, 2, g::Msg<160, ()>>(),
            g::seq(
                g::send::<1, 2, Loan>(),
                g::seq(
                    g::send::<36, 1, g::Msg<241, ()>>(),
                    g::send::<1, 36, g::Msg<249, ()>>(),
                ),
            ),
        );
        let result = source(&global);
        assert!(result.receive_causal);
        assert_eq!((result.source_rows, result.events), (4, 4));
        assert_eq!(result.receive_index_builds, 2);
        assert!(result.refinement_event_visits >= result.events * 3);
        assert_ne!(result.refinement_neighbor_visits, 0);
        assert_eq!(result.full_inspections, 0);
        assert_ne!(result.recolorings, 0);
        assert_eq!(result.resumed_inspections, 0);
        assert_eq!(result.alignment_attempts, 0);
    }
}

// cfg(hibana_profile)-only diagnostic. Append to g/profiling.rs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReentryInspection {
    pub start: usize,
    pub end: usize,
    pub component: u16,
    pub resource: u8,
    pub entry_owner: Option<u8>,
    pub nullable: bool,
    pub ordinary_reentry: bool,
    pub nullable_origins: bool,
    pub controlled: ControlledInspection,
}

/// Rerun both original predicates for the first rejected source roll/key.
/// This does not change either predicate or create a projection witness.
pub fn reentry_inspection<P: Projectable>(_program: &P) -> Option<ReentryInspection> {
    let inspect: fn() -> Option<ReentryInspection> = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_reentry_inspection::<P::Steps, CAPACITY>
        })
    };
    inspect()
}

// cfg(hibana_profile)-only immutable predicate readout; no admission change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlledEventInspection {
    pub event: usize,
    pub from: (u16, u8),
    pub to: (u16, u8),
    pub label: u8,
    pub actor_refs: [u16; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlledInspection {
    pub coordinator: Option<u8>,
    pub original_result: Option<bool>,
    pub catalogue: Option<bool>,
    pub first_origin_failure: Option<ControlledEventInspection>,
    pub first_sink_failure: Option<ControlledEventInspection>,
    pub first_unsealed_departure: Option<ControlledEventInspection>,
    pub departure_nonrepeating: Option<bool>,
    pub departure_after_body: Option<bool>,
    pub last_candidate_seal: Option<ControlledEventInspection>,
    pub first_unretired_head: Option<ControlledEventInspection>,
}

// Proposed cfg(hibana_profile)-only readout. No Endpoint or witness is created.
// Append to g/profiling.rs after the shared-core HOLD is released.

/// Immutable source and actor-image fields for parallel-boundary inspection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GeometryRecord {
    /// Original compiled initial logical-to-physical binding, not an owner map.
    InitialActor { logical_role: u8, actor: u8 },
    /// The actual image selected by the requested logical role.
    Actor {
        requested_role: u8,
        actor: u8,
        inspected_view: u8,
        local_rows: usize,
    },
    /// Existing source marker and existing borrowed-lane-mask lookup results.
    Parallel {
        marker: usize,
        start: usize,
        split: usize,
        end: usize,
        left_rows: usize,
        right_rows: usize,
        left_mask_offset: Option<u16>,
        right_mask_offset: Option<u16>,
    },
    /// A lane contained in the original immutable mask table entry.
    BorrowLane { marker: usize, left: bool, lane: u8 },
    /// Existing local row belonging to the inspected logical view.
    Operation {
        local_row: usize,
        source_event: usize,
        from: u8,
        to: u8,
        label: u8,
        direction: u8,
        lane: u8,
    },
}

/// Observe an already-built actor image and its original source par markers.
///
/// This readout does not claim that a group is currently borrowable, does not
/// alter progress, and does not replace diagnose/source-order validation.
/// `direction` uses0 for Send,1 for Recv,2 for Local.
pub fn geometry<const ROLE: u8, P: Projectable>(
    _program: &P,
    view: u8,
    observe: &mut dyn FnMut(GeometryRecord),
) {
    let read: fn(u8, &mut dyn FnMut(GeometryRecord)) = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::role_projection::profile_geometry::<ROLE, P::Steps, CAPACITY>
        })
    };
    read(view, observe);
}

// cfg(hibana_profile)-only measurement of the unchanged const obligation.
/// Run one original source-event reentry interval without constructing a witness.
pub fn reentry_interval<P: Projectable>(_program: &P, index: usize, count: usize) -> bool {
    let run: fn(usize, usize) -> bool = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_reentry_interval::<P::Steps, CAPACITY>
        })
    };
    run(index, count)
}

/// Boundaries around the original per-key construction predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReentryKeyPhase {
    /// Immediately before the original ordinary check.
    OrdinaryBegin,
    /// Immediately after the original ordinary check.
    OrdinaryEnd,
    /// Immediately after the original nullable-origin check, when applicable.
    NullableEnd,
}

/// A read-only observation; no field authorizes source execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReentryKeyCost {
    /// First source event of the repeated body.
    pub start: usize,
    /// Exclusive final source event of the repeated body.
    pub end: usize,
    /// Original full Endpoint key's component.
    pub component: u16,
    /// Original full Endpoint key's role.
    pub role: u8,
    /// The observed call boundary.
    pub phase: ReentryKeyPhase,
    /// The original result, absent before the call.
    pub accepted: Option<bool>,
}

/// Observe original ordinary/nullable predicates for one source interval.
pub fn reentry_key_cost<P: Projectable>(
    _program: &P,
    index: usize,
    count: usize,
    observe: &mut dyn FnMut(ReentryKeyCost),
) -> bool {
    let run: fn(usize, usize, &mut dyn FnMut(ReentryKeyCost)) -> bool = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_reentry_key_cost::<P::Steps, CAPACITY>
        })
    };
    run(index, count, observe)
}

/// Read-only boundaries inside the original nullable owner-origin query.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum OriginCostPhase {
    /// The original complete query for one selected or unresolved path.
    OriginalPath,
    /// A direct untouched original call, outside all nested observation.
    OriginalReference,
    /// Its independent finite owner-chain recheck (included in OriginalPath).
    OwnerChain,
    /// The original structural nullable-context query (included above).
    Context,
    /// The unchanged controlled-receipt fallback, after a concrete false.
    ControlledFallback,
    /// Original entry-owner query in an exact shadow of the fallback.
    ControlledEntryOwner,
    /// Original coordinator query in that same shadow.
    ControlledCoordinator,
    /// Exact catalogue shadow, including its checked observation replays.
    ControlledCatalogue,
    /// Original complete seal query in that same shadow.
    ControlledSeal,
    /// Exact source presence query in an observed catalogue or sink replay.
    ControlledCataloguePresence,
    /// Original origin-cache call on a miss, excluding its observational replay.
    ControlledCatalogueOriginCold,
    /// Original origin-cache call on a hit.
    ControlledCatalogueOriginWarm,
    /// Original reverse sink call, excluding its observational replay.
    ControlledCatalogueSink,
    /// Original head query inside the independently checked cold-origin replay.
    ControlledCatalogueHead,
    /// Original receiver-chain start in an exact ordinary-origin replay.
    ReceiverOriginStart,
    /// Original receiver-chain start at a checked controlled-seal call site.
    ReceiverSealStart,
}

/// Read-only work performed by the original receiver-chain start query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiverStartWork {
    /// Actual physical receiver used by this query.
    pub receiver: u8,
    /// The original lower bound supplied by the enclosing body.
    pub begin: usize,
    /// The existing receiver-chain head, or begin in the dense fallback.
    pub first: usize,
    /// The exact result of the original query, including its sentinel.
    pub candidate: usize,
    /// Number of next links followed before reaching the lower bound.
    pub link_hops: usize,
    /// Whether the original all-concrete receiver index applies.
    pub indexed: bool,
}

/// Observation only; no field supplies execution authority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OriginCostRecord {
    /// Exact original repeated-body range.
    pub range: (usize, usize),
    /// Exact component and role of the checked Endpoint.
    pub key: (u16, u8),
    /// Nested operation being measured.
    pub phase: OriginCostPhase,
    /// True immediately before the operation; false immediately after it.
    pub entering: bool,
    /// Exact Boolean result; None for entry or an unresolved Scope.
    pub accepted: Option<bool>,
    /// Original ordinals for a Context query, or receiver/begin for a seek.
    pub operands: (usize, usize),
    /// Present only on the exit of a receiver-start observation.
    pub receiver_start: Option<ReceiverStartWork>,
}

/// Profile a fixed source interval while comparing all results with originals.
pub fn nullable_origin_cost<P: Projectable>(
    _program: &P,
    index: usize,
    count: usize,
    observe: &mut dyn FnMut(OriginCostRecord),
) -> bool {
    let run: fn(usize, usize, &mut dyn FnMut(OriginCostRecord)) -> bool = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_nullable_origin_cost::<P::Steps, CAPACITY>
        })
    };
    run(index, count, observe)
}

/// Exact comparison of the original traversal and sixteen full-key bands.
/// This observer restores and checks the original ancestor selection scratch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReentryKeyPartitions {
    pub symbols: usize,
    pub original: Option<(usize, u16, u8)>,
    pub original_intervals: [bool; 16],
    pub partitions: [Option<(usize, u16, u8)>; 16],
}

pub fn reentry_key_partitions<P: Projectable>(_program: &P) -> ReentryKeyPartitions {
    let run: fn() -> ReentryKeyPartitions = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_key_partitions::<P::Steps, CAPACITY>
        })
    };
    run()
}
/// Exact query-domain comparison of the source column and original recursion.
/// The operation counts belong only to this diagnostic's enumerated queries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NonrepeatingIndex {
    /// Original source rows with a stored Boolean.
    pub stored_rows: usize,
    /// Rows outside every kind of repetition.
    pub nonrepeating_rows: usize,
    /// Source rows plus three out-of-range probes.
    pub checked_queries: usize,
    /// Original recursive predicate node visits for those exact queries.
    pub recursive_node_visits: usize,
    /// Column reads for those exact queries; invalid queries read no entry.
    pub index_reads: usize,
    /// Nodes in the existing source-indexing walk, before this optimization too.
    pub indexing_walk_nodes: usize,
    /// Unwritten capacity slots, verified to remain false.
    pub padding_rows: usize,
}

/// Compare every source bit and invalid bounds with the original predicate.
pub fn nonrepeating_index<P: Projectable>(_program: &P) -> NonrepeatingIndex {
    let run: fn() -> NonrepeatingIndex = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_nonrepeating_index::<P::Steps, CAPACITY>
        })
    };
    run()
}
/// Exact pair-domain comparison of source-order ancestor scans.
/// Counts belong only to the enumerated pairs, not whole compile performance.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BeforeAncestors {
    /// Original source rows, each used as a query's first ordinal.
    pub source_rows: usize,
    /// All original ordinal pairs and the documented boundary probes.
    pub queried_pairs: usize,
    /// Queries rejected by the unchanged first/second order guard.
    pub bound_rejections: usize,
    /// Exact source table links checked to have increasing nonzero parents.
    pub nonzero_parent_links: usize,
    /// Scope table reads by the unchanged original loop.
    pub original_scope_reads: usize,
    /// Scope table reads after the source-derived early exit.
    pub early_scope_reads: usize,
    /// Queries whose true result is decided before reading a later ancestor.
    pub early_successes: usize,
    /// Longest complete original exclusion chain in these queries.
    pub longest_chain: usize,
}

/// Compare every original source pair and boundary query with the old loop.
pub fn before_ancestors<P: Projectable>(_program: &P) -> BeforeAncestors {
    let run: fn() -> BeforeAncestors = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_before_ancestors::<P::Steps, CAPACITY>
        })
    };
    run()
}

/// Exact original/direct receiver candidates, without changing the traversal.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReceiverCandidates {
    /// Actual source actor-image rows.
    pub source_rows: usize,
    /// Original/new comparisons over every receiver and the documented bounds.
    pub queries: usize,
    /// Queries whose exact result equals their lower bound.
    pub exact_begin: usize,
    /// Queries returning the unchanged absent-chain sentinel.
    pub absent: usize,
    /// Supplemental queries outside the actual source window domain.
    pub supplemental_bounds: usize,
    /// Whether the untouched conditional dense fallback applies.
    pub conditional: bool,
}

/// Compare all concrete candidates and preserve the conditional dense branch.
pub fn receiver_candidates<P: Projectable>(_program: &P) -> ReceiverCandidates {
    let run: fn() -> ReceiverCandidates = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_receiver_candidates::<P::Steps, CAPACITY>
        })
    };
    run()
}

/// Complete, observation-only domain of one original reentry query.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ReentryCostDomain {
    pub band: usize,
    pub range: (usize, usize),
    pub key: Option<(u16, u8)>,
    pub symbol: usize,
}

/// cfg-only native event. Timed original calls are distinguished from the
/// checked counting replay; no event is an input to construction or execution.
#[derive(Clone, Copy, Debug)]
pub enum ReentryFullCostEvent {
    Metadata {
        capacity: usize,
        events: usize,
        symbols: usize,
    },
    Symbol {
        band: usize,
        index: usize,
        key: (u16, u8),
        delegated: bool,
    },
    Begin {
        domain: ReentryCostDomain,
        phase: &'static str,
    },
    End {
        domain: ReentryCostDomain,
        phase: &'static str,
        result: Option<(usize, u16, u8)>,
    },
    Count {
        domain: ReentryCostDomain,
        phase: &'static str,
        name: &'static str,
        value: u64,
    },
    Path {
        domain: ReentryCostDomain,
        path: usize,
        kind: &'static str,
    },
    Selection {
        domain: ReentryCostDomain,
        path: usize,
        slot: usize,
        left: bool,
    },
    Outcome {
        domain: ReentryCostDomain,
        path: usize,
        kind: &'static str,
        result: Result<bool, (u16, u16, u16)>,
    },
}

/// Observe all sixteen unchanged full-key bands, with fresh original scratch.
/// The counted traversal is checked against the original result, path state,
/// owner/floor scratch and the complete head/origin/prefix memo arrays.
pub fn reentry_full_cost<P: Projectable>(
    _program: &P,
    observe: &mut dyn FnMut(ReentryFullCostEvent),
) -> bool {
    let run: fn(&mut dyn FnMut(ReentryFullCostEvent)) -> bool = const {
        let rows = P::Steps::SOURCE_ROW_COUNT;
        with_source_capacity!(rows, |CAPACITY| {
            super::source::profile_reentry_full_cost::<P::Steps, CAPACITY>
        })
    };
    run(observe)
}
