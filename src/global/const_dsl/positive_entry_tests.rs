//! Compare the production lowered and packed readers on every event pair.
use super::{PositiveEntryGuard, PositiveEntrySource, ScopeKind, SourceScope};
use crate::{
    Endpoint, g,
    global::compiled::{
        images::{CompiledProgramRef, ProgramImageBytes, ProgramImagePlan},
        lowering::CompiledProgramImage,
    },
};

type Loan<const ROLE: u8> = g::Msg<90, Endpoint<'static, ROLE>>;
type Return<const ROLE: u8> = g::Msg<91, Endpoint<'static, ROLE>>;
type Request = g::Msg<1, u32>;
type Work = g::Msg<2, u32>;
type Reply = g::Msg<3, u32>;
type Initial =
    g::Seq<g::Send<0, 2, Loan<4>>, g::Seq<g::Send<0, 1, Loan<5>>, g::Send<0, 1, Loan<3>>>>;
type Old = g::Seq<
    g::Send<3, 4, Request>,
    g::Seq<
        g::Send<1, 2, Loan<5>>,
        g::Seq<g::Send<4, 5, Work>, g::Seq<g::Send<2, 3, Reply>, g::Send<2, 1, Return<5>>>>,
    >,
>;
type AfterGuard = g::Seq<
    g::Send<2, 1, Return<4>>,
    g::Seq<
        g::Send<3, 4, Request>,
        g::Seq<
            g::Send<1, 2, Loan<4>>,
            g::Seq<
                g::Send<4, 5, Work>,
                g::Seq<
                    g::Send<2, 3, Reply>,
                    g::Par<
                        g::Send<2, 0, Return<4>>,
                        g::Par<g::Send<2, 0, Return<5>>, g::Send<1, 0, Return<3>>>,
                    >,
                >,
            >,
        >,
    >,
>;
type Tail = g::Seq<g::Send<1, 2, Loan<5>>, AfterGuard>;
type Positive = g::Seq<Initial, g::Seq<g::Roll<Old>, Tail>>;
type InitialChoice<const LABEL: u8> = g::Seq<
    g::Send<0, 2, g::Msg<LABEL, Endpoint<'static, 4>>>,
    g::Seq<
        g::Send<0, 1, g::Msg<LABEL, Endpoint<'static, 5>>>,
        g::Send<0, 1, g::Msg<LABEL, Endpoint<'static, 3>>>,
    >,
>;
type ChoiceBranch<const LABEL: u8> = g::Seq<InitialChoice<LABEL>, g::Seq<g::Roll<Old>, Tail>>;

fn guard(value: Option<PositiveEntryGuard>) -> Option<(u8, u8, usize)> {
    value.map(|value| (value.role, value.actor, value.departure))
}

fn scope(value: Option<SourceScope>) -> Option<(u16, u8, usize, usize, usize)> {
    value.map(|value| {
        (
            value.id.local_ordinal(),
            value.kind as u8,
            value.start,
            // A roll has no second arm. The lowered reader stores its end in
            // this unused field; the packed source stores its sentinel. Only
            // Route and Par interpret split, so compare that semantic field
            // only for these scopes. All predicate outputs are checked below.
            if matches!(value.kind, ScopeKind::Roll) {
                value.end
            } else {
                value.split
            },
            value.end,
        )
    })
}

fn all_pairs(source: &g::ProgramSourceData<128>, image: &CompiledProgramRef) -> usize {
    let actors = source
        .actors()
        .map_or(&[][..], |actors| actors.event_actors());
    let lowered = PositiveEntrySource::Lowered(source.eff_list(), actors);
    let packed = PositiveEntrySource::<0>::Compiled(image);
    assert_eq!(lowered.len(), packed.len());
    assert_eq!(lowered.markers(), packed.markers());
    for marker in 0..lowered.markers() {
        assert_eq!(scope(lowered.scope(marker)), scope(packed.scope(marker)));
    }
    let mut witnessed = 0;
    for first in (0..=lowered.len() + 1).chain([usize::MAX]) {
        assert_eq!(lowered.actors(first), packed.actors(first));
        assert_eq!(lowered.nonrepeating(first), packed.nonrepeating(first));
        assert_eq!(
            scope(lowered.linear_roll_at(first)),
            scope(packed.linear_roll_at(first))
        );
        if first < lowered.len() {
            let a = lowered.atom(first);
            let b = packed.atom(first);
            assert_eq!(
                (a.from, a.to, a.label, a.payload),
                (b.from, b.to, b.label, b.payload)
            );
        }
        for second in (0..=lowered.len() + 1).chain([usize::MAX]) {
            let conflict =
                |value: Option<(super::ScopeId, u8)>| value.map(|(scope, arm)| (scope.raw(), arm));
            assert_eq!(
                conflict(lowered.incompatible_guard_choice(first, second)),
                conflict(packed.incompatible_guard_choice(first, second)),
                "guard conflict {first}, {second}"
            );
            assert_eq!(
                lowered.compatible(first, second),
                packed.compatible(first, second)
            );
            for mandatory in [false, true] {
                assert_eq!(
                    lowered.precedes(first, second, mandatory),
                    packed.precedes(first, second, mandatory),
                    "precedes({first}, {second}, {mandatory})"
                );
            }
            let expected = guard(lowered.witness(first, second));
            assert_eq!(
                expected,
                guard(packed.witness(first, second)),
                "pair {first}, {second}"
            );
            witnessed += usize::from(expected.is_some());
        }
    }
    witnessed
}

macro_rules! image_pairs {
    ($steps:ty) => {{
        const SOURCE: g::ProgramSourceData<128> = g::ProgramSourceData::lower::<$steps>();
        const PLAN: ProgramImagePlan = ProgramImagePlan::from_source(&SOURCE);
        const SUMMARY: CompiledProgramImage = CompiledProgramImage::scan_const(SOURCE.eff_list());
        static BYTES: ProgramImageBytes<4096> =
            ProgramImageBytes::from_source_if_fits(&SOURCE, PLAN.columns())
                .expect("test image fits");
        let image = BYTES.compiled_ref(&SUMMARY, PLAN.columns());
        all_pairs(&SOURCE, &image)
    }};
}

#[test]
fn a_source_without_scopes_preserves_vacuous_and_out_of_range_queries() {
    type Steps = g::Seq<g::Send<0, 1, Request>, g::Send<1, 0, Reply>>;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn a_real_positive_entry_has_identical_lowered_and_packed_witnesses() {
    assert_eq!(image_pairs!(Positive), 1);
}

#[test]
fn positive_entry_three_real_initial_arms_have_identical_source_witnesses() {
    type Steps = g::Route<ChoiceBranch<180>, g::Route<ChoiceBranch<181>, ChoiceBranch<182>>>;
    assert_eq!(image_pairs!(Steps), 3);
}

#[test]
fn positive_entry_repeating_initial_choice_is_not_a_permanent_conflict() {
    type Steps = g::Roll<g::Route<ChoiceBranch<180>, ChoiceBranch<181>>>;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn a_real_guard_used_locally_needs_no_artificial_body_loan() {
    type OldLocal =
        g::Seq<g::Send<3, 4, Request>, g::Seq<g::Send<4, 5, Work>, g::Send<2, 3, Reply>>>;
    type Steps = g::Seq<Initial, g::Seq<g::Roll<OldLocal>, Tail>>;
    assert_eq!(image_pairs!(Steps), 1);
}

#[test]
fn an_outer_independent_parallel_branch_does_not_change_the_source_witness() {
    type Steps = g::Par<Positive, g::Seq<g::Send<8, 9, Work>, g::Send<9, 8, Reply>>>;
    assert_eq!(image_pairs!(Steps), 1);
}

#[test]
fn a_guard_and_later_request_in_one_selected_arm_share_the_same_mandatory_relation() {
    type Choice =
        g::Route<g::Seq<g::Send<3, 2, g::Msg<10, u32>>, Tail>, g::Send<3, 2, g::Msg<11, u32>>>;
    type Steps = g::Seq<Initial, g::Seq<g::Roll<Old>, Choice>>;
    assert_eq!(image_pairs!(Steps), 1);
}

#[test]
fn two_optional_guard_occurrences_do_not_become_one_mandatory_guard_when_packed() {
    type Choice = g::Route<
        g::Seq<g::Send<3, 2, g::Msg<10, u32>>, g::Send<1, 2, Loan<5>>>,
        g::Seq<g::Send<3, 2, g::Msg<11, u32>>, g::Send<1, 2, Loan<5>>>,
    >;
    type Steps = g::Seq<Initial, g::Seq<g::Roll<Old>, g::Seq<Choice, AfterGuard>>>;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn a_nested_repeat_does_not_gain_a_linear_entry_witness_when_packed() {
    type Steps = g::Seq<Initial, g::Seq<g::Roll<g::Roll<Old>>, Tail>>;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn scope_markers_without_actual_owned_resources_never_supply_an_entry_guard() {
    type A = g::Send<0, 1, Request>;
    type B = g::Send<1, 0, Reply>;
    type Steps = g::Seq<
        g::Roll<g::Route<g::Seq<A, g::Par<B, g::Send<2, 3, Work>>>, g::Seq<A, B>>>,
        g::Route<g::Seq<A, B>, g::Send<0, 2, Work>>,
    >;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn two_body_round_trips_are_outside_the_single_round_trip_certificate() {
    type Additional = g::Seq<
        g::Send<1, 2, Loan<5>>,
        g::Seq<g::Send<4, 5, g::Msg<12, u32>>, g::Send<2, 1, Return<5>>>,
    >;
    type Steps = g::Seq<Initial, g::Seq<g::Roll<g::Seq<Old, Additional>>, Tail>>;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn a_different_carrier_view_at_the_same_actor_is_not_the_same_round_trip() {
    type DifferentCarrier = g::Seq<g::Send<1, 6, Loan<5>>, AfterGuard>;
    type Steps =
        g::Seq<g::Send<0, 2, Loan<6>>, g::Seq<Initial, g::Seq<g::Roll<Old>, DifferentCarrier>>>;
    assert_eq!(image_pairs!(Steps), 0);
}

#[test]
fn optional_initial_receipts_are_outside_the_complete_receive_barrier_certificate() {
    type Incoming =
        g::Route<g::Send<0, 1, Loan<5>>, g::Send<0, 1, g::Msg<93, Endpoint<'static, 5>>>>;
    type Start = g::Seq<g::Send<0, 2, Loan<4>>, g::Seq<Incoming, g::Send<0, 1, Loan<3>>>>;
    type Steps = g::Seq<Start, g::Seq<g::Roll<Old>, Tail>>;
    assert_eq!(image_pairs!(Steps), 0);
}
