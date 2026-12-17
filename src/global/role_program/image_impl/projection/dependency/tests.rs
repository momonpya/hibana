use super::super::{dependency_conflict_for_scope, parallel_exit_for_enter};
use super::*;
use crate::global::const_dsl::parallel_arm_ranges_from_enter;
use crate::global::typestate::LocalConflict;
use crate::{
    g::{Msg, Par, ProgramSourceData, Roll, Route, Send, Seq},
    global::const_dsl::EffList,
};

type OtherArm = Seq<Send<0, 1, Msg<237, u8>>, Send<1, 0, Msg<238, u8>>>;
type ParallelArm = Roll<Par<Send<0, 1, Msg<235, u8>>, Send<0, 1, Msg<236, u8>>>>;
type ReentrantRoute = Roll<Route<OtherArm, ParallelArm>>;

#[test]
fn source_marker_slots_keep_sparse_scope_kinds_distinct() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};
    use crate::global::const_dsl::{ReentryMark, ScopeId};
    let last = ScopeId::LOCAL_CAPACITY - 1;
    let mut checked = 0;
    for (route_id, parallel_id) in [(0, 1), (last - 1, last), (last, last)] {
        let mut source = EffList::<12>::new_partitioned(5, 7, 0);
        for (label, lane) in [0, 1, 2, 1, 0].into_iter().enumerate() {
            source.push_event_mut(EffAtom {
                from: 0,
                to: 1,
                label: label as u8,
                lane,
                payload: EventPayload::Wire(1),
                origin: EventOrigin::User,
            });
        }
        let route = ScopeId::route(route_id);
        source.push_route_scope_mut(route, 1, 3, 4, ReentryMark::SinglePass);
        source.push_parallel_scope_mut(ScopeId::parallel(parallel_id), 1, 2, 3);
        if route_id == parallel_id {
            // Equal ranges need distinct preorder ordinals even across kinds.
            // The former event-row scan rejected this source too.
            let reference = std::panic::catch_unwind(|| super::super::scope_at(&source, 1));
            let cached = std::panic::catch_unwind(|| ScopeFacts::new(&source));
            assert!(reference.is_err());
            assert!(cached.is_err());
            continue;
        }
        let scopes = ScopeFacts::new(&source);
        for role in [0, 1] {
            let role_rows = crate::global::role_program::RoleLocalRows::new(&source, role);
            let mut cursor =
                DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&role_rows));
            let dependencies: [_; 5] =
                core::array::from_fn(|event| cursor.next(event, source.atom_at(event).lane, event));
            // Source: prefix; choice { par(left, right), other }; continuation.
            // Compare allowed operations at every legal cut. Guard encodings
            // may differ while imposing the same order on the selected branch.
            for selected in 0..2 {
                let active = [true, selected == 0, selected == 0, selected == 1, true];
                for mask in 0u8..32 {
                    let done = |event: usize| mask & (1u8 << event) != 0;
                    let body_done = if selected == 0 {
                        done(1) && done(2)
                    } else {
                        done(3)
                    };
                    let started =
                        (selected == 0 && (done(1) || done(2))) || (selected == 1 && done(3));
                    if (started && !done(0)) || (done(4) && !body_done) {
                        continue;
                    }
                    for event in 0..5 {
                        if !active[event] || done(event) {
                            continue;
                        }
                        let expected = match event {
                            0 => true,
                            1..=3 => done(0),
                            4 => body_done,
                            _ => unreachable!(),
                        };
                        let actual =
                            dependencies[event]
                                .to_dependency(5)
                                .is_none_or(|dependency| {
                                    assert!(
                                        dependency.start() <= dependency.end()
                                            && dependency.end() <= 5
                                    );
                                    let applies = match dependency.conflict() {
                                        LocalConflict::Unconditional => true,
                                        LocalConflict::SharedRoute => false,
                                        LocalConflict::RouteArm { scope, arm } => {
                                            assert_eq!(scope, route);
                                            arm == selected
                                        }
                                    };
                                    !applies
                                        || (dependency.start()..dependency.end())
                                            .all(|prior| !active[prior] || done(prior))
                                });
                        assert_eq!(
                            actual, expected,
                            "route={route_id}, par={parallel_id}, role={role}, choice={selected}, mask={mask}, event={event}"
                        );
                        checked += 1;
                    }
                }
            }
        }
    }
    assert_eq!(checked, 192);
}

const fn reference_lane_present<const E: usize>(
    eff_list: &EffList<E>,
    role: u8,
    start_eff: usize,
    end_eff: usize,
    lane: u8,
) -> bool {
    let mut eff_idx = start_eff;
    while eff_idx < end_eff {
        let atom = eff_list.atom_at(eff_idx);
        if (atom.from == role || atom.to == role) && atom.lane == lane {
            return true;
        }
        eff_idx += 1;
    }
    false
}

const fn separates_parallel_siblings<const E: usize>(
    source: &EffList<E>,
    join_index: usize,
    current_eff: usize,
) -> bool {
    let markers = source.scope_markers();
    let join = markers.at(join_index);
    let stop = parallel_exit_for_enter(markers, join_index);
    let mut index = 0;
    while index < markers.len() {
        let marker = markers.at(index);
        if marker.event.is_primary_enter()
            && matches!(marker.scope_id.kind(), Some(ScopeKind::Parallel))
        {
            let Some((start, split, _, end)) = parallel_arm_ranges_from_enter(markers, index)
            else {
                crate::invariant()
            };
            if start <= join.offset() && stop <= split && split <= current_eff && current_eff < end
            {
                return true;
            }
        }
        index += 1;
    }
    false
}

fn reference_dependency<const E: usize>(
    eff_list: &EffList<E>,
    role: u8,
    current_eff: usize,
    current_lane: u8,
    target: usize,
) -> PackedLocalDependency {
    let markers = eff_list.scope_markers();
    let has_route = scope_markers_contain_kind(markers, ScopeKind::Route);
    let mut dependency = PackedLocalDependency::none();
    let mut marker_idx = 0usize;
    while marker_idx < markers.len() {
        let marker = markers.at(marker_idx);
        if marker.event.is_primary_enter()
            && matches!(marker.scope_id.kind(), Some(ScopeKind::Parallel))
        {
            let exit_eff = parallel_exit_for_enter(markers, marker_idx);
            if marker.offset() <= current_eff && current_eff < exit_eff {
                let mut floor = 0;
                for parent_index in 0..marker_idx {
                    let parent = markers.at(parent_index);
                    if parent.event.is_primary_enter()
                        && matches!(parent.scope_id.kind(), Some(ScopeKind::Parallel))
                    {
                        let (start, split, _, end) =
                            parallel_arm_ranges_from_enter(markers, parent_index).unwrap();
                        let arm_start = if start <= marker.offset() && exit_eff <= split {
                            Some(start)
                        } else if split <= marker.offset() && exit_eff <= end {
                            Some(split)
                        } else {
                            None
                        };
                        if let Some(start) = arm_start {
                            floor = floor.max(start);
                        }
                    }
                }
                let input = local_step_range_for_eff_range(
                    eff_list,
                    floor,
                    marker.offset(),
                    LocalRows::Role(&crate::global::role_program::RoleLocalRows::new(
                        eff_list, role,
                    )),
                );
                if !input.is_absent_or_zero_len()
                    && (dependency.is_none() || input.end() > dependency.end() as usize)
                {
                    dependency = PackedLocalDependency::from_dependency(
                        LocalDependency::with_conflict_range(
                            marker.scope_id,
                            dependency_conflict_for_scope(markers, eff_list.len(), marker.scope_id),
                            input.start(),
                            input.end(),
                        ),
                    );
                }
            }
            let row = local_step_range_for_eff_range(
                eff_list,
                marker.offset(),
                exit_eff,
                LocalRows::Role(&crate::global::role_program::RoleLocalRows::new(
                    eff_list, role,
                )),
            );
            let end = row.end();
            if row.start() < end && target >= end {
                let independent = separates_parallel_siblings(eff_list, marker_idx, current_eff);
                let applies =
                    reference_lane_present(eff_list, role, marker.offset(), exit_eff, current_lane)
                        || !independent;
                if applies && (dependency.is_none() || end > dependency.end() as usize) {
                    let conflict = if has_route {
                        dependency_conflict_for_scope(markers, eff_list.len(), marker.scope_id)
                    } else {
                        LocalConflict::Unconditional
                    };
                    dependency = PackedLocalDependency::from_dependency(
                        LocalDependency::with_conflict_range(
                            marker.scope_id,
                            conflict,
                            row.start(),
                            end,
                        ),
                    );
                }
            }
        }
        marker_idx += 1;
    }
    dependency
}

#[test]
fn sequential_prefix_is_retained_at_nested_forks_without_sibling_edges() {
    type Pair = Par<Send<0, 1, Msg<11, u32>>, Send<0, 1, Msg<20, u32>>>;
    type Body = Seq<Send<0, 1, Msg<10, u32>>, Par<Seq<Send<0, 1, Msg<12, u32>>, Pair>, Pair>>;
    let source = ProgramSourceData::<64>::lower::<Body>();
    for role in 0..=1 {
        assert_cursor_matches_reference(source.eff_list(), role);
    }
}

fn assert_cursor_matches_reference<const E: usize>(eff_list: &EffList<E>, role: u8) {
    let scopes = ScopeFacts::new(eff_list);
    let role_rows = crate::global::role_program::RoleLocalRows::new(eff_list, role);
    let mut cursor =
        DependencyCursor::new_verifying(eff_list, &scopes, LocalRows::Role(&role_rows));
    let mut local_step = 0usize;
    let mut eff_idx = 0usize;
    while eff_idx < eff_list.len() {
        let atom = eff_list.atom_at(eff_idx);
        if atom.from == role || atom.to == role {
            assert_eq!(
                cursor.next(eff_idx, atom.lane, local_step),
                reference_dependency(eff_list, role, eff_idx, atom.lane, local_step),
                "dependency cursor diverged at role {role} event {eff_idx} local step {local_step}",
            );
            local_step += 1;
        }
        eff_idx += 1;
    }
}

#[test]
fn reentrant_route_parallel_dependencies_preserve_source_order_in_each_alternative() {
    use crate::g::ProgramShape;
    let source = ProgramSourceData::<32>::lower::<ReentrantRoute>();
    let effects = source.eff_list();
    let markers = effects.scope_markers();
    let enter = (0..markers.len())
        .find(|&index| {
            markers.at(index).event.is_primary_enter()
                && matches!(markers.at(index).scope_id.kind(), Some(ScopeKind::Route))
        })
        .unwrap();
    let scope = markers.at(enter).scope_id;
    let [(start, split), (_, end)] = route_arm_ranges_from_first_enter(markers, enter);
    for role in 0..=1 {
        let scopes = ScopeFacts::new(effects);
        let rows: std::vec::Vec<_> = (0..effects.len())
            .filter(|&event| {
                let atom = effects.atom_at(event);
                atom.from == role || atom.to == role
            })
            .collect();
        let role_rows = crate::global::role_program::RoleLocalRows::new(effects, role);
        let mut cursor =
            DependencyCursor::new_verifying(effects, &scopes, LocalRows::Role(&role_rows));
        for (target, &event) in rows.iter().enumerate() {
            let lane = effects.atom_at(event).lane;
            let actual = cursor.next(event, lane, target).to_dependency(rows.len());
            let reference =
                reference_dependency(effects, role, event, lane, target).to_dependency(rows.len());
            for (arm, (low, high)) in [(0, (start, split)), (1, (split, end))] {
                if !(low..high).contains(&event) {
                    continue;
                }
                let predecessors = |dependency: Option<LocalDependency>| {
                    rows[..target]
                        .iter()
                        .enumerate()
                        .filter_map(|(row, &before)| {
                            if !(low..high).contains(&before) {
                                return None;
                            }
                            let depends = dependency.is_some_and(|dependency| {
                                let enabled = match dependency.conflict() {
                                    LocalConflict::Unconditional => true,
                                    LocalConflict::SharedRoute => false,
                                    LocalConflict::RouteArm {
                                        scope: selected,
                                        arm: chosen,
                                    } => {
                                        assert_eq!(selected, scope);
                                        chosen == arm
                                    }
                                };
                                enabled && dependency.start() <= row && row < dependency.end()
                            });
                            (effects.atom_at(before).lane == lane || depends).then_some(before)
                        })
                        .collect::<std::vec::Vec<_>>()
                };
                let expected: std::vec::Vec<_> = rows[..target]
                    .iter()
                    .copied()
                    .filter(|&before| {
                        (low..high).contains(&before)
                            && ReentrantRoute::SOURCE_NODE.before(before, event)
                    })
                    .collect();
                // An inactive branch's rows may be omitted or retained behind
                // a guard. Compare their selected predecessors, not encodings.
                assert_eq!(predecessors(actual), expected);
                assert_eq!(predecessors(reference), expected);
            }
        }
    }
}

#[test]
fn joins_at_parallel_splits_do_not_contaminate_new_sibling_inputs() {
    type Pair = Par<Send<0, 1, Msg<1, ()>>, Send<0, 2, Msg<2, ()>>>;
    type Tree = Par<Par<Pair, Pair>, Par<Pair, Pair>>;
    let source = ProgramSourceData::<64>::lower::<Tree>();
    for role in 0..=2 {
        assert_cursor_matches_reference(source.eff_list(), role);
    }
}

#[test]
fn composition_lane_summaries_match_scans_with_empty_arms_and_word_boundaries() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};
    use crate::global::const_dsl::ReentryMark;
    let mut walks = 0;
    for lanes in [[0, 1, 63, 64, 127, 255], [255, 0, 255, 0, 128, 128], [0; 6]] {
        for membership in 0u8..64 {
            let mut source = EffList::<13>::new_partitioned(6, 7, 0);
            for (event, lane) in lanes.into_iter().enumerate() {
                source.push_event_mut(EffAtom {
                    from: if membership & (1 << event) != 0 { 0 } else { 2 },
                    to: 3,
                    label: event as u8,
                    lane,
                    payload: EventPayload::Wire(0),
                    origin: EventOrigin::User,
                });
            }
            source.push_parallel_scope_mut(ScopeId::parallel(0), 1, 4, 5);
            source.push_route_scope_mut(ScopeId::route(1), 1, 2, 4, ReentryMark::SinglePass);
            let scopes = ScopeFacts::new(&source);
            for role in [0, 2, 3] {
                let role_rows = crate::global::role_program::RoleLocalRows::new(&source, role);
                let rows = LocalRows::Role(&role_rows);
                let mut cursor = DependencyCursor::new_verifying(&source, &scopes, rows);
                let mut step = 0;
                for event in 0..source.len() {
                    for _ in 0..rows.count(&source, event) {
                        // The repository-only join checker compares every updated
                        // candidate lane with the independent original source scan.
                        let _ = cursor.next(event, source.atom_at(event).lane, step);
                        step += 1;
                    }
                }
                walks += 1;
            }
        }
    }
    assert_eq!(walks, 576);
}
// Append to global/role_program/image_impl/projection/dependency/tests.rs.
// These exercise the complete cursor, including lane-summary propagation;
// they do not call or duplicate the repair condition itself.

#[test]
fn locally_empty_join_retains_its_adjacent_source_prefix() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};
    use crate::global::const_dsl::ReentryMark;

    // prefix; par(route(work; reply, skip), independent); continuation.
    // Actor1 has four rows. The skipped arm and independent peer contain
    // no actor1 row, so the middle can be locally empty on a valid path.
    let mut source = EffList::<13>::new_partitioned(6, 7, 0);
    for (event, (from, to, lane)) in [
        (0, 1, 1),
        (2, 1, 0),
        (1, 2, 0),
        (2, 3, 0),
        (2, 4, 1),
        (2, 1, 0),
    ]
    .into_iter()
    .enumerate()
    {
        source.push_event_mut(EffAtom {
            from,
            to,
            label: event as u8,
            lane,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
        });
    }
    source.push_parallel_scope_mut(ScopeId::parallel(0), 1, 4, 5);
    source.push_route_scope_mut(ScopeId::route(1), 1, 3, 4, ReentryMark::SinglePass);
    let scopes = ScopeFacts::new(&source);
    let rows = crate::global::role_program::RoleLocalRows::new(&source, 1);
    let mut cursor = DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&rows));
    let mut last = PackedLocalDependency::none();
    for (row, event) in [0, 1, 2, 5].into_iter().enumerate() {
        last = cursor.next(event, source.atom_at(event).lane, row);
    }
    let dependency = last
        .to_dependency(4)
        .expect("continuation must retain its prefix");
    assert_eq!((dependency.start(), dependency.end()), (0, 3));
    assert!(matches!(
        dependency.conflict(),
        LocalConflict::Unconditional
    ));

    // Check all completion cuts on both selected alternatives. In particular,
    // the skip alternative cannot admit continuation while row0 is incomplete.
    for work_selected in [false, true] {
        let active = [true, work_selected, work_selected, true];
        for mask in 0u8..16 {
            let done = |row: usize| mask & (1 << row) != 0;
            let admitted =
                (dependency.start()..dependency.end()).all(|row| !active[row] || done(row));
            let source_requires = done(0) && (!work_selected || (done(1) && done(2)));
            assert_eq!(
                admitted, source_requires,
                "selected={work_selected}, mask={mask}"
            );
        }
    }
}

#[test]
fn inherited_join_prefix_never_absorbs_a_prior_parallel_sibling() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};

    // prefix; par(independent, seq(par(left, right), continuation)).
    // The outer input belongs to a different marker, and a sibling row lies
    // between that prefix and the nested join. It must remain independent.
    let mut source = EffList::<11>::new_partitioned(5, 6, 0);
    for (event, lane) in [3, 2, 0, 1, 0].into_iter().enumerate() {
        source.push_event_mut(EffAtom {
            from: [0, 2, 3, 4, 5][event],
            to: 1,
            label: event as u8,
            lane,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
        });
    }
    source.push_parallel_scope_mut(ScopeId::parallel(0), 1, 2, 5);
    source.push_parallel_scope_mut(ScopeId::parallel(1), 2, 3, 4);
    let scopes = ScopeFacts::new(&source);
    let rows = crate::global::role_program::RoleLocalRows::new(&source, 1);
    let mut cursor = DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&rows));
    let mut last = PackedLocalDependency::none();
    for event in 0..5 {
        last = cursor.next(event, source.atom_at(event).lane, event);
    }
    let dependency = last.to_dependency(5).unwrap();
    assert_eq!((dependency.start(), dependency.end()), (2, 4));
    // This is a valid cut: prefix and both inner rows are complete while the
    // outer left sibling is still pending. The right continuation is enabled.
    let done = [true, false, true, true, false];
    assert!((dependency.start()..dependency.end()).all(|row| done[row]));
}

#[test]
fn adjacent_unconditional_outer_prefix_preserves_source_admission() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};

    // prefix; par(seq(par(left, right), continuation), independent).
    // The adjacent inherited prefix belongs to the outer marker. Both guards
    // are unconditional, so adding this already mandatory prefix must leave
    // admission at source-closed cuts unchanged and keep the sibling free.
    let mut source = EffList::<11>::new_partitioned(5, 6, 0);
    for (event, lane) in [3, 0, 1, 0, 2].into_iter().enumerate() {
        source.push_event_mut(EffAtom {
            from: [0, 3, 4, 5, 2][event],
            to: 1,
            label: event as u8,
            lane,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
        });
    }
    source.push_parallel_scope_mut(ScopeId::parallel(0), 1, 4, 5);
    source.push_parallel_scope_mut(ScopeId::parallel(1), 1, 2, 3);
    let scopes = ScopeFacts::new(&source);
    let rows = crate::global::role_program::RoleLocalRows::new(&source, 1);
    let mut cursor = DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&rows));
    let mut continuation = PackedLocalDependency::none();
    for event in 0..4 {
        continuation = cursor.next(event, source.atom_at(event).lane, event);
    }
    let dependency = continuation.to_dependency(5).unwrap();
    // The join retains its input, but the unchanged candidate ranking can
    // still choose the outer marker's [1,3) at the next cross-lane step.
    // Both inner rows require the prefix, so compare admission at every
    // source-closed cut rather than require one packed representation.
    assert!(matches!(
        dependency.conflict(),
        LocalConflict::Unconditional
    ));
    for mask in 0u8..32 {
        let done = |row: usize| mask & (1 << row) != 0;
        // Every inner/sibling operation follows the source prefix. The
        // continuation itself follows both inner operations.
        if ((done(1) || done(2) || done(4)) && !done(0)) || (done(3) && !(done(1) && done(2))) {
            continue;
        }
        let admitted = (dependency.start()..dependency.end()).all(done);
        assert_eq!(admitted, done(1) && done(2), "mask={mask}");
    }
    let sibling = cursor
        .next(4, source.atom_at(4).lane, 4)
        .to_dependency(5)
        .unwrap();
    assert_eq!((sibling.start(), sibling.end()), (0, 1));
}

#[test]
fn equal_conditional_guards_on_different_markers_keep_the_original_join() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};
    use crate::global::const_dsl::ReentryMark;

    // route(prefix; par(seq(par(left, right), continuation), independent), skip).
    // The inherited and nested candidates have the same conditional guard,
    // but different markers. The new rule must not alias conditional scopes.
    let mut source = EffList::<16>::new_partitioned(6, 10, 0);
    for (event, (from, to, lane)) in [
        (0, 1, 3),
        (3, 1, 0),
        (4, 1, 1),
        (5, 1, 0),
        (2, 1, 2),
        (0, 6, 3),
    ]
    .into_iter()
    .enumerate()
    {
        source.push_event_mut(EffAtom {
            from,
            to,
            label: event as u8,
            lane,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
        });
    }
    let route = ScopeId::route(0);
    source.push_route_scope_mut(route, 0, 5, 6, ReentryMark::SinglePass);
    source.push_parallel_scope_mut(ScopeId::parallel(1), 1, 4, 5);
    source.push_parallel_scope_mut(ScopeId::parallel(2), 1, 2, 3);
    let scopes = ScopeFacts::new(&source);
    let rows = crate::global::role_program::RoleLocalRows::new(&source, 1);
    let mut cursor = DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&rows));
    let mut continuation = PackedLocalDependency::none();
    for event in 0..4 {
        continuation = cursor.next(event, source.atom_at(event).lane, event);
    }
    let dependency = continuation.to_dependency(5).unwrap();
    assert_eq!((dependency.start(), dependency.end()), (1, 3));
    assert_eq!(
        dependency.conflict(),
        LocalConflict::RouteArm {
            scope: route,
            arm: 0
        }
    );
    let sibling = cursor
        .next(4, source.atom_at(4).lane, 4)
        .to_dependency(5)
        .unwrap();
    assert_eq!((sibling.start(), sibling.end()), (0, 1));
    assert_eq!(
        sibling.conflict(),
        LocalConflict::RouteArm {
            scope: route,
            arm: 0
        }
    );
}

#[test]
fn guarded_join_retains_unconditional_input_under_the_same_selected_arm() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};
    use crate::global::const_dsl::ReentryMark;

    // prefix;
    // par(route(seq(route(work; reply, local_skip), target), outer_skip), sibling);
    // exterior.
    // Both skips have no actor1 row. The inner joined candidate is guarded by
    // the existing outer arm but inherits an unconditional prefix. There is
    // no selected intermediate actor1 row to carry that prefix transitively.
    let mut source = EffList::<19>::new_partitioned(8, 11, 0);
    for (event, (from, to, lane)) in [
        (0, 1, 3),
        (2, 1, 0),
        (1, 2, 0),
        (2, 3, 0),
        (2, 1, 0),
        (2, 4, 0),
        (5, 1, 2),
        (6, 1, 1),
    ]
    .into_iter()
    .enumerate()
    {
        source.push_event_mut(EffAtom {
            from,
            to,
            label: event as u8,
            lane,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
        });
    }
    let outer = ScopeId::route(1);
    source.push_parallel_scope_mut(ScopeId::parallel(0), 1, 6, 7);
    source.push_route_scope_mut(outer, 1, 5, 6, ReentryMark::SinglePass);
    source.push_route_scope_mut(ScopeId::route(2), 1, 3, 4, ReentryMark::SinglePass);
    let scopes = ScopeFacts::new(&source);
    let rows = crate::global::role_program::RoleLocalRows::new(&source, 1);
    let mut cursor = DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&rows));
    let mut dependencies = [PackedLocalDependency::none(); 6];
    for (row, event) in [0, 1, 2, 4, 6, 7].into_iter().enumerate() {
        dependencies[row] = cursor.next(event, source.atom_at(event).lane, row);
    }
    let target = dependencies[3].to_dependency(6).unwrap();
    assert_eq!((target.start(), target.end()), (0, 3));
    assert_eq!(
        target.conflict(),
        LocalConflict::RouteArm {
            scope: outer,
            arm: 0
        }
    );
    let sibling = dependencies[4].to_dependency(6).unwrap();
    assert_eq!((sibling.start(), sibling.end()), (0, 1));
    assert_eq!(sibling.conflict(), LocalConflict::Unconditional);
    let exterior = dependencies[5].to_dependency(6).unwrap();
    assert_eq!(exterior.conflict(), LocalConflict::Unconditional);

    // This checks the candidate obligations, not route resolution itself.
    // An unresolved or unselected outer arm imposes no guarded obligation;
    // the saved sibling/exterior prefix remains unconditional independently.
    let mut checked = 0;
    for selected_outer in [None, Some(0u8), Some(1)] {
        for selected_inner in [None, Some(0u8), Some(1)] {
            let outer_active = selected_outer == Some(0);
            let work_active = outer_active && selected_inner == Some(0);
            let active = [true, work_active, work_active, outer_active, true, true];
            for mask in 0u8..64 {
                let done = |row: usize| mask & (1 << row) != 0;
                let target_satisfied = !outer_active
                    || (target.start()..target.end()).all(|row| !active[row] || done(row));
                assert_eq!(
                    target_satisfied,
                    !outer_active || (done(0) && (!work_active || (done(1) && done(2))))
                );
                let sibling_satisfied = (sibling.start()..sibling.end()).all(done);
                assert_eq!(sibling_satisfied, done(0));
                let exterior_satisfied =
                    (exterior.start()..exterior.end()).all(|row| !active[row] || done(row));
                assert_eq!(
                    exterior_satisfied,
                    done(0)
                        && done(4)
                        && (!outer_active || done(3))
                        && (!work_active || (done(1) && done(2)))
                );
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 576);
}

#[test]
fn guarded_join_does_not_bridge_an_independent_sibling_gap() {
    use crate::eff::{EffAtom, EventOrigin, EventPayload};
    use crate::global::const_dsl::ReentryMark;

    // prefix; par(sibling, route(seq(par(left, right), target), skip)).
    // The saved prefix is unconditional and the inner join is guarded, but
    // the independently unfinished sibling lies between their local ranges.
    let mut source = EffList::<16>::new_partitioned(6, 10, 0);
    for (event, (from, to, lane)) in [
        (0, 1, 3),
        (2, 1, 2),
        (3, 1, 0),
        (4, 1, 1),
        (5, 1, 0),
        (5, 6, 0),
    ]
    .into_iter()
    .enumerate()
    {
        source.push_event_mut(EffAtom {
            from,
            to,
            label: event as u8,
            lane,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
        });
    }
    let route = ScopeId::route(1);
    source.push_parallel_scope_mut(ScopeId::parallel(0), 1, 2, 6);
    source.push_route_scope_mut(route, 2, 5, 6, ReentryMark::SinglePass);
    source.push_parallel_scope_mut(ScopeId::parallel(2), 2, 3, 4);
    let scopes = ScopeFacts::new(&source);
    assert_eq!(
        scopes.conflict(ScopeId::parallel(2)),
        LocalConflict::RouteArm {
            scope: route,
            arm: 0
        }
    );
    let rows = crate::global::role_program::RoleLocalRows::new(&source, 1);
    let mut cursor = DependencyCursor::new_verifying(&source, &scopes, LocalRows::Role(&rows));
    let mut last = PackedLocalDependency::none();
    for event in 0..5 {
        last = cursor.next(event, source.atom_at(event).lane, event);
    }
    let target = last.to_dependency(5).unwrap();
    assert_eq!((target.start(), target.end()), (2, 4));
    // Crossing from the right lane restores the enclosing input context.
    // The unchanged end/marker ranking chooses that unconditional [2,4)
    // candidate over the inner guarded [2,4), without including the gap.
    assert_eq!(target.conflict(), LocalConflict::Unconditional);
    for mask in 0u8..32 {
        let done = |row: usize| mask & (1 << row) != 0;
        if ((done(1) || done(2) || done(3)) && !done(0)) || (done(4) && !(done(2) && done(3))) {
            continue;
        }
        assert_eq!((target.start()..target.end()).all(done), done(2) && done(3));
    }
    let done = [true, false, true, true, false];
    assert!((target.start()..target.end()).all(|row| done[row]));
}
