use std::{boxed::Box, vec, vec::Vec};

use crate::{
    eff::{EffAtom, EventOrigin, EventPayload},
    global::{
        compiled::{
            images::{CompiledProgramRef, ProgramImageBytes, ProgramImagePlan, SourceOrderIndex},
            lowering::CompiledProgramImage,
        },
        const_dsl::{EffList, PositiveEntrySource, ReentryMark, ScopeId, ScopeKind},
    },
};

#[derive(Clone, Debug)]
enum Tree {
    Send,
    Seq(Box<Self>, Box<Self>),
    Par(Box<Self>, Box<Self>),
    Route(Box<Self>, Box<Self>),
    Roll(Box<Self>),
}

impl Tree {
    fn compare_head_intervals(&self, image: &CompiledProgramRef, start: usize) {
        for event in 0..self.events() {
            assert_eq!(
                image.source_event_is_head(start, start + event),
                self.first_head(event),
                "source interval head {self:?}: start={start}, event={event}"
            );
        }
        match self {
            Self::Send => (),
            Self::Roll(body) => body.compare_head_intervals(image, start),
            Self::Seq(left, right) | Self::Par(left, right) | Self::Route(left, right) => {
                left.compare_head_intervals(image, start);
                right.compare_head_intervals(image, start + left.events());
            }
        }
    }

    fn route_paths(
        &self,
        ordinal: u16,
        path: &mut Vec<(ScopeId, u8)>,
        routes: &mut Vec<(ScopeId, Vec<(ScopeId, u8)>)>,
    ) {
        match self {
            Self::Send => (),
            Self::Roll(body) => body.route_paths(ordinal + 1, path, routes),
            Self::Seq(a, b) | Self::Par(a, b) => {
                let first = ordinal + u16::from(matches!(self, Self::Par(..)));
                a.route_paths(first, path, routes);
                b.route_paths(first + a.scopes(), path, routes);
            }
            Self::Route(a, b) => {
                let scope = ScopeId::route(ordinal);
                routes.push((scope, path.clone()));
                path.push((scope, 0));
                a.route_paths(ordinal + 1, path, routes);
                path.pop();
                path.push((scope, 1));
                b.route_paths(ordinal + 1 + a.scopes(), path, routes);
                path.pop();
            }
        }
    }

    fn scopes(&self) -> u16 {
        match self {
            Self::Send => 0,
            Self::Seq(a, b) => a.scopes() + b.scopes(),
            Self::Par(a, b) | Self::Route(a, b) => 1 + a.scopes() + b.scopes(),
            Self::Roll(a) => 1 + a.scopes(),
        }
    }

    // Derive membership directly from the grammar, without image ranges or
    // parent links. Results use the same source-preorder identifiers as emit.
    fn rolls_at(&self, event: usize, ordinal: u16) -> Vec<ScopeId> {
        if event >= self.events() {
            return vec![];
        }
        match self {
            Self::Send => vec![],
            Self::Roll(body) => {
                let mut found = body.rolls_at(event, ordinal + 1);
                found.push(ScopeId::roll_scope(ordinal));
                found
            }
            Self::Seq(a, b) | Self::Par(a, b) | Self::Route(a, b) => {
                let first = ordinal + u16::from(!matches!(self, Self::Seq(..)));
                if event < a.events() {
                    a.rolls_at(event, first)
                } else {
                    b.rolls_at(event - a.events(), first + a.scopes())
                }
            }
        }
    }

    fn events(&self) -> usize {
        match self {
            Self::Send => 1,
            Self::Seq(a, b) | Self::Par(a, b) | Self::Route(a, b) => a.events() + b.events(),
            Self::Roll(a) => a.events(),
        }
    }

    // A linear entry is the first event of an unnested Roll whose body has
    // no binary or repeated children. Derive this directly from the grammar.
    fn linear_roll_head(&self, event: usize) -> bool {
        if event >= self.events() {
            return false;
        }
        match self {
            Self::Send => false,
            Self::Roll(body) => event == 0 && body.scopes() == 0,
            Self::Seq(a, b) | Self::Par(a, b) | Self::Route(a, b) => {
                if event < a.events() {
                    a.linear_roll_head(event)
                } else {
                    b.linear_roll_head(event - a.events())
                }
            }
        }
    }

    fn unconditional_once(&self, event: usize) -> bool {
        if event >= self.events() {
            return false;
        }
        match self {
            Self::Send => true,
            Self::Roll(_) | Self::Route(_, _) => false,
            Self::Seq(a, b) | Self::Par(a, b) => {
                if event < a.events() {
                    a.unconditional_once(event)
                } else {
                    b.unconditional_once(event - a.events())
                }
            }
        }
    }

    fn markers(&self) -> usize {
        match self {
            Self::Send => 0,
            Self::Seq(a, b) => a.markers() + b.markers(),
            Self::Par(a, b) => a.markers() + b.markers() + 3,
            Self::Route(a, b) => a.markers() + b.markers() + 4,
            Self::Roll(a) => a.markers() + 2,
        }
    }

    // This comparator uses only the tree, independently of scope identifiers,
    // marker ordering, image serialization and the compiler's order index.
    fn before(&self, first: usize, second: usize) -> bool {
        if first >= second || second >= self.events() {
            return false;
        }
        match self {
            Self::Send => false,
            Self::Roll(a) => a.before(first, second),
            Self::Seq(a, b) | Self::Par(a, b) | Self::Route(a, b) => {
                let split = a.events();
                if second < split {
                    a.before(first, second)
                } else if first >= split {
                    b.before(first - split, second - split)
                } else {
                    matches!(self, Self::Seq(_, _))
                }
            }
        }
    }

    fn first_head(&self, event: usize) -> bool {
        if event >= self.events() {
            return false;
        }
        match self {
            Self::Send => event == 0,
            Self::Seq(left, _) => event < left.events() && left.first_head(event),
            Self::Par(left, right) | Self::Route(left, right) => {
                if event < left.events() {
                    left.first_head(event)
                } else {
                    right.first_head(event - left.events())
                }
            }
            Self::Roll(body) => body.first_head(event),
        }
    }

    fn separating_route(
        &self,
        first: usize,
        second: usize,
        ordinal: u16,
        start: usize,
    ) -> Option<(ScopeId, usize)> {
        if first >= second || second >= self.events() {
            return None;
        }
        match self {
            Self::Send => None,
            Self::Roll(body) => body.separating_route(first, second, ordinal + 1, start),
            Self::Seq(a, b) | Self::Par(a, b) | Self::Route(a, b) => {
                let child = ordinal + u16::from(!matches!(self, Self::Seq(..)));
                let split = a.events();
                if second < split {
                    a.separating_route(first, second, child, start)
                } else if first >= split {
                    b.separating_route(
                        first - split,
                        second - split,
                        child + a.scopes(),
                        start + split,
                    )
                } else if matches!(self, Self::Route(..)) {
                    Some((ScopeId::route(ordinal), start + split))
                } else {
                    None
                }
            }
        }
    }

    fn emit<const E: usize>(&self, source: &mut EffList<E>, next: &mut u16) {
        let kind = match self {
            Self::Send => {
                source.push_event_mut(EffAtom {
                    from: 0,
                    to: 1,
                    label: 1,
                    payload: EventPayload::Wire(0),
                    origin: EventOrigin::User,
                    lane: 0,
                });
                return;
            }
            Self::Seq(a, b) => {
                a.emit(source, next);
                b.emit(source, next);
                return;
            }
            Self::Par(..) => ScopeKind::Parallel,
            Self::Route(..) => ScopeKind::Route,
            Self::Roll(..) => ScopeKind::Roll,
        };
        let scope = ScopeId::new(kind, *next);
        *next += 1;
        let start = source.len();
        match self {
            Self::Par(a, b) | Self::Route(a, b) => {
                a.emit(source, next);
                let split = source.len();
                b.emit(source, next);
                let end = source.len();
                match self {
                    Self::Par(..) => source.push_parallel_scope_mut(scope, start, split, end),
                    Self::Route(..) => source.push_route_scope_mut(
                        scope,
                        start,
                        split,
                        end,
                        ReentryMark::SinglePass,
                    ),
                    Self::Send | Self::Seq(..) | Self::Roll(_) => unreachable!(),
                }
            }
            Self::Roll(a) => {
                a.emit(source, next);
                source.push_roll_scope_mut(scope, start, source.len());
            }
            Self::Send | Self::Seq(..) => unreachable!(),
        }
    }
}

fn compare<const E: usize, const B: usize>(tree: &Tree) {
    let events = tree.events();
    // Cache only the independent grammar oracle. Every production query below
    // still runs for every original event, pair, boundary and sampled tree.
    let order: Vec<Vec<_>> = (0..events)
        .map(|first| {
            (0..events)
                .map(|second| tree.before(first, second))
                .collect()
        })
        .collect();
    let rolls: Vec<_> = (0..events).map(|event| tree.rolls_at(event, 0)).collect();
    let before = |first: usize, second: usize| {
        order
            .get(first)
            .and_then(|row| row.get(second))
            .copied()
            .unwrap_or(false)
    };
    let mut source = EffList::<E>::new_partitioned(events, tree.markers(), 0);
    tree.emit(&mut source, &mut 0);
    let plan = ProgramImagePlan::from_program(&source);
    let summary = CompiledProgramImage::scan_const(&source);
    let bytes = Box::new(ProgramImageBytes::<B>::from_image(&source, plan.columns()));
    // SAFETY: the compiled reference and its derived index stay in this call.
    // Their backing Box remains alive until all comparisons finish, including
    // during unwinding. No reference escapes the test's temporary storage.
    let temporary = unsafe { &*core::ptr::from_ref(bytes.as_ref()) };
    let image = temporary.compiled_ref(&summary, plan.columns());
    let index = SourceOrderIndex::<E>::from_program(&image).expect("source order index");
    let mut routes = Vec::new();
    tree.route_paths(0, &mut Vec::new(), &mut routes);
    for (descendant, path) in &routes {
        for (ancestor, _) in &routes {
            let expected = path
                .iter()
                .find_map(|&(scope, arm)| scope.same(*ancestor).then_some(arm));
            assert_eq!(
                image.source_route_ancestor_arm(*descendant, *ancestor),
                expected,
                "route ancestry {tree:?}: {descendant:?} / {ancestor:?}"
            );
        }
        for absent in [
            ScopeId::none(),
            ScopeId::parallel(8191),
            ScopeId::roll_scope(8191),
            ScopeId::route(8191),
        ] {
            assert_eq!(image.source_route_ancestor_arm(*descendant, absent), None);
            assert_eq!(image.source_route_ancestor_arm(absent, *descendant), None);
        }
    }
    for marker in 0..=source.scope_markers().len() {
        assert_eq!(
            image.source_roll_at(marker),
            image.source_roll_at_scan(marker),
            "roll bounds {tree:?}: {marker}"
        );
        let with_empty = image.source_roll_at_with_empty(marker);
        assert_eq!(
            with_empty.map(|(scope, start, end, _)| (scope, start, end)),
            image.source_roll_at_scan(marker),
            "roll marker flags keep bounds {tree:?}: {marker}"
        );
        if let Some((scope, _, _, allows_empty)) = with_empty {
            assert_eq!(allows_empty, image.source_roll_allows_empty(scope));
        }
        if let Some((child, start, end)) = image.source_roll_at_scan(marker) {
            let expected: Vec<_> = rolls[start]
                .iter()
                .copied()
                .skip_while(|scope| !scope.same(child))
                .skip(1)
                .collect();
            assert_eq!(
                image.source_roll_parents(child).collect::<Vec<_>>(),
                expected,
                "roll parents {tree:?}: {child:?}",
            );
            for event in (0..=events + 1).chain([usize::MAX]) {
                let expected = (0..source.scope_markers().len()).any(|m| {
                    image.source_parallel_at(m).is_some_and(|(a, split, b)| {
                        (a <= start && end <= split && split <= event && event < b)
                            || (a <= event && event < split && split <= start && end <= b)
                    })
                });
                assert_eq!(
                    image.source_roll_has_parallel_entry(child, event),
                    expected,
                    "parallel entry {tree:?}: {child:?} / {event}"
                );
            }
        }
    }
    for invalid in [
        ScopeId::none(),
        ScopeId::parallel(8191),
        ScopeId::route(8191),
        ScopeId::roll_scope(8191),
    ] {
        assert_eq!(image.source_roll_parents(invalid).next(), None);
    }
    for event in (0..=events + 1).chain([usize::MAX]) {
        let enclosing = rolls.get(event).map(Vec::as_slice).unwrap_or_default();
        let single = match enclosing {
            [scope] => Some(*scope),
            _ => None,
        };
        assert_eq!(
            image.source_single_roll_at(event),
            single,
            "sole roll {tree:?}: {event}"
        );
        assert_eq!(
            PositiveEntrySource::<0>::Compiled(&image).has_linear_entry_head(event),
            tree.linear_roll_head(event),
            "linear roll head {tree:?}: {event}"
        );
        assert_eq!(
            image.source_unconditional_once(event),
            tree.unconditional_once(event),
            "mandatory single occurrence {tree:?}: {event}"
        );
        assert_eq!(
            image.source_roll_ancestors(event).collect::<Vec<_>>(),
            rolls.get(event).map(Vec::as_slice).unwrap_or_default(),
            "roll ancestors {tree:?}: {event}"
        );
    }
    for first in (0..=events + 1).chain([usize::MAX]) {
        for second in (0..=events + 1).chain([usize::MAX]) {
            let containing = rolls.get(first).and_then(|ancestors| {
                ancestors.iter().copied().find(|scope| {
                    first < second
                        && second <= events
                        && rolls[first..second].iter().all(|path| path.contains(scope))
                })
            });
            assert_eq!(
                image.source_roll_containing(first, second),
                containing,
                "containing roll {tree:?}: {first}..{second}"
            );
            let expected = before(first, second);
            assert_eq!(
                image
                    .source_separating_route(first, second)
                    .map(|(route, left)| (route, left.end as usize)),
                tree.separating_route(first, second, 0, 0),
                "separating route {tree:?}: {first}->{second}"
            );
            assert_eq!(
                image.source_precedes(first, second),
                expected,
                "{tree:?}: {first}->{second}"
            );
            assert_eq!(
                image.source_precedes_scan(first, second),
                expected,
                "marker oracle {tree:?}: {first}->{second}"
            );
            if first < second
                && second < events
                && let Some(cut) = image.source_predecessor_cut(first, second)
            {
                assert!(cut <= first, "cut {tree:?}: {first}->{second}");
                for omitted in cut..=first {
                    assert!(
                        !before(omitted, second),
                        "skipped interval {tree:?}: {omitted}->{second}"
                    );
                }
            }
            assert_eq!(
                index.before(first, second),
                expected,
                "{tree:?}: {first}->{second}"
            );
        }
    }
    // This is the skip rule used by the compiled same-view predecessor chain.
    // Derive its premise and conclusion from the grammar, independently of
    // image links, row order indexes and the topology emitter/validator.
    tree.compare_head_intervals(&image, 0);
    for after in 0..events {
        for skipped in 0..after {
            for before in 0..skipped {
                if order[before][after] && !order[skipped][after] {
                    assert!(
                        order[before][skipped],
                        "predecessor skip: {tree:?} {before}/{skipped}/{after}"
                    );
                }
            }
        }
    }
}

fn grammar(depth: usize) -> Vec<Tree> {
    if depth == 0 {
        return vec![Tree::Send];
    }
    let children = grammar(depth - 1);
    let mut trees = vec![Tree::Send];
    for a in &children {
        trees.push(Tree::Roll(Box::new(a.clone())));
        for b in &children {
            trees.push(Tree::Seq(Box::new(a.clone()), Box::new(b.clone())));
            trees.push(Tree::Par(Box::new(a.clone()), Box::new(b.clone())));
            trees.push(Tree::Route(Box::new(a.clone()), Box::new(b.clone())));
        }
    }
    trees
}

#[test]
fn source_order_matches_every_depth_three_scope_tree() {
    let trees = grammar(3);
    assert_eq!(trees.len(), 19765);
    for tree in &trees {
        compare::<64, 512>(tree);
    }
}

fn sampled_tree(state: &mut u64, depth: usize) -> Tree {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    if depth == 0 {
        return Tree::Send;
    }
    match (*state >> 32) % 5 {
        0 => Tree::Send,
        1 => Tree::Roll(Box::new(sampled_tree(state, depth - 1))),
        kind => {
            let a = Box::new(sampled_tree(state, depth - 1));
            let b = Box::new(sampled_tree(state, depth - 1));
            match kind {
                2 => Tree::Seq(a, b),
                3 => Tree::Par(a, b),
                4 => Tree::Route(a, b),
                _ => unreachable!(),
            }
        }
    }
}

#[test]
fn source_order_comparison_releases_its_temporary_storage() {
    let tree = Tree::Seq(
        Box::new(Tree::Par(
            Box::new(Tree::Send),
            Box::new(Tree::Roll(Box::new(Tree::Send))),
        )),
        Box::new(Tree::Route(Box::new(Tree::Send), Box::new(Tree::Send))),
    );
    compare::<32, 256>(&tree);
}

#[test]
fn source_order_matches_deep_mixed_scope_trees() {
    let mut seed = 0x686962616e61;
    for _ in 0..1000 {
        compare::<2048, 16384>(&sampled_tree(&mut seed, 8));
    }
}

#[test]
fn source_roll_marker_flags_match_scope_scan_for_nested_minima() {
    let mut source = EffList::<32>::new_partitioned(4, 6, 0);
    for _ in 0..4 {
        source.push_event_mut(EffAtom {
            from: 0,
            to: 1,
            label: 1,
            payload: EventPayload::Wire(0),
            origin: EventOrigin::User,
            lane: 0,
        });
    }
    source.push_roll_scope_with_minimum_mut(ScopeId::roll_scope(0), 0, 4, 0);
    source.push_roll_scope_with_minimum_mut(ScopeId::roll_scope(1), 0, 2, 1);
    source.push_roll_scope_with_minimum_mut(ScopeId::roll_scope(2), 2, 4, 0);
    let plan = ProgramImagePlan::from_program(&source);
    let summary = CompiledProgramImage::scan_const(&source);
    let bytes = Box::new(ProgramImageBytes::<256>::from_image(
        &source,
        plan.columns(),
    ));
    // SAFETY: the image remains inside this call while its backing Box lives.
    let temporary = unsafe { &*core::ptr::from_ref(bytes.as_ref()) };
    let image = temporary.compiled_ref(&summary, plan.columns());
    let mut observed = [None; 3];
    for marker in 0..=source.scope_markers().len() {
        if let Some((scope, start, end, allows_empty)) = image.source_roll_at_with_empty(marker) {
            assert_eq!(image.source_roll_at_scan(marker), Some((scope, start, end)));
            assert_eq!(allows_empty, image.source_roll_allows_empty(scope));
            observed[scope.local_ordinal() as usize] = Some(allows_empty);
        } else {
            assert_eq!(image.source_roll_at_scan(marker), None);
        }
    }
    assert_eq!(observed, [Some(true), Some(false), Some(true)]);
    assert!(image.source_roll_at_with_empty(usize::MAX).is_none());
}

// Literal raw-image boundaries complement the unchanged grammar populations.
// Safe Box::leak keeps each host-test image alive. Most backing arrays have
// 256 bytes; the maximum Route ordinal fixture uses 131,072 bytes.
mod raw_boundary_cases {
    use super::*;
    use crate::global::compiled::images::{
        PROGRAM_IMAGE_SCOPE_MARKER_STRIDE, ProgramImageColumns, image::columns::ProgramImageFacts,
    };

    type RawMarker = (u16, ScopeId, u8);
    const ABSENT_POINT: usize = u16::MAX as usize;
    const LINEAR_PAIRS: &[(usize, usize)] = &[(0, 1), (0, 2), (1, 2)];

    fn raw_bytes(
        events: usize,
        markers: &[RawMarker],
    ) -> (ProgramImageFacts, ProgramImageColumns, Box<[u8; 256]>) {
        assert!(events <= 3);
        let columns = ProgramImageColumns::new(events, 0, 0, markers.len());
        let mut bytes = Box::new([0; 256]);
        assert!(columns.blob_len() <= bytes.len());
        let facts = if events == 0 {
            // This raw compact-image boundary intentionally has no atoms.
            // The higher-level choreography scanner requires a nonempty
            // choreography, so use the existing raw-fixture facts directly.
            ProgramImageFacts { max_role: 0 }
        } else {
            let mut source = EffList::<3>::new_partitioned(events, 0, 0);
            for _ in 0..events {
                source.push_event_mut(EffAtom {
                    from: 0,
                    to: 1,
                    label: 1,
                    payload: EventPayload::Wire(0),
                    origin: EventOrigin::User,
                    lane: 0,
                });
            }
            let plan = ProgramImagePlan::from_program(&source);
            let summary = CompiledProgramImage::scan_const(&source);
            let flat_bytes = Box::new(ProgramImageBytes::<256>::from_image(
                &source,
                plan.columns(),
            ));
            // Keep this small host-test image alive for the entire test process.
            let flat_storage: &'static ProgramImageBytes<256> = Box::leak(flat_bytes);
            let flat = flat_storage.compiled_ref(&summary, plan.columns());
            for offset in 0..plan.columns().blob_len() {
                bytes[offset] = flat.byte_at(offset);
            }
            flat.facts
        };
        let column = columns.scope_markers_for(markers.len());
        for (row, &(point, scope, tag)) in markers.iter().enumerate() {
            let at = column.offset as usize + row * PROGRAM_IMAGE_SCOPE_MARKER_STRIDE;
            bytes[at..at + 2].copy_from_slice(&point.to_le_bytes());
            bytes[at + 2..at + 4].copy_from_slice(&scope.raw().to_le_bytes());
            bytes[at + 4] = tag;
        }
        (facts, columns, bytes)
    }

    fn with_image(events: usize, markers: &[RawMarker], check: impl FnOnce(&CompiledProgramRef)) {
        let (facts, columns, mut bytes) = raw_bytes(events, markers);
        let index = SourceOrderIndex::<8>::from_bytes(columns, markers.len(), bytes.as_slice())
            .expect("raw fixture must be accepted by the actual index builder");
        let base = columns.blob_len();
        assert!(base + index.packed_len() <= bytes.len());
        for offset in 0..index.packed_len() {
            bytes[base + offset] = index.packed_byte(offset);
        }
        // Static test storage also makes a copied image safe if a callback
        // retains it. No callback behavior is needed to justify its lifetime.
        let storage: &'static [u8; 256] = Box::leak(bytes);
        let image = CompiledProgramRef::compact(facts, columns, storage);
        assert_eq!(image.source_scope_marker_count(), markers.len());
        check(&image);
    }

    // Frozen source196 nullable_terminal_hard_edge marker walk. Its bounds
    // come from the final checked index, not source_roll_at_scan's first exit.
    // This checks the explicit truth table; it is not a copied ancestor loop
    // and is not presented as an invocation of the private Endpoint method.
    fn marker_hard_edge_reference(
        program: &CompiledProgramRef,
        before: usize,
        after: usize,
    ) -> bool {
        if !program.source_precedes(before, after) {
            return false;
        }
        for marker in 0..program.source_scope_marker_count() {
            let Some((scope, first, stop)) = program.source_roll_at(marker) else {
                continue;
            };
            if first <= before
                && before < stop
                && !(first <= after && after < stop)
                && program.source_roll_allows_empty(scope)
            {
                return false;
            }
        }
        true
    }

    fn assert_membership_and_pairs(
        image: &CompiledProgramRef,
        members: &[&[ScopeId]],
        precedes: &[(usize, usize)],
        hard_edges: &[(usize, usize)],
    ) {
        assert_eq!(image.columns.atom_count(), members.len());
        for before in (0..=members.len() + 1).chain([usize::MAX]) {
            assert_eq!(
                image.source_roll_ancestors(before).collect::<Vec<_>>(),
                members.get(before).copied().unwrap_or_default(),
                "raw fixture ancestors at {before}"
            );
            for after in (0..=members.len() + 1).chain([usize::MAX]) {
                assert_eq!(
                    image.source_precedes(before, after),
                    precedes.contains(&(before, after)),
                    "raw fixture source order {before}->{after}"
                );
                assert_eq!(
                    marker_hard_edge_reference(image, before, after),
                    hard_edges.contains(&(before, after)),
                    "raw fixture marker hard edge {before}->{after}"
                );
            }
        }
        assert_eq!(image.source_roll_at_with_empty(usize::MAX), None);
    }

    // Compare the two original nullable predicates over all selected/unknown
    // combinations. The reference deliberately retains the marker walk,
    // including duplicate keys and its original final-index arm getter.
    fn assert_route_queries(image: &CompiledProgramRef, routes: &[ScopeId]) {
        let events = (0..=image.columns.atom_count() + 1).chain([
            u16::MAX as usize - 1,
            u16::MAX as usize,
            usize::MAX,
        ]);
        for event in events {
            let reference: Vec<_> = (0..image.source_scope_marker_count())
                .filter_map(|row| {
                    let (scope, _, _) = image.source_marker_at(row)?;
                    image
                        .source_route_arm_for_event(scope, event)
                        .map(|arm| (scope, arm))
                })
                .collect();
            let indexed: Vec<_> = image.source_routes_for_event(event).collect();
            assert!(
                indexed.len() <= reference.len(),
                "route requirements did not grow at event {event}"
            );
            for state in 0..4usize.pow(routes.len() as u32) {
                let selected = |scope| {
                    let position = routes.iter().position(|candidate| *candidate == scope)?;
                    match state / 4usize.pow(position as u32) % 4 {
                        0 => None,
                        1 => Some(0),
                        2 => Some(1),
                        _ => Some(2),
                    }
                };
                let potential = |requirements: &[(ScopeId, u8)]| {
                    requirements.iter().all(|&(scope, expected)| {
                        selected(scope).is_none_or(|actual| actual == expected)
                    })
                };
                let chosen = |requirements: &[(ScopeId, u8)]| {
                    requirements
                        .iter()
                        .all(|&(scope, expected)| selected(scope) == Some(expected))
                };
                assert_eq!(
                    potential(&indexed),
                    potential(&reference),
                    "potential route query: event {event}, state {state}"
                );
                assert_eq!(
                    chosen(&indexed),
                    chosen(&reference),
                    "selected route query: event {event}, state {state}"
                );
            }
        }
    }

    #[test]
    fn route_slot_query_deduplicates_dense_unsorted_keys_and_mixed_kinds() {
        let outer = ScopeId::route(2);
        let inner = ScopeId::route(0);
        let roll = ScopeId::roll_scope(1);
        let markers = [
            (0, roll, 8),
            (0, outer, 0),
            (1, outer, 2),
            (1, outer, 0),
            (1, inner, 0),
            (2, inner, 2),
            (2, inner, 0),
            (3, inner, 2),
            (3, outer, 2),
            (3, roll, 2),
        ];
        with_image(3, &markers, |image| {
            assert!(image.source_scope_count() <= image.source_scope_marker_count());
            assert_eq!(
                image.source_routes_for_event(0).collect::<Vec<_>>(),
                [(outer, 0)]
            );
            assert_eq!(
                image.source_routes_for_event(1).collect::<Vec<_>>(),
                [(inner, 0), (outer, 1)]
            );
            assert_eq!(
                image.source_routes_for_event(2).collect::<Vec<_>>(),
                [(inner, 1), (outer, 1)]
            );
            assert_eq!(image.source_routes_for_event(3).next(), None);
            assert_route_queries(image, &[outer, inner]);
        });
    }

    #[test]
    fn route_slot_query_keeps_absent_enter_and_out_of_range_right_arm() {
        let route = ScopeId::route(0);
        // These images pass the complete compact constructor, not only its
        // index helper. An absent start does not remove a stored right arm.
        for markers in [&[(1, route, 2)][..], &[(1, route, 2), (3, route, 2)][..]] {
            with_image(3, markers, |image| {
                assert_eq!(image.source_routes_for_event(0).next(), None);
                assert_eq!(
                    image.source_routes_for_event(1).collect::<Vec<_>>(),
                    [(route, 1)]
                );
                if markers.len() == 1 {
                    assert_eq!(
                        image.source_route_bounds(route),
                        Some((ABSENT_POINT, 1, ABSENT_POINT))
                    );
                    for event in [3, 4, ABSENT_POINT - 1] {
                        assert_eq!(
                            image.source_routes_for_event(event).collect::<Vec<_>>(),
                            [(route, 1)]
                        );
                    }
                } else {
                    assert_eq!(image.source_routes_for_event(3).next(), None);
                }
                assert_eq!(image.source_routes_for_event(ABSENT_POINT).next(), None);
                assert_route_queries(image, &[route]);
            });
        }
    }

    #[test]
    fn route_slot_query_sparse_fallback_keeps_exact_marker_keys() {
        let route = ScopeId::route(7);
        let markers = [(0, route, 0), (1, route, 2), (1, route, 0), (2, route, 2)];
        with_image(3, &markers, |image| {
            assert!(image.source_scope_count() > image.source_scope_marker_count());
            assert_eq!(
                image.source_routes_for_event(0).collect::<Vec<_>>(),
                [(route, 0); 4]
            );
            assert_eq!(image.source_scope_bounds(ScopeId::route(6)), None);
            assert_route_queries(image, &[route]);
        });
    }

    #[test]
    fn route_slot_query_preserves_the_maximum_route_word() {
        let route = ScopeId::route(8191);
        assert_eq!(route.raw(), 8191);
        let (facts, flat_columns, small) = raw_bytes(3, &[]);
        // Exactly enough markers to select the indexed branch at the largest
        // extent. Repeated exit markers keep the same final right-arm bounds.
        let columns = ProgramImageColumns::new(3, 0, 0, 8192);
        let mut bytes = Box::new([0u8; 131_072]);
        bytes[..flat_columns.blob_len()].copy_from_slice(&small[..flat_columns.blob_len()]);
        let column = columns.scope_markers_for(8192);
        for row in 0..8192 {
            let at = column.offset as usize + row * PROGRAM_IMAGE_SCOPE_MARKER_STRIDE;
            let point: u16 = if row == 0 { 1 } else { 3 };
            bytes[at..at + 2].copy_from_slice(&point.to_le_bytes());
            bytes[at + 2..at + 4].copy_from_slice(&route.raw().to_le_bytes());
            bytes[at + 4] = 2;
        }
        let index = SourceOrderIndex::<8192>::from_bytes(columns, 8192, bytes.as_slice())
            .expect("the original constructor accepts the maximum Route ordinal");
        let base = columns.blob_len();
        assert!(base + index.packed_len() <= bytes.len());
        for offset in 0..index.packed_len() {
            bytes[base + offset] = index.packed_byte(offset);
        }
        let storage: &'static [u8; 131_072] = Box::leak(bytes);
        let image = CompiledProgramRef::compact(facts, columns, storage);
        assert_eq!(image.source_scope_count(), 8192);
        assert_eq!(image.source_scope_marker_count(), 8192);
        assert_eq!(
            image.source_routes_for_event(1).collect::<Vec<_>>(),
            [(route, 1)]
        );
        assert_eq!(image.source_scope_bounds(ScopeId::route(8190)), None);
        assert_route_queries(&image, &[route]);
    }

    #[test]
    fn route_slot_query_ignores_absent_and_non_route_slots() {
        let parallel = ScopeId::parallel(0);
        let markers = [(0, parallel, 0), (1, parallel, 1), (2, parallel, 2)];
        with_image(3, &markers, |image| {
            assert_eq!(image.source_scope_count(), 1);
            assert!(image.source_routes_for_event(0).next().is_none());
            assert_route_queries(image, &[]);
        });
        let absent = [(0, ScopeId::none(), 0), (u16::MAX, ScopeId::none(), 2)];
        for events in [0, 3] {
            for markers in [&[][..], &absent[..]] {
                with_image(events, markers, |image| {
                    assert_eq!(image.source_scope_count(), 0);
                    assert!(image.source_routes_for_event(0).next().is_none());
                    assert_route_queries(image, &[]);
                });
            }
        }
    }

    #[test]
    fn route_slot_query_does_not_change_kind_conflict_rejection() {
        let markers = [
            (u16::MAX, ScopeId::route(0), 0),
            (u16::MAX, ScopeId::parallel(0), 0),
        ];
        let (facts, columns, bytes) = raw_bytes(3, &markers);
        assert!(
            SourceOrderIndex::<8>::from_bytes(columns, markers.len(), bytes.as_slice()).is_none()
        );
        let storage: &'static [u8; 256] = Box::leak(bytes);
        assert!(
            std::panic::catch_unwind(|| { CompiledProgramRef::compact(facts, columns, storage) })
                .is_err()
        );
    }

    #[test]
    fn sparse_equal_bound_rolls_keep_opening_order_and_independent_minima() {
        let outer = ScopeId::roll_scope(7);
        let inner = ScopeId::roll_scope(2);
        for (outer_tag, inner_tag, hard_edges) in [
            (0, 0, LINEAR_PAIRS),
            (8, 0, &[(0, 1)][..]),
            (0, 8, &[(0, 1)][..]),
            (8, 8, &[(0, 1)][..]),
        ] {
            let markers = [
                (0, outer, outer_tag),
                (0, inner, inner_tag),
                (2, inner, 2),
                (2, outer, 2),
            ];
            with_image(3, &markers, |image| {
                assert_eq!(image.source_scope_count(), 8);
                for scope in [outer, inner] {
                    assert_eq!(image.source_scope_bounds(scope), Some((0, ABSENT_POINT, 2)));
                }
                assert_eq!(image.source_scope_bounds(ScopeId::roll_scope(6)), None);
                assert_eq!(image.source_scope_bounds(ScopeId::roll_scope(8)), None);
                assert_eq!(image.source_scope_bounds(ScopeId::parallel(2)), None);
                assert_eq!(
                    image.source_roll_parents(inner).collect::<Vec<_>>(),
                    [outer]
                );
                assert_eq!(image.source_roll_parents(outer).next(), None);
                assert_eq!(image.source_roll_allows_empty(outer), outer_tag == 8);
                assert_eq!(image.source_roll_allows_empty(inner), inner_tag == 8);
                assert_eq!(
                    image.source_roll_at_with_empty(0),
                    Some((outer, 0, 2, outer_tag == 8))
                );
                assert_eq!(
                    image.source_roll_at_with_empty(1),
                    Some((inner, 0, 2, inner_tag == 8))
                );
                assert_membership_and_pairs(
                    image,
                    &[&[inner, outer], &[inner, outer], &[]],
                    LINEAR_PAIRS,
                    hard_edges,
                );
            });
        }
    }

    #[test]
    fn mixed_binary_stack_projects_only_the_actual_roll_ancestors() {
        let outer = ScopeId::roll_scope(7);
        let binary = ScopeId::parallel(5);
        let inner = ScopeId::roll_scope(2);
        for (outer_tag, inner_tag, hard_edges) in [
            (0, 0, &[(0, 2), (1, 2)][..]),
            (0, 8, &[(1, 2)][..]),
            (8, 0, &[][..]),
            (8, 8, &[][..]),
        ] {
            let markers = [
                (0, outer, outer_tag),
                (0, binary, 0),
                (0, inner, inner_tag),
                (1, inner, 2),
                (1, binary, 1),
                (2, binary, 2),
                (2, outer, 2),
            ];
            with_image(3, &markers, |image| {
                assert_eq!(image.source_scope_count(), 8);
                assert_eq!(image.source_scope_bounds(outer), Some((0, ABSENT_POINT, 2)));
                assert_eq!(image.source_scope_bounds(inner), Some((0, ABSENT_POINT, 1)));
                assert_eq!(image.source_scope_bounds(binary), Some((0, 1, 2)));
                assert_eq!(
                    image.source_roll_parents(inner).collect::<Vec<_>>(),
                    [outer]
                );
                assert_eq!(image.source_roll_parents(binary).next(), None);
                assert!(!image.source_roll_allows_empty(binary));
                assert_eq!(image.source_roll_allows_empty(outer), outer_tag == 8);
                assert_eq!(image.source_roll_allows_empty(inner), inner_tag == 8);
                assert_eq!(image.source_roll_at_with_empty(1), None);
                assert_membership_and_pairs(
                    image,
                    &[&[inner, outer], &[outer], &[]],
                    &[(0, 2), (1, 2)],
                    hard_edges,
                );
            });
        }
    }

    #[test]
    fn unconsumed_tail_keeps_final_end_phantom_and_first_key_bits() {
        let present = ScopeId::roll_scope(7);
        let sentinel = ScopeId::roll_scope(4);
        let phantom = ScopeId::roll_scope(5);
        for (present_tag, hard_edges) in [(0, LINEAR_PAIRS), (8, &[(0, 1)][..])] {
            for (first_tag, later_tag) in [(0, 8), (8, 0)] {
                let markers = [
                    (0, present, present_tag),
                    (1, present, 2),
                    (u16::MAX, sentinel, first_tag),
                    (u16::MAX, sentinel, later_tag),
                    (0, ScopeId::none(), 0),
                    (2, present, 2),
                    (0, phantom, 2),
                ];
                with_image(3, &markers, |image| {
                    assert_eq!(image.source_scope_count(), 8);
                    assert_eq!(
                        image.source_scope_bounds(present),
                        Some((0, ABSENT_POINT, 2))
                    );
                    assert_eq!(
                        image.source_scope_bounds(sentinel),
                        Some((ABSENT_POINT, ABSENT_POINT, ABSENT_POINT))
                    );
                    assert_eq!(
                        image.source_scope_bounds(phantom),
                        Some((ABSENT_POINT, ABSENT_POINT, 0))
                    );
                    assert_eq!(image.source_roll_at(0), Some((present, 0, 2)));
                    assert_eq!(image.source_marker_at(1), Some((present, 1, 2)));
                    assert_eq!(image.source_marker_at(4), Some((ScopeId::none(), 0, 0)));
                    assert_eq!(image.source_marker_at(5), Some((present, 2, 2)));
                    for (row, tag) in [(2, first_tag), (3, later_tag)] {
                        assert_eq!(
                            image.source_roll_at_with_empty(row),
                            Some((sentinel, ABSENT_POINT, ABSENT_POINT, tag == 8))
                        );
                    }
                    assert_eq!(image.source_roll_allows_empty(present), present_tag == 8);
                    assert_eq!(image.source_roll_allows_empty(sentinel), first_tag == 8);
                    assert_eq!(image.source_roll_parents(sentinel).next(), None);
                    assert_eq!(image.source_roll_parents(phantom).next(), None);
                    assert_eq!(image.source_roll_at_with_empty(4), None);
                    assert_eq!(image.source_roll_at_with_empty(6), None);
                    // An accepted exit-only slot does not invent a missing enter.
                    assert!(
                        std::panic::catch_unwind(|| image.source_roll_allows_empty(phantom))
                            .is_err()
                    );
                    assert_membership_and_pairs(
                        image,
                        &[&[present], &[present], &[]],
                        LINEAR_PAIRS,
                        hard_edges,
                    );
                });
            }
        }
    }

    #[test]
    fn absent_only_and_zero_event_images_keep_empty_ancestry() {
        let absent = ScopeId::none();
        let markers = [(0, absent, 0), (0, absent, 8), (u16::MAX, absent, 2)];
        with_image(3, &markers, |image| {
            assert_eq!(image.source_scope_count(), 0);
            assert!(!image.source_roll_allows_empty(absent));
            assert_eq!(image.source_scope_bounds(ScopeId::roll_scope(7)), None);
            for row in 0..=markers.len() {
                assert_eq!(image.source_roll_at_with_empty(row), None);
            }
            assert_membership_and_pairs(image, &[&[], &[], &[]], LINEAR_PAIRS, LINEAR_PAIRS);
        });
        let sentinel = ScopeId::roll_scope(4);
        let phantom = ScopeId::roll_scope(5);
        let markers = [
            (u16::MAX, sentinel, 8),
            (u16::MAX, sentinel, 0),
            (0, absent, 0),
            (0, phantom, 2),
        ];
        with_image(0, &markers, |image| {
            assert_eq!(image.source_scope_count(), 6);
            assert_eq!(
                image.source_scope_bounds(sentinel),
                Some((ABSENT_POINT, ABSENT_POINT, ABSENT_POINT))
            );
            assert_eq!(
                image.source_scope_bounds(phantom),
                Some((ABSENT_POINT, ABSENT_POINT, 0))
            );
            assert!(image.source_roll_allows_empty(sentinel));
            assert_membership_and_pairs(image, &[], &[], &[]);
        });
    }

    #[test]
    fn consumed_absent_hidden_primary_and_real_duplicate_remain_rejected() {
        let roll = ScopeId::roll_scope(7);
        let consumed_absent = [(0, roll, 8), (0, ScopeId::none(), 0), (2, roll, 2)];
        let hidden_primary = [(u16::MAX, roll, 8), (0, roll, 0), (2, roll, 2)];
        let real_duplicate = [(0, roll, 8), (0, roll, 0), (2, roll, 2)];
        for (name, markers, traps) in [
            ("consumed absent", consumed_absent, true),
            ("hidden primary", hidden_primary, false),
            ("real duplicate", real_duplicate, false),
        ] {
            let (facts, columns, bytes) = raw_bytes(3, &markers);
            let built = std::panic::catch_unwind(|| {
                SourceOrderIndex::<8>::from_bytes(columns, markers.len(), bytes.as_slice())
            });
            if traps {
                assert!(built.is_err(), "{name}: original builder trap");
            } else {
                assert!(
                    matches!(built, Ok(None)),
                    "{name}: original builder rejection"
                );
            }
            // No valid packed index exists for these bytes. compact must
            // reject the raw constructor path before publishing an image.
            // Even an unexpected successful result has valid static backing.
            let storage: &'static [u8; 256] = Box::leak(bytes);
            assert!(
                std::panic::catch_unwind(|| {
                    CompiledProgramRef::compact(facts, columns, storage)
                })
                .is_err(),
                "{name}: full compact rejection"
            );
        }
    }
}
