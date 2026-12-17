use crate::{
    g, global::typestate::cursor::validated_metadata_tests::with_rows, runtime::program::project,
};

#[test]
fn positive_roll_keeps_its_required_body_for_every_completion_cut() {
    let source = g::seq(
        g::par(
            g::send::<0, 1, g::Msg<1, ()>>(),
            g::send::<0, 1, g::Msg<2, ()>>(),
        )
        .roll(),
        g::send::<0, 1, g::Msg<3, ()>>(),
    );
    let program = project::<1>(&source);
    let image = program.role_image_ref();
    assert_eq!(image.local_step_count(), 3);
    for completed in 0u8..8 {
        with_rows(image, |cursor| {
            for index in 0..3 {
                if completed & (1 << index) != 0 {
                    cursor.mark_local_event_done(index);
                }
            }
            let local = cursor.machine().event_program();
            let (scope, _) = local.roll_scope_row_by_slot(0).unwrap();
            assert!(!local.roll_scope_allows_empty(scope));
            let heads = cursor.lane_cursors().to_vec();
            let labels = cursor.current_step_label_codes().to_vec();
            let bits = cursor.completed_event_words().to_vec();
            for target in 0..3 {
                assert_eq!(cursor.nullable_continuation_scopes(target).count(), 0);
                assert_eq!(
                    cursor
                        .nullable_first_entry_scopes(target, &mut |_| None)
                        .count(),
                    0,
                );
                for prior in 0..target {
                    assert_eq!(cursor.nullable_predecessor_end(prior, target), None);
                }
            }
            assert!(!cursor.nullable_body_quiet(scope));
            assert!(!cursor.nullable_body_complete(scope, &mut |_| None));
            assert!(!cursor.nullable_inputs_received(scope, 1, &mut |_| None));
            assert!(!cursor.nullable_resource_uses_complete(scope, 1, &mut |_| None));
            for lane in 0..cursor.logical_lane_count() {
                if let Some(head) = cursor.index_for_lane_step(lane) {
                    assert_eq!(
                        cursor
                            .nullable_offer_lane_candidates(head, 1, lane as u8, &mut |_| None)
                            .count(),
                        0,
                    );
                }
            }
            // Neither an optional candidate query nor its rejection changes
            // a physical lane, its advertised label, or any visit credit.
            assert_eq!(cursor.lane_cursors(), heads);
            assert_eq!(cursor.current_step_label_codes(), labels);
            assert_eq!(cursor.completed_event_words(), bits);
            let continuation = cursor.try_recv_meta_at(2).unwrap();
            if completed & 3 != 3 {
                assert!(
                    cursor
                        .event_enabled(2, continuation.into(), &mut |_, _| None)
                        .is_err(),
                    "positive body cannot be omitted at completion cut {completed:03b}",
                );
            }
        });
    }
}
