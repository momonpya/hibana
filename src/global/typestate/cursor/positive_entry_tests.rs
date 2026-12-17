use super::super::validated_metadata_tests::with_rows;
use crate::{
    global::role_program::project,
    test_support::positive_entry_fixture::{DEPARTURE, HEAD, LATER, source},
};

#[test]
fn positive_entry_live_check_requires_every_receipt_and_the_actual_departure() {
    let image = project::<1>(&source()).role_image_ref();
    let (_, _, receipts) = image.positive_entry_receipts(HEAD, LATER).unwrap();
    for index in receipts.start()..receipts.end() {
        let receipt = image.owned_receipt(index).0 as usize;
        with_rows(image, |cursor| {
            for row in 0..image.local_step_count() {
                cursor.mark_local_event_done(row);
            }
            let lane = cursor.event_lane_at(receipt).unwrap();
            cursor.clear_node_event_done_for_lane(receipt, lane);
            assert_eq!(
                cursor.completed_positive_entry_guard(HEAD, LATER, &mut |_| None),
                None
            );
            cursor.mark_local_event_done(receipt);
            assert_eq!(
                cursor.completed_positive_entry_guard(HEAD, LATER, &mut |_| None),
                Some(5)
            );
            let departure = cursor.source_effect_start(DEPARTURE);
            cursor.clear_node_event_done_for_lane(
                departure,
                cursor.event_lane_at(departure).unwrap(),
            );
            assert_eq!(
                cursor.completed_positive_entry_guard(HEAD, LATER, &mut |_| None),
                None
            );
        });
    }
}

#[test]
fn positive_entry_live_choice_requires_committed_arm_and_every_live_receipt() {
    use crate::test_support::positive_entry_fixture::{
        CHOICE_HEADS, CHOICE_LATER, three_initial_choices,
    };
    let image = project::<1>(&three_initial_choices()).role_image_ref();
    for branch in 0..3 {
        let head = CHOICE_HEADS[branch];
        let later = CHOICE_LATER[branch];
        let (_, departure, receipts) = image.positive_entry_receipts(head, later).unwrap();
        let rows: std::vec::Vec<_> = (receipts.start()..receipts.end())
            .map(|index| image.owned_receipt(index).0 as usize)
            .collect();
        let choices: std::vec::Vec<_> = rows
            .iter()
            .filter_map(|&row| image.positive_entry_receipt_choice(departure, row))
            .collect();
        let live: std::vec::Vec<_> = rows
            .iter()
            .copied()
            .filter(|&row| {
                image
                    .positive_entry_receipt_choice(departure, row)
                    .is_none()
            })
            .collect();
        assert_eq!((live.len(), choices.len()), (2, 4));
        with_rows(image, |cursor| {
            let committed = |scope| {
                choices
                    .iter()
                    .find(|(candidate, _)| *candidate == scope)
                    .map(|(_, arm)| *arm)
            };
            for &row in &live {
                cursor.mark_local_event_done(row);
            }
            cursor.mark_local_event_done(cursor.source_effect_start(departure));
            assert_eq!(
                cursor.completed_positive_entry_guard(head, later, &mut |_| None),
                None
            );
            assert_eq!(
                cursor.completed_positive_entry_guard(head, later, &mut |scope| committed(scope)
                    .map(|arm| arm ^ 1)),
                None
            );
            assert_eq!(
                cursor.completed_positive_entry_guard(head, later, &mut |scope| committed(scope)),
                Some(5)
            );
            for &row in &live {
                cursor.clear_node_event_done_for_lane(row, cursor.event_lane_at(row).unwrap());
                assert_eq!(
                    cursor
                        .completed_positive_entry_guard(head, later, &mut |scope| committed(scope)),
                    None
                );
                cursor.mark_local_event_done(row);
            }
            // A done bit is not a substitute for the permanent choice proof:
            // incompatible rows may be reset by their own inactive roll.
            for &row in &rows {
                cursor.mark_local_event_done(row);
            }
            assert_eq!(
                cursor.completed_positive_entry_guard(head, later, &mut |_| None),
                None
            );
            assert_eq!(
                cursor.completed_positive_entry_guard(head, later, &mut |scope| committed(scope)),
                Some(5)
            );
        });
    }
}
