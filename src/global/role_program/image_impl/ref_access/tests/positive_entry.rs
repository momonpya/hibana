use super::*;
use crate::{
    global::role_program::{
        BlobPtr, ROLE_IMAGE_ROLL_ENTRY_STRIDE, ROLE_IMAGE_ROUTE_ARM_STRIDE, RoleLocalDirection,
    },
    test_support::positive_entry_fixture::{DEPARTURE, HEAD, LATER, source},
};
use std::vec::Vec;

fn change_range(bytes: &mut [u8], offset: usize, start: usize, len: usize) {
    let value = ((start as u32) << 16) | len as u32;
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn with_altered_bytes(
    rows: &RoleImageRef,
    edit: impl FnOnce(&mut [u8; 2048]),
    check: impl FnOnce(&RoleImageRef),
) {
    let mut bytes = copy(rows);
    edit(&mut bytes);
    // SAFETY: the temporary blob is used only by this synchronous callback;
    // no image, reference or blob pointer escapes its stationary backing array.
    let temporary = unsafe { &*core::ptr::from_ref(&bytes) };
    let altered = RoleImageRef {
        program: rows.program,
        role: rows.role,
        facts: rows.facts,
        columns: rows.columns,
        blob: BlobPtr::from_array(temporary, rows.columns.blob_len()),
        first_active_lane: rows.first_active_lane,
        route_index_start: rows.route_index_start,
        lookup_indexes: rows.lookup_indexes,
    };
    check(&altered);
}

#[test]
fn positive_entry_certificate_covers_every_actual_guard_receive() {
    let image = project::<1>(&source()).role_image_ref();
    let (role, departure, receipts) = image.positive_entry_receipts(HEAD, LATER).unwrap();
    assert_eq!((role, departure), (5, DEPARTURE));
    let actual: Vec<_> = (receipts.start()..receipts.end())
        .map(|index| image.owned_receipt(index).0 as usize)
        .collect();
    let independent: Vec<_> = (0..image.local_step_count())
        .filter(|&row| {
            image.local_step_direction(row) == RoleLocalDirection::Recv
                && image
                    .program
                    .event_endpoint(image.local_step_effect(row).dense_ordinal())
                    == Some(5)
        })
        .collect();
    assert_eq!(actual, independent);
    assert_eq!(
        actual.len(),
        2,
        "initial issue and the old body's actual return"
    );
    assert!(
        project::<2>(&source())
            .role_image_ref()
            .positive_entry_receipts(HEAD, LATER)
            .is_none()
    );
}

#[test]
fn positive_entry_image_sealing_rejects_missing_receipts_and_wrong_entry_owner() {
    let image = project::<1>(&source()).role_image_ref();
    let (_, _, receipts) = image.positive_entry_receipts(HEAD, LATER).unwrap();
    let entry = (image.roll_entry_range(1).start()..image.roll_entry_range(1).end())
        .find(|&index| image.roll_entry_view(index) == (5, 1))
        .unwrap();
    let offset =
        image.columns.roll_entry_views().offset as usize + entry * ROLE_IMAGE_ROLL_ENTRY_STRIDE;
    reject(image, |bytes, _, _| {
        change_range(bytes, offset + 3, receipts.start(), receipts.len() - 1);
    });
    reject(image, |bytes, _, _| put(bytes, offset + 1, 2));
}

#[test]
fn positive_entry_image_sealing_rejects_another_roll_resetting_a_guard_receipt() {
    let image = project::<1>(&source()).role_image_ref();
    let (_, _, receipts) = image.positive_entry_receipts(HEAD, LATER).unwrap();
    let first = image.owned_receipt(receipts.start()).0 as usize;
    assert_eq!(image.footprint().roll_scope_count, 2);
    with_altered_bytes(
        image,
        |bytes| {
            change_range(
                bytes,
                image.columns.roll_scopes.offset as usize + 2,
                first,
                1,
            )
        },
        |altered| {
            assert!(altered.positive_entry_receipts(HEAD, LATER).is_none());
            assert!(catch_unwind(|| altered.validate_positive_entry_certificates()).is_err());
        },
    );
}

#[test]
fn positive_entry_image_sealing_checks_both_arms_of_every_reentrant_route() {
    let image = project::<1>(&source()).role_image_ref();
    let (_, _, receipts) = image.positive_entry_receipts(HEAD, LATER).unwrap();
    let first = image.owned_receipt(receipts.start()).0 as usize;
    assert_eq!(image.footprint().route_scope_count, 1);
    let conflict = image
        .route_scope_conflict_by_slot(0)
        .with_route_reentry(ReentryMark::Reentrant)
        .raw();
    for arm in 0..2 {
        with_altered_bytes(
            image,
            |bytes| {
                let offset = image.columns.route_scope_conflicts.offset as usize;
                put(bytes, offset, conflict);
                change_range(
                    bytes,
                    image.columns.route_arms.offset as usize + arm * ROLE_IMAGE_ROUTE_ARM_STRIDE,
                    first,
                    1,
                );
            },
            |altered| {
                assert!(altered.positive_entry_receipts(HEAD, LATER).is_none());
                assert!(catch_unwind(|| altered.validate_positive_entry_certificates()).is_err());
            },
        );
    }
}

#[test]
fn positive_entry_choice_certificate_retains_all_six_raw_receipts() {
    use crate::test_support::positive_entry_fixture::{
        CHOICE_DEPARTURES, CHOICE_HEADS, CHOICE_LATER, three_initial_choices,
    };
    let image = project::<1>(&three_initial_choices()).role_image_ref();
    let independent: Vec<_> = (0..image.local_step_count())
        .filter(|&row| {
            image.local_step_direction(row) == RoleLocalDirection::Recv
                && image
                    .program
                    .event_endpoint(image.local_step_effect(row).dense_ordinal())
                    == Some(5)
        })
        .collect();
    assert_eq!(independent.len(), 6);
    for branch in 0..3 {
        let (role, departure, receipts) = image
            .positive_entry_receipts(CHOICE_HEADS[branch], CHOICE_LATER[branch])
            .unwrap();
        assert_eq!((role, departure), (5, CHOICE_DEPARTURES[branch]));
        let actual: Vec<_> = (receipts.start()..receipts.end())
            .map(|index| image.owned_receipt(index).0 as usize)
            .collect();
        assert_eq!(actual, independent);
        assert_eq!(
            actual
                .iter()
                .filter(|&&row| image
                    .positive_entry_receipt_choice(departure, row)
                    .is_some())
                .count(),
            4
        );
    }
}

#[test]
fn positive_entry_choice_certificate_rejects_local_body_and_route_resets() {
    use crate::test_support::positive_entry_fixture::{
        CHOICE_HEADS, CHOICE_LATER, three_initial_choices,
    };
    let image = project::<1>(&three_initial_choices()).role_image_ref();
    let head = CHOICE_HEADS[0];
    let later = CHOICE_LATER[0];
    let (_, departure, receipts) = image.positive_entry_receipts(head, later).unwrap();
    let protected = (receipts.start()..receipts.end())
        .find_map(|index| {
            image.positive_entry_receipt_choice(departure, image.owned_receipt(index).0 as usize)
        })
        .unwrap()
        .0;
    let choice_slot = image.route_scope_slot(protected).unwrap();
    let old_scope = image
        .program
        .source_roll_containing(head, head + 1)
        .unwrap();
    let old_slot = (0..image.footprint().roll_scope_count)
        .find(|&slot| image.roll_scope_row(slot).unwrap().scope().same(old_scope))
        .unwrap();
    // The selected old roll is allowed to overlap live receipt rows. Extending
    // it to contain the protected choice must nevertheless reject the witness.
    with_altered_bytes(
        image,
        |bytes| {
            change_range(
                bytes,
                image.columns.roll_scopes.offset as usize
                    + old_slot * crate::global::role_program::ROLE_IMAGE_ROLL_SCOPE_STRIDE
                    + 2,
                0,
                image.local_step_count(),
            );
        },
        |altered| {
            assert!(altered.positive_entry_receipts(head, later).is_none());
            assert!(catch_unwind(|| altered.validate_positive_entry_certificates()).is_err());
        },
    );
    with_altered_bytes(
        image,
        |bytes| {
            let conflict = image
                .route_scope_conflict_by_slot(choice_slot)
                .with_route_reentry(ReentryMark::Reentrant)
                .raw();
            put(
                bytes,
                image.columns.route_scope_conflicts.offset as usize + choice_slot * 2,
                conflict,
            );
        },
        |altered| {
            assert!(altered.positive_entry_receipts(head, later).is_none());
            assert!(catch_unwind(|| altered.validate_positive_entry_certificates()).is_err());
        },
    );
    with_altered_bytes(
        image,
        |bytes| {
            for arm in 0..2 {
                change_range(
                    bytes,
                    image.columns.route_arms.offset as usize
                        + (choice_slot * 2 + arm) * ROLE_IMAGE_ROUTE_ARM_STRIDE,
                    0,
                    0,
                );
            }
        },
        |altered| {
            assert!(altered.positive_entry_receipts(head, later).is_none());
            assert!(catch_unwind(|| altered.validate_positive_entry_certificates()).is_err());
        },
    );
}

#[test]
fn positive_entry_nested_choice_checks_its_actual_reentrant_ancestor() {
    use crate::test_support::positive_entry_fixture::{
        CHOICE_HEADS, CHOICE_LATER, three_initial_choices,
    };
    let image = project::<1>(&three_initial_choices()).role_image_ref();
    let (_, departure, receipts) = image
        .positive_entry_receipts(CHOICE_HEADS[1], CHOICE_LATER[1])
        .unwrap();
    let (nested, ancestor_slot) = (receipts.start()..receipts.end())
        .filter_map(|index| {
            image.positive_entry_receipt_choice(departure, image.owned_receipt(index).0 as usize)
        })
        .find_map(|(scope, _)| {
            let slot = image.route_scope_slot(scope)?;
            let crate::global::typestate::LocalConflict::RouteArm {
                scope: ancestor, ..
            } = image.route_scope_conflict_by_slot(slot).to_conflict()?
            else {
                return None;
            };
            Some((scope, image.route_scope_slot(ancestor)?))
        })
        .unwrap();
    assert!(image.positive_entry_choice_is_permanent(nested));
    with_altered_bytes(
        image,
        |bytes| {
            let conflict = image
                .route_scope_conflict_by_slot(ancestor_slot)
                .with_route_reentry(ReentryMark::Reentrant)
                .raw();
            put(
                bytes,
                image.columns.route_scope_conflicts.offset as usize + ancestor_slot * 2,
                conflict,
            );
        },
        |altered| {
            assert!(!altered.positive_entry_choice_is_permanent(nested));
        },
    );
}
