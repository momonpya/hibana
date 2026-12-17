//! Original-source constructor controls; this file is a child of the
//! existing nullable/tests.rs and uses its unchanged source/actor checker.

use super::{
    ActorImage, Checker, EndpointKey, Scratch, Source, compile_actor_image_into, key, loan, wire,
};

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Accepted,
    ActorImageRejected,
    ReentryRejected(EndpointKey),
}

#[derive(Clone, Copy)]
enum Case {
    Exact,
    EarlyWire,
    ParallelHead,
    RepeatedWire,
    NoReplySink,
    MissingOtherHead,
    UnsealedResourceLoan,
    LaterHeadRestore,
    EarlierRetainedHeadRestore,
    ParallelResourceReturn,
    FutureReviews,
    ThreeRetirements,
    FullAlternatives,
    MissingReviewPath,
    MissingRetirementPath,
}

fn checked(case: Case) -> Verdict {
    let grant10 = loan(20, 0, 10, 47);
    let grant11 = loan(21, 1, 11, 47);
    let grant12 = loan(22, 0, 12, 47);
    let later_boot = Source::seq(&grant11, &grant12);
    let boot3 = Source::seq(&grant10, &later_boot);
    let grant13 = loan(23, 0, 13, 47);
    let boot4 = Source::seq(&grant13, &boot3);
    let request = wire(10, 11, 100);
    let reply = wire(11, 12, 101);
    let unacknowledged = wire(11, 2, 101);
    let exchange = Source::seq(&request, &reply);
    let no_sink = Source::seq(&request, &unacknowledged);
    let other_request = wire(13, 11, 105);
    let other_reply = wire(11, 12, 106);
    let other_exchange = Source::seq(&other_request, &other_reply);
    let alternatives = Source::route(&exchange, &other_exchange, None);
    let publication = wire(11, 1, 101);
    let review_passed = wire(11, 12, 102);
    let review_failed = wire(11, 12, 103);
    let review_without_sink = wire(11, 1, 103);
    let reviews = Source::route(&review_passed, &review_failed, None);
    let missing_review = Source::route(&review_passed, &review_without_sink, None);
    let after_publication = Source::seq(
        &publication,
        match case {
            Case::ThreeRetirements => &review_passed,
            Case::MissingReviewPath => &missing_review,
            _ => &reviews,
        },
    );
    let reviewed = Source::seq(&request, &after_publication);
    let body = Source::roll_with_minimum(
        match case {
            Case::NoReplySink => &no_sink,
            Case::MissingOtherHead => &alternatives,
            Case::FutureReviews
            | Case::ThreeRetirements
            | Case::FullAlternatives
            | Case::MissingReviewPath
            | Case::MissingRetirementPath => &reviewed,
            _ => &exchange,
        },
        0,
    );
    let retire10 = loan(0, 20, 10, 47);
    let stop = wire(
        0,
        11,
        if matches!(
            case,
            Case::FutureReviews
                | Case::ThreeRetirements
                | Case::FullAlternatives
                | Case::MissingReviewPath
                | Case::MissingRetirementPath
        ) {
            110
        } else {
            102
        },
    );
    let repeat_stop = Source::roll(&stop);
    let return11 = loan(1, 21, 11, 47);
    let return12 = loan(0, 22, 12, 47);
    let returns = Source::par(&return11, &return12);
    let return13 = loan(0, 23, 13, 47);
    let returns_with13 = Source::par(&returns, &return13);
    let after_stop = Source::seq(&stop, &returns);
    let ordinary = Source::seq(&retire10, &after_stop);
    let close_a = wire(10, 0, 104);
    let close_b = wire(10, 0, 105);
    let close_c = wire(10, 0, 106);
    let close_a_return = Source::seq(&close_a, &retire10);
    let close_b_return = Source::seq(&close_b, &retire10);
    let close_c_return = Source::seq(&close_c, &retire10);
    let closing_right = Source::route(
        &close_b_return,
        if matches!(case, Case::MissingRetirementPath) {
            &close_c
        } else {
            &close_c_return
        },
        None,
    );
    let closings = Source::route(&close_a_return, &closing_right, None);
    let alternative_retirements = Source::seq(&closings, &after_stop);
    let after_early = Source::seq(&retire10, &returns);
    let early = Source::seq(&stop, &after_early);
    let parallel_head = Source::par(&retire10, &stop);
    let unordered = Source::seq(&parallel_head, &returns);
    let after_repeat = Source::seq(&repeat_stop, &returns);
    let repeated = Source::seq(&retire10, &after_repeat);
    let other_return_suffix = Source::seq(&stop, &returns_with13);
    let missing_head = Source::seq(&retire10, &other_return_suffix);
    let earlier_loan = loan(1, 24, 11, 47);
    let earlier_return = loan(24, 1, 11, 47);
    let earlier_exchange = Source::seq(&earlier_loan, &earlier_return);
    let unsealed = Source::seq(&earlier_exchange, &ordinary);
    let restored = loan(20, 0, 10, 47);
    let after_restore = Source::seq(&restored, &returns);
    let stop_restore = Source::seq(&stop, &after_restore);
    let restoration = Source::seq(&retire10, &stop_restore);
    let parallel_return = Source::par(&stop, &returns);
    let unordered_resource = Source::seq(&retire10, &parallel_return);
    let suffix = match case {
        Case::EarlyWire => &early,
        Case::ParallelHead => &unordered,
        Case::RepeatedWire => &repeated,
        Case::MissingOtherHead => &missing_head,
        Case::UnsealedResourceLoan => &unsealed,
        Case::LaterHeadRestore => &restoration,
        Case::ParallelResourceReturn => &unordered_resource,
        Case::ThreeRetirements
        | Case::FullAlternatives
        | Case::MissingReviewPath
        | Case::MissingRetirementPath => &alternative_retirements,
        _ => &ordinary,
    };
    let work = Source::seq(&body, suffix);
    let source = Source::seq(
        if matches!(case, Case::MissingOtherHead) {
            &boot4
        } else {
            &boot3
        },
        &work,
    );
    // This earlier loop starts and ends at20. The final real10 return to20
    // would make that retained loop's first20→0 transfer available again.
    let loop_out = loan(20, 0, 10, 47);
    let loop_back = loan(0, 20, 10, 47);
    let loop_body = Source::seq(&loop_out, &loop_back);
    let earlier_loop = Source::roll(&loop_body);
    let source_with_loop = Source::seq(&earlier_loop, &source);
    let source = if matches!(case, Case::EarlierRetainedHeadRestore) {
        &source_with_loop
    } else {
        &source
    };
    let mut facts = Scratch::<32, 32>::new();
    let mut image = ActorImage::<32, 16>::new();
    if let Err(error) = compile_actor_image_into(source, &mut facts, &mut image) {
        std::eprintln!("Original actor-image rejection: {error:?}");
        return Verdict::ActorImageRejected;
    }
    match Checker::<32>::validated(source, &image, &facts).conflict_in((0, source.event_count())) {
        Some((_, resource)) => Verdict::ReentryRejected(resource),
        None => Verdict::Accepted,
    }
}

#[test]
fn nullable_controlled_constructor_accepts_exact_real_head_wire_and_resource_returns() {
    assert_eq!(checked(Case::Exact), Verdict::Accepted);
}

#[test]
fn nullable_controlled_constructor_rejects_early_parallel_and_repeatable_receipts() {
    for case in [
        Case::EarlyWire,
        Case::ParallelHead,
        Case::RepeatedWire,
        Case::ParallelResourceReturn,
    ] {
        assert_ne!(checked(case), Verdict::Accepted);
    }
}

#[test]
fn nullable_controlled_constructor_requires_the_full_original_head_and_sink_catalogue() {
    for case in [Case::NoReplySink, Case::MissingOtherHead] {
        assert_ne!(checked(case), Verdict::Accepted);
    }
}

#[test]
fn nullable_controlled_constructor_does_not_cover_an_earlier_unsealed_resource_loan() {
    assert_eq!(
        checked(Case::UnsealedResourceLoan),
        Verdict::ReentryRejected(key(11))
    );
}

#[test]
fn nullable_controlled_constructor_keeps_later_and_earlier_retained_head_restorations() {
    for case in [Case::LaterHeadRestore, Case::EarlierRetainedHeadRestore] {
        assert_eq!(checked(case), Verdict::ReentryRejected(key(11)));
    }
}

#[test]
fn nullable_controlled_constructor_checks_every_review_and_closing_path() {
    for case in [
        Case::FutureReviews,
        Case::ThreeRetirements,
        Case::FullAlternatives,
    ] {
        assert_eq!(checked(case), Verdict::Accepted);
    }
}

#[test]
fn nullable_controlled_constructor_rejects_a_missing_sink_or_retirement_in_one_path() {
    for case in [Case::MissingReviewPath, Case::MissingRetirementPath] {
        assert_eq!(checked(case), Verdict::ReentryRejected(key(11)));
    }
}
