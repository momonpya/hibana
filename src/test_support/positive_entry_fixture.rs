//! Real-resource source shared by immutable-image and current-cursor tests.
use crate::{Endpoint, g, runtime::program::Projectable};

pub(crate) const HEAD: usize = 5;
pub(crate) const LATER: usize = 12;
pub(crate) const DEPARTURE: usize = 10;

type Loan<const R: u8> = g::Msg<90, Endpoint<'static, R>>;
type Return<const R: u8> = g::Msg<91, Endpoint<'static, R>>;
type OldReturn = g::Msg<92, Endpoint<'static, 5>>;
type OtherLoan = g::Msg<93, Endpoint<'static, 5>>;
type Request = g::Msg<1, u32>;
type OtherRequest = g::Msg<4, u32>;
type Work = g::Msg<2, u32>;
type Reply = g::Msg<3, u32>;

pub(crate) fn source() -> impl Projectable + Copy {
    // A separate real exchange gives the image another reset range, outside
    // every guard receipt. The negative test changes that range alone.
    let prefix = g::seq(
        g::send::<0, 1, g::Msg<80, ()>>(),
        g::send::<1, 0, g::Msg<81, ()>>(),
    )
    .roll();
    let initial = g::seq(
        g::send::<0, 2, Loan<4>>(),
        g::seq(g::send::<0, 1, Loan<5>>(), g::send::<0, 1, Loan<3>>()),
    );
    let old = g::seq(
        g::send::<3, 4, Request>(),
        g::seq(
            g::send::<1, 2, Loan<5>>(),
            g::seq(
                g::send::<4, 5, Work>(),
                g::seq(g::send::<2, 3, Reply>(), g::send::<2, 1, OldReturn>()),
            ),
        ),
    )
    .roll();
    let finish = g::seq(
        g::send::<1, 2, Loan<4>>(),
        g::seq(
            g::send::<4, 5, Work>(),
            g::seq(
                g::send::<2, 3, Reply>(),
                g::par(
                    g::send::<2, 0, Return<4>>(),
                    g::par(g::send::<2, 0, Return<5>>(), g::send::<1, 0, Return<3>>()),
                ),
            ),
        ),
    );
    let choice = g::route(
        g::seq(
            g::send::<1, 2, Loan<5>>(),
            g::seq(
                g::send::<2, 1, Return<4>>(),
                g::seq(g::send::<3, 4, Request>(), finish),
            ),
        ),
        g::seq(
            g::send::<1, 2, OtherLoan>(),
            g::seq(
                g::send::<2, 1, Return<4>>(),
                g::seq(g::send::<3, 4, OtherRequest>(), finish),
            ),
        ),
    );
    g::seq(prefix, g::seq(initial, g::seq(old, choice)))
}

pub(crate) const CHOICE_HEADS: [usize; 3] = [3, 20, 37];
pub(crate) const CHOICE_LATER: [usize; 3] = [10, 27, 44];
pub(crate) const CHOICE_DEPARTURES: [usize; 3] = [8, 25, 42];

fn initial_choice_branch<const LABEL: u8>() -> impl Projectable + Copy {
    type Initial<const L: u8, const R: u8> = g::Msg<L, Endpoint<'static, R>>;
    let initial = g::seq(
        g::send::<0, 2, Initial<LABEL, 4>>(),
        g::seq(
            g::send::<0, 1, Initial<LABEL, 5>>(),
            g::send::<0, 1, Initial<LABEL, 3>>(),
        ),
    );
    let old = g::seq(
        g::send::<3, 4, Request>(),
        g::seq(
            g::send::<1, 2, Loan<5>>(),
            g::seq(
                g::send::<4, 5, Work>(),
                g::seq(g::send::<2, 3, Reply>(), g::send::<2, 1, OldReturn>()),
            ),
        ),
    )
    .roll();
    let finish = g::seq(
        g::send::<1, 2, Loan<4>>(),
        g::seq(
            g::send::<4, 5, Work>(),
            g::seq(
                g::send::<2, 3, Reply>(),
                g::par(
                    g::send::<2, 0, Return<4>>(),
                    g::par(g::send::<2, 0, Return<5>>(), g::send::<1, 0, Return<3>>()),
                ),
            ),
        ),
    );
    g::seq(
        initial,
        g::seq(
            old,
            g::seq(
                g::send::<1, 2, Loan<5>>(),
                g::seq(
                    g::send::<2, 1, Return<4>>(),
                    g::seq(g::send::<3, 4, Request>(), finish),
                ),
            ),
        ),
    )
}

pub(crate) fn three_initial_choices() -> impl Projectable + Copy {
    g::route(
        initial_choice_branch::<180>(),
        g::route(
            initial_choice_branch::<181>(),
            initial_choice_branch::<182>(),
        ),
    )
}
