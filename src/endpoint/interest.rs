//! Static message-contract sets for incoming and send-preview interest.

mod sealed {
    pub trait MessageSet {
        fn matches(label: u8, payload_kind: u8, payload_value: u32) -> bool;
    }
}

/// A sealed finite set of message types used by
/// [`crate::Endpoint::offer_incoming_for`], [`crate::Endpoint::offer_incoming_except`]
/// and [`crate::Endpoint::offer_with_send`].
///
/// Implemented for a single [`crate::g::Message`], `()`, and tuples of one
/// through sixteen message types. Matching uses the logical label and exact payload schema,
/// including the delegated resource of an Endpoint payload. A set carries
/// no run-time data, callback, protocol state or permission.
pub trait MessageSet: sealed::MessageSet {}

impl<Message: crate::g::Message> sealed::MessageSet for Message {
    #[inline]
    fn matches(label: u8, payload_kind: u8, payload_value: u32) -> bool {
        label == Message::LOGICAL_LABEL
            && payload_kind == crate::global::payload_kind::<Message>().kind_bits()
            && payload_value == crate::global::payload_kind::<Message>().encoded_value()
    }
}
impl<Message: crate::g::Message> MessageSet for Message {}

impl sealed::MessageSet for () {
    fn matches(_: u8, _: u8, _: u32) -> bool {
        false
    }
}
impl MessageSet for () {}

macro_rules! message_tuples {
    ($(($($message:ident),+)),+ $(,)?) => {
        $(
            impl<$($message: crate::g::Message),+> sealed::MessageSet for ($($message,)+) {
                #[inline]
                fn matches(label: u8, payload_kind: u8, payload_value: u32) -> bool {
                    false $(|| (label == $message::LOGICAL_LABEL
                        && payload_kind == crate::global::payload_kind::<$message>().kind_bits()
                        && payload_value == crate::global::payload_kind::<$message>().encoded_value()))+
                }
            }
            impl<$($message: crate::g::Message),+> MessageSet for ($($message,)+) {}
        )+
    };
}

message_tuples!(
    (A),
    (A, B),
    (A, B, C),
    (A, B, C, D),
    (A, B, C, D, E),
    (A, B, C, D, E, F),
    (A, B, C, D, E, F, G),
    (A, B, C, D, E, F, G, H),
    (A, B, C, D, E, F, G, H, I),
    (A, B, C, D, E, F, G, H, I, J),
    (A, B, C, D, E, F, G, H, I, J, K),
    (A, B, C, D, E, F, G, H, I, J, K, L),
    (A, B, C, D, E, F, G, H, I, J, K, L, M),
    (A, B, C, D, E, F, G, H, I, J, K, L, M, N),
    (A, B, C, D, E, F, G, H, I, J, K, L, M, N, O),
    (A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P),
);

#[inline]
pub(super) fn matches<Messages: MessageSet>(label: u8, payload: crate::eff::EventPayload) -> bool {
    // The existing kind/value encoding is injective for real EventPayload
    // values. Keep its private type out of the sealed public supertrait.
    <Messages as sealed::MessageSet>::matches(label, payload.kind_bits(), payload.encoded_value())
}

#[inline]
pub(super) fn not_matches<Messages: MessageSet>(
    label: u8,
    payload: crate::eff::EventPayload,
) -> bool {
    !matches::<Messages>(label, payload)
}
