//! Complete raw restoration evidence for one foreign wire origin.
//!
//! The cuts03 source/transport proof derives local receiver custody from this
//! complete catalogue, real return history, existing payload leases and FIFO.
//! Every arm is checked here. No selected first return or shared visit number
//! stands for the affine carrier's actual occurrence.

use super::{Body, Checker, Context, EndpointKey, Payload, Scope, Source};

const G_RECEIPT: u8 = 1;
const G_RETURN: u8 = 2;
const R_RECEIPT: u8 = 4;
const R_RETURN: u8 = 8;

impl<const E: usize> Checker<'_, E> {
    const fn raw_transfer(&self, event: usize, key: EndpointKey) -> bool {
        matches!(self.message_at(event).payload,
            Payload::Endpoint(payload) if payload.same(key))
    }

    const fn restoration_actors_fixed(&self, key: EndpointKey) -> bool {
        let role = key.role as usize;
        let mut at = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let event = self.transfer_events[at] as usize;
            at += 1;
            if self.raw_transfer(event, key)
                && (self.events[event].sender.0 >= 256 || self.events[event].receiver.0 >= 256)
            {
                return false;
            }
        }
        true
    }

    // Exact source ancestors supply identical route paths and membership in
    // every roll. In this same tree, an outside roll cannot reset one of those
    // ancestors; a containing roll either contains each route or lies within
    // it. These are SourceOrderGroup's outsideChoicesStay and
    // retainedChoicesCovered checks, not projected integer-range assumptions.
    const fn restoration_context(source: &Source<'_>, start: usize, rows: &[usize]) -> bool {
        let end = start + source.event_count();
        match source {
            Source::Send(_) => true,
            Source::Seq(left, right, _) | Source::Par(left, right, _) => {
                Self::restoration_context(left, start, rows)
                    && Self::restoration_context(right, start + left.event_count(), rows)
            }
            Source::Route { left, right, .. } => {
                let split = start + left.event_count();
                let mut at = 1;
                let first = if rows[0] < start || rows[0] >= end {
                    0
                } else if rows[0] < split {
                    1
                } else {
                    2
                };
                while at < rows.len() {
                    let side = if rows[at] < start || rows[at] >= end {
                        0
                    } else if rows[at] < split {
                        1
                    } else {
                        2
                    };
                    if side != first {
                        return false;
                    }
                    at += 1;
                }
                Self::restoration_context(left, start, rows)
                    && Self::restoration_context(right, split, rows)
            }
            Source::Roll(inner, _) => {
                let inside = start <= rows[0] && rows[0] < end;
                let mut at = 1;
                while at < rows.len() {
                    if (start <= rows[at] && rows[at] < end) != inside {
                        return false;
                    }
                    at += 1;
                }
                Self::restoration_context(inner, start, rows)
            }
        }
    }

    const fn restoration_group(&self, rows: &[usize]) -> bool {
        let mut first = 0;
        while first < rows.len() {
            let mut later = first + 1;
            while later < rows.len() {
                if !self.before(rows[first], rows[later]) {
                    return false;
                }
                later += 1;
            }
            first += 1;
        }
        Self::restoration_context(self.root, 0, rows)
    }

    const fn restoration_opposite_arms(&self, first: usize, second: usize) -> bool {
        let mut route = self.event_scopes[first].0;
        while route != 0 {
            let (scope, parent, _) = self.scopes[route as usize];
            if scope.start as usize <= second
                && second < scope.stop as usize
                && (first < scope.split as usize) != (second < scope.split as usize)
            {
                return true;
            }
            route = parent;
        }
        false
    }

    const fn restoration_return(
        &self,
        incoming: usize,
        key: EndpointKey,
        (actor, owner): (u8, u8),
    ) -> Option<usize> {
        let message = self.message_at(incoming);
        let role = key.role as usize;
        let mut at = self.first_role_transfer(role, incoming + 1);
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let event = self.transfer_events[at] as usize;
            at += 1;
            let returned = self.message_at(event);
            if self.raw_transfer(event, key)
                && self.events[event].sender.0 == actor as u16
                && self.events[event].receiver.0 == owner as u16
                && returned.from.same(message.to)
                && returned.to.same(message.from)
                && self.restoration_group(&[incoming, event])
            {
                return Some(event);
            }
        }
        None
    }

    // The real carrier's every departure is covered, including final handoffs
    // to actors other than the restoration actor. An earlier static row is
    // never treated as a completed occurrence of the required current return.
    const fn dose_return_precedes_departures(
        &self,
        resource: EndpointKey,
        owner: u8,
        loan: usize,
        returned: usize,
    ) -> bool {
        let role = resource.role as usize;
        let mut at = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let departure = self.transfer_events[at] as usize;
            at += 1;
            let pair = self.events[departure];
            if self.raw_transfer(departure, resource)
                && pair.sender.0 == owner as u16
                && pair.receiver.0 != owner as u16
                && !self.before(returned, departure)
                && !self.restoration_opposite_arms(loan, departure)
            {
                return false;
            }
        }
        true
    }

    const fn nested_resource_receipt(
        &self,
        resource: EndpointKey,
        (actor, owner): (u8, u8),
        incoming: usize,
        returned: usize,
    ) -> Option<usize> {
        let message = self.message_at(incoming);
        let role = resource.role as usize;
        let first = self.transfer_offsets[role];
        let mut at = self.first_role_transfer(role, incoming);
        while at > first {
            at -= 1;
            let event = self.transfer_events[at] as usize;
            let received = self.message_at(event);
            if self.raw_transfer(event, resource)
                && self.events[event].sender.0 == owner as u16
                && self.events[event].receiver.0 == actor as u16
                && received.from.same(message.from)
                && received.to.same(message.to)
                && self.restoration_group(&[event, incoming, returned])
            {
                return Some(event);
            }
        }
        None
    }

    const fn complete_restoration_catalogue(
        &self,
        resource: EndpointKey,
        carrier: EndpointKey,
        (actor, owner): (u8, u8),
    ) -> bool {
        if !self.restoration_actors_fixed(resource) || !self.restoration_actors_fixed(carrier) {
            return false;
        }
        let mut catalogue = [0u8; E];
        let mut found = false;
        let role = carrier.role as usize;
        let mut at = self.transfer_offsets[role];
        let stop = self.transfer_offsets[role + 1];
        while at < stop {
            let incoming = self.transfer_events[at] as usize;
            at += 1;
            if !self.raw_transfer(incoming, carrier)
                || self.events[incoming].receiver.0 != actor as u16
            {
                continue;
            }
            found = true;
            if self.events[incoming].sender.0 != owner as u16 {
                return false;
            }
            let Some(returned) = self.restoration_return(incoming, carrier, (actor, owner)) else {
                return false;
            };
            if catalogue[incoming] & G_RECEIPT != 0 || catalogue[returned] & G_RETURN != 0 {
                return false;
            }
            catalogue[incoming] |= G_RECEIPT;
            catalogue[returned] |= G_RETURN;
            if self.message_at(incoming).from.same(resource) {
                if !self.dose_return_precedes_departures(resource, owner, incoming, returned) {
                    return false;
                }
                continue;
            }
            let Some(received_r) =
                self.nested_resource_receipt(resource, (actor, owner), incoming, returned)
            else {
                return false;
            };
            let Some(returned_r) = self.restoration_return(received_r, resource, (actor, owner))
            else {
                return false;
            };
            if !self.restoration_group(&[received_r, incoming, returned, returned_r])
                || catalogue[received_r] & R_RECEIPT != 0
                || catalogue[returned_r] & R_RETURN != 0
            {
                return false;
            }
            catalogue[received_r] |= R_RECEIPT;
            catalogue[returned_r] |= R_RETURN;
        }
        // Literal all-raw partitions. Intra-actor transfers also have both
        // boundaries and cannot be silently skipped. Full keys, never just
        // role indexes, decide whether each source transfer belongs here.
        let mut event = self.first_transfer as usize;
        while event < self.events.len() {
            let pair = self.events[event];
            let mut expected = 0;
            if self.raw_transfer(event, carrier) {
                if pair.receiver.0 == actor as u16 {
                    expected |= G_RECEIPT;
                }
                if pair.sender.0 == actor as u16 {
                    expected |= G_RETURN;
                }
            } else if self.raw_transfer(event, resource) {
                if pair.receiver.0 == actor as u16 {
                    expected |= R_RECEIPT;
                }
                if pair.sender.0 == actor as u16 {
                    expected |= R_RETURN;
                }
            }
            if catalogue[event] != expected {
                return false;
            }
            event = self.next_transfer[event] as usize;
        }
        found
    }

    const fn carrier_moves_in_body(&self, body: &Body<'_>, carrier: EndpointKey) -> bool {
        let role = carrier.role as usize;
        let mut at = self.first_role_transfer(role, body.start);
        let stop = self.transfer_offsets[role + 1];
        let end = body.start + body.source.event_count();
        while at < stop {
            let event = self.transfer_events[at] as usize;
            if event >= end {
                break;
            }
            if self.raw_transfer(event, carrier) {
                return true;
            }
            at += 1;
        }
        false
    }

    pub(super) const fn custody_guarded_origin(
        &self,
        body: &Body<'_>,
        owner: u8,
        event: usize,
        path: &Context<'_>,
    ) -> Result<bool, Scope> {
        let message = self.message_at(event);
        let pair = self.events[event];
        if !matches!(message.payload, Payload::Wire { .. })
            || !message.to.same(body.key)
            || message.from.same(body.key)
            || pair.sender.0 >= 256
            || pair.receiver.0 != owner as u16
            || pair.sender.0 == owner as u16
            || !self.root.transfers(message.from)
            || self.carrier_moves_in_body(body, message.from)
        {
            return Ok(false);
        }
        let actor = pair.sender.0 as u8;
        match self.entry_owner(body, message.from, path) {
            Ok(entry) if entry == actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        // The complete chronology begins with no local R or G custody.
        // Resolve both actual initial owners; endpoint role is not an owner.
        match self.owner(body.key, 0, path) {
            Ok(initial) if initial != actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        match self.owner(message.from, 0, path) {
            Ok(initial) if initial != actor => (),
            Ok(_) => return Ok(false),
            Err(scope) => return Err(scope),
        }
        Ok(self.complete_restoration_catalogue(body.key, message.from, (actor, owner)))
    }
}
