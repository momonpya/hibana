fn actual_validation_publication(
    state: &core::cell::Cell<Vec<u8>>,
) -> Result<hibana::runtime::resolver::DecisionArm, hibana::runtime::resolver::ResolverError> {
    use hibana::runtime::resolver::{DecisionArm, ResolverError};
    // The sole writer retains the actual bytes after ValidationPublished.
    // Freshness remains the received request's existing semantic check.
    let publication = state.take();
    let available = !publication.is_empty();
    state.set(publication);
    if available {
        Ok(DecisionArm::Left)
    } else {
        Err(ResolverError::unavailable())
    }
}
