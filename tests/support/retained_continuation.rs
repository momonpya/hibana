// Keep the actual consumer regression available to focused native/Miri gates
// without rebuilding every unrelated library test.
#[path = "../../src/g/role_projection/tests/retained_continuation.rs"]
mod retained_continuation;
