#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
scratch="$(mktemp -d "${TMPDIR:-/tmp}/hibana-implementation-proofs.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
rustc +"${TOOLCHAIN:-stable}" --edition=2024 -D warnings -O \
  "$ROOT/.github/ci-tests/implementation_proofs.rs" -o "$scratch/run"
"$scratch/run" "$ROOT" "$scratch"

# The owner and a logical resource view use the same immutable actor image.
# Regenerate actual commits through both views and audit that same image/source.
(
  source "$ROOT/.github/scripts/repo_rustflags.sh"
  hibana_enable_repo_tests_cfg
  export HIBANA_ACTOR_SHARING_PROOF="$scratch/ActorSharingEndpoint.lean"
  CARGO_BUILD_JOBS=1 cargo +"${TOOLCHAIN:-stable}" test --locked --manifest-path "$ROOT/Cargo.toml" \
    --lib g::role_projection::tests::actor_sharing::actor_sharing_keeps_endpoint_progress_independent_between_sessions \
    -- --exact --test-threads=1
  export ELAN_TOOLCHAIN="$(cat "$ROOT/proofs/lean/lean-toolchain")"
  export LEAN_BIN="$(elan which lean)"
  export LEAN_PATH="$ROOT/proofs/lean/.lake/build/lib/lean"
  bash "$ROOT/.github/scripts/lib/supplemental_proofs_tool.sh" module "$HIBANA_ACTOR_SHARING_PROOF"
)

# Bind coowned controller heads and the conservative selected-arm exclusion
# scan to actual sealed source/actor bytes. The active Lean models separately
# prove current-owner authority and that the new wait gains no admitted row.
(
  source "$ROOT/.github/scripts/repo_rustflags.sh"
  hibana_enable_repo_tests_cfg
  CARGO_BUILD_JOBS=1 cargo +"${TOOLCHAIN:-stable}" test --locked --manifest-path "$ROOT/Cargo.toml" \
    --lib g::role_projection::tests::coowned_controller::coowned_controller_heads_export_actual_source_and_image \
    -- --exact --test-threads=1
  export ELAN_TOOLCHAIN="$(cat "$ROOT/proofs/lean/lean-toolchain")"
  export LEAN_BIN="$(elan which lean)"
  export LEAN_PATH="$ROOT/proofs/lean/.lake/build/lib/lean"
  bash "$ROOT/.github/scripts/lib/supplemental_proofs_tool.sh" module \
    "$ROOT/target/lean-proof/CoownedControllerGenerated.lean"
)

# A completed nonrepeating continuation cannot discharge a current source
# predecessor after an earlier roll restarts. Keep the same real Endpoint
# Future through all cuts and audit fresh source/image/actor observations.
(
  source "$ROOT/.github/scripts/repo_rustflags.sh"
  hibana_disable_repo_tests_cfg
  export RUSTFLAGS="${RUSTFLAGS:+${RUSTFLAGS} }--cfg hibana_generated_protocols"
  export HIBANA_GENERATED_PROTOCOL_SHAPES="$ROOT/tests/support/retained_continuation.rs"
  generated="$ROOT/target/lean-proof/retained-continuation"
  for visit in first repeated; do
    rm -f "$generated/$visit"/RetainedContinuation*.lean \
      "$generated/$visit"/RetainedContinuation*.olean
  done
  CARGO_BUILD_JOBS=1 cargo +"${TOOLCHAIN:-stable}" test --locked --manifest-path "$ROOT/Cargo.toml" \
    --lib endpoint::generated_protocol_shapes::retained_continuation:: -- --test-threads=1
  export ELAN_TOOLCHAIN="$(cat "$ROOT/proofs/lean/lean-toolchain")"
  export LEAN_BIN="$(elan which lean)"
  export LEAN_PATH="$ROOT/proofs/lean/.lake/build/lib/lean"
  for visit in first repeated; do
    # Compile kernel reductions before loading declaration-audit metadata.
    # Each new object is then audited with the same whole-module axiom guard.
    for module in Inputs Pending Ready Generated; do
      LEAN_PATH="$generated/$visit:$LEAN_PATH" \
        bash "$ROOT/.github/scripts/lib/supplemental_proofs_tool.sh" module-serial \
        "$generated/$visit/RetainedContinuation$module.lean" \
        "$generated/$visit/RetainedContinuation$module.olean"
    done
  done
)

observations="$scratch/alternate-visit-polls.txt"
: > "$observations"
HIBANA_VISIT_WAIT_OBSERVATIONS="$observations" CARGO_BUILD_JOBS=1 \
  cargo +"${TOOLCHAIN:-stable}" test --locked --manifest-path "$ROOT/Cargo.toml" \
  --test nested_parallel_reentry alternate_visit -- --test-threads=1
HIBANA_VISIT_WAIT_OBSERVATIONS="$observations" CARGO_BUILD_JOBS=1 \
  cargo +"${TOOLCHAIN:-stable}" test --locked --manifest-path "$ROOT/Cargo.toml" \
  --test route_branch_send a_fresh_send_can_wait_for_a_choice_that_skips_its_own_predecessor -- --exact
ELAN_TOOLCHAIN="$(cat "$ROOT/proofs/lean/lean-toolchain")" \
  LEAN_PATH="$scratch:$ROOT/proofs/lean/.lake/build/lib/lean" \
  lean -DwarningAsError=true --run "$ROOT/.github/ci-tests/alternate_visit_wait.lean" "$observations"

# Compare the two actor-local write counts with the source-derived reset on
# the same public Endpoint calls, including the independently retained child.
(
  source "$ROOT/.github/scripts/repo_rustflags.sh"
  hibana_disable_repo_tests_cfg
  export RUSTFLAGS="${RUSTFLAGS:+${RUSTFLAGS} }--cfg hibana_generated_protocols"
  export HIBANA_GENERATED_PROTOCOL_SHAPES="$ROOT/tests/support/lean_proofs.rs"
  export HIBANA_REENTRY_WRITE_PROOF="$scratch/RetainedChildWrites.lean"
  CARGO_BUILD_JOBS=1 cargo +"${TOOLCHAIN:-stable}" test --locked --manifest-path "$ROOT/Cargo.toml" \
    --lib endpoint::generated_protocol_shapes::retained_child::a_parent_reset_counts_the_actual_credited_child_writes -- --exact
  ELAN_TOOLCHAIN="$(cat "$ROOT/proofs/lean/lean-toolchain")" \
    LEAN_PATH="$ROOT/proofs/lean/.lake/build/lib/lean" \
    lean -j1 -D Elab.async=false -DwarningAsError=true "$HIBANA_REENTRY_WRITE_PROOF"
)

bash "$ROOT/proofs/refinement/receive/check.sh"


# Complete all-raw restoration groups and the actual custody/retirement cut.
# Its immutable source chain has a separate exact inventory and whole-module
# audit; the established static model inventory remains unchanged.
bash "$ROOT/proofs/supplemental/foreign-receiver/check.sh"

# Retain an adjacent saved input under the same exact join guard, including
# branches whose selected local body is empty. Audit the proof for the exact
# production interval transformation; the source-order validator stays intact.
bash "$ROOT/proofs/supplemental/join-prefix/check.sh"
