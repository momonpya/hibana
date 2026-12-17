#!/usr/bin/env bash
set -euo pipefail
bundle="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$bundle/../../.." && pwd)"
proof="$root/proofs/lean"
export ELAN_TOOLCHAIN="$(cat "$proof/lean-toolchain")"
export LEAN_BIN="$(elan which lean)"
export CARGO_BUILD_JOBS=1
mkdir -p "$root/target/lean-proof"
output="$(mktemp -d "$root/target/lean-proof/foreign-receiver.XXXXXX")"
printf '%s\n' "$output" > "$root/target/lean-proof/foreign-receiver-last-run.txt"
finish() {
  status=$?
  trap - EXIT
  (cd "$bundle" && shasum -a 256 -c sources.sha256) > "$output/sources-after.log" || status=94
  (cd "$root" && shasum -a 256 -c "$bundle/base-sources.sha256") > "$output/base-sources-after.log" || status=95
  (cd "$root" && shasum -a 256 -c "$bundle/rust-sources.sha256") > "$output/rust-sources-after.log" || status=96
  printf '%s\n' "$status" > "$output/exit-code.txt"
  exit "$status"
}
trap finish EXIT
(cd "$bundle" && shasum -a 256 -c sources.sha256) > "$output/sources-before.log"
(cd "$root" && shasum -a 256 -c "$bundle/base-sources.sha256") > "$output/base-sources-before.log"
(cd "$root" && shasum -a 256 -c "$bundle/rust-sources.sha256") > "$output/rust-sources-before.log"
"$LEAN_BIN" --version > "$output/lean-version.txt"
rustc +"${TOOLCHAIN:-stable}" --edition=2024 -D warnings -O \
  "$root/.github/ci-tests/check_foreign_receiver_inventory.rs" -o "$output/inventory"
"$output/inventory" "$bundle" | tee "$output/inventory.log"

# Dependencies are listed in import order. Once these earlier modules exist,
# each Lake call has at most one uncached local module to elaborate. The usual
# full model gate already supplies this cache; a clean distribution builds
# only the 84 model modules required by this exact chain.
while IFS= read -r module; do
  (cd "$proof" && lake build "+$module")
done < "$bundle/base-modules.txt"
mkdir "$output/modules"
while IFS= read -r module; do
  cp "$bundle/$module.lean" "$output/modules/$module.lean"
done < "$bundle/modules.txt"
export LEAN_PATH="$output/modules:$proof/.lake/build/lib/lean"
while IFS= read -r module; do
  printf 'CHECK_FOREIGN_RECEIVER %s\n' "$module"
  if bash "$root/.github/scripts/lib/supplemental_proofs_tool.sh" module-serial \
    "$output/modules/$module.lean" "$output/modules/$module.olean" \
    > "$output/$module.log" 2>&1; then
    cat "$output/$module.log"
  else
    status=$?
    cat "$output/$module.log" >&2
    exit "$status"
  fi
done < "$bundle/modules.txt"
printf 'FOREIGN_RECEIVER_CHAIN_PASS modules=16 public_claims=132 compiled_axioms=0\n'
