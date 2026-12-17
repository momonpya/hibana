#!/usr/bin/env bash
set -euo pipefail
bundle="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$bundle/../../.." && pwd)"
export ELAN_TOOLCHAIN="$(cat "$root/proofs/lean/lean-toolchain")"
export LEAN_BIN="$(elan which lean)"
mkdir -p "$root/target/lean-proof"
output="$(mktemp -d "$root/target/lean-proof/join-prefix.XXXXXX")"
printf '%s\n' "$output" > "$root/target/lean-proof/join-prefix-last-run.txt"
(cd "$bundle" && shasum -a 256 -c sources.sha256)
(cd "$root" && shasum -a 256 -c "$bundle/rust-sources.sha256")
for module in InheritedJoinPrefix UnconditionalJoinPrefix GuardedInheritedPrefix; do
  cp "$bundle/$module.lean" "$output/$module.lean"
  bash "$root/.github/scripts/lib/supplemental_proofs_tool.sh" module \
    "$output/$module.lean" "$output/$module.olean"
done
(cd "$bundle" && shasum -a 256 -c sources.sha256)
(cd "$root" && shasum -a 256 -c "$bundle/rust-sources.sha256")
printf 'INHERITED_JOIN_PREFIX_PASS compiled_axioms=0\n'
