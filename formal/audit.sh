#!/bin/sh
# Builds the formal development and fails if a theorem that we rely on uses an unfinished proof or
# an axiom outside Lean's standard three. Prints the inventory that SOUNDNESS.md refers to.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b' Troth/*.lean Troth.lean Main.lean; then
  echo "audit: forbidden word above" >&2; exit 1
fi
lake build
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
theorems="verified_sound verified_total type_safety erasure Cert.check_sound Fn.obs_sound wp_safe"
{ echo 'import Troth'; for t in $theorems; do echo "#print axioms Troth.$t"; done; } > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/out"
[ "$(grep -c 'depends on axioms\|does not depend' "$tmp/out")" -eq "$(echo $theorems | wc -w)" ] || { echo "audit: a theorem is missing" >&2; exit 1; }
if sed 's/.*axioms: \[//; s/\]//; /does not depend/d' "$tmp/out" | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound'; then
  echo "audit: unexpected axiom above" >&2; exit 1
fi
echo "audit: ok"
