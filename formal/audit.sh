#!/bin/sh
# Builds the formal development and fails if a theorem that we rely on is missing, says something else than
# Statements.lean, or rests on an unfinished proof or on an axiom outside Lean's standard three.
# `leanchecker` gives every declaration to the kernel again, so a proof that got around it is found too.
# Prints the inventory that SOUNDNESS.md refers to.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b' Troth/*.lean Troth.lean Main.lean Statements.lean; then
  echo "audit: forbidden word above" >&2; exit 1
fi
lake build
for f in Troth/*.lean; do echo "Troth.$(basename "$f" .lean)"; done | xargs -P 4 -n 1 lake env leanchecker
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
theorems="verified_sound verified_total type_safety erasure Cert.check_sound Fn.obs_sound wp_safe"
{ cat Statements.lean; for t in $theorems; do echo "#print axioms Troth.$t"; done; } > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" > "$tmp/out" || { cat "$tmp/out"; echo "audit: a statement has changed" >&2; exit 1; }
cat "$tmp/out"
for t in $theorems; do
  grep -q "@Troth.$t\$" Statements.lean || { echo "audit: $t isn't in Statements.lean" >&2; exit 1; }
done
[ "$(grep -c 'depends on axioms\|does not depend' "$tmp/out")" -eq "$(echo $theorems | wc -w)" ] || { echo "audit: a theorem is missing" >&2; exit 1; }
if sed 's/.*axioms: \[//; s/\]//; /does not depend/d' "$tmp/out" | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound'; then
  echo "audit: unexpected axiom above" >&2; exit 1
fi
echo "audit: ok"
