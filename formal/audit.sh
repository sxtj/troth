#!/bin/sh
# Builds the formal development from its sources and fails if a theorem that we rely on is missing, says something
# else than Statements.lean, or rests on an unfinished proof or on an axiom outside Lean's standard three.
# `leanchecker` gives every declaration to the kernel again, so a proof that got around it is found too.
# Prints the inventory that SOUNDNESS.md refers to. This guards against mistakes. Somebody who may change
# these files can still get around it, for example through the lakefile, so changes to them need a reader.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
fail() { echo "audit: $1" >&2; exit 1; }
sources=$(find . -name .lake -prune -o -name '*.lean' -print | sort)
# Unfinished or unchecked proofs, and compiled code that differs from what the theorems are about.
if grep -nwE 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp' $sources; then
  fail "forbidden word above"
fi
# Code that runs while Lean compiles, or that changes what the text of a proof or a statement means.
if grep -nwE 'import Lean|import all|set_option|run_[a-z]+|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|notation|infix|infixl|infixr|prefix|postfix|initialize|builtin_initialize|setImplementedBy' $sources; then
  fail "metaprogramming above"
fi
# Lists of words miss things, so only our own modules may be imported, and no command may start with `#`.
if grep -nw 'import' $sources | grep -vE '^[^:]*:[0-9]+:import Troth(\.[A-Za-z]+)?$'; then
  fail "metaprogramming: an import above"
fi
if grep -nE '#[[:alpha:]]' $sources; then
  fail "metaprogramming: a command above"
fi

# A build from scratch, because `lake` trusts what it finds in .lake.
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/formal"
tar -cf - --exclude .lake . | tar -xf - -C "$tmp/formal"
(cd "$tmp/formal" && lake build)
lake build > /dev/null
cmp .lake/build/bin/trothck "$tmp/formal/.lake/build/bin/trothck" || fail "trothck isn't what the sources give"

cd "$tmp/formal"
echo $sources | tr ' ' '\n' | grep -vx './Statements.lean' | sed 's|^\./||; s|\.lean$||; s|/|.|g' |
  xargs -P "${AUDIT_JOBS:-4}" -n 1 lake env leanchecker
theorems="Src.runFn_mono Src.source_sound Src.source_claims Src.source_total Src.source_run Src.serve_sound Src.serve_exact Src.serve_total Src.linked_enough verified_sound verified_claims verified_total type_safety erasure Cert.check_sound Fn.obs_sound wp_safe"
{ cat Statements.lean; for t in $theorems; do echo "#print axioms Troth.$t"; done; } > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" > "$tmp/out" || { cat "$tmp/out"; fail "a statement has changed"; }
cat "$tmp/out"
for t in $theorems; do
  grep -q "@Troth.$t\$" Statements.lean || fail "$t isn't in Statements.lean"
done
[ "$(grep -c 'depends on axioms\|does not depend' "$tmp/out")" -eq "$(echo $theorems | wc -w)" ] || fail "a theorem is missing"
if sed 's/.*axioms: \[//; s/\]//; /does not depend/d' "$tmp/out" | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound'; then
  fail "unexpected axiom above"
fi
echo "audit: ok"
