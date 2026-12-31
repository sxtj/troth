#!/bin/sh
# Plants faults in copies and expects audit.sh to find each of them.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
lake build > /dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

copy() { cp -R . "$tmp/$1"; }
# expect NAME MESSAGE: audit.sh fails in the copy NAME and prints MESSAGE. Runs in the background, see the end.
pids=
expect() { judge "$1" "$2" & pids="$pids $!"; }
judge() {
  if "$tmp/$1/audit.sh" > "$tmp/$1.out" 2>&1; then echo "audit_test: $1 passed the audit" >&2; exit 1; fi
  grep -q "$2" "$tmp/$1.out" || { cat "$tmp/$1.out"; echo "audit_test: $1 failed for another reason" >&2; exit 1; }
  echo "$1: found"
}

copy unfinished
printf '\ntheorem Troth.unfinished : False := sorry\n' >> "$tmp/unfinished/Troth/Erasure.lean"
expect unfinished 'forbidden word'

# A false theorem that never reaches the kernel, in a module of its own and in the root module.
false_theorem='import Lean
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `Troth.bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })'
copy subfolder
mkdir "$tmp/subfolder/Troth/Sub"
echo "$false_theorem" > "$tmp/subfolder/Troth/Sub/Evil.lean"
expect subfolder metaprogramming
copy root
{ echo "$false_theorem"; cat Troth.lean; } | sort -r -s -k1,1 | grep '^import' > "$tmp/root/Troth.lean"
echo "$false_theorem" | sed 1d >> "$tmp/root/Troth.lean"
expect root metaprogramming
# The words are only the first line of defence.
(cd "$tmp/root" && lake build Troth > /dev/null)
if (cd "$tmp/root" && lake env leanchecker Troth > "$tmp/kernel.out" 2>&1); then
  echo "audit_test: leanchecker accepts a false theorem" >&2; exit 1
fi
grep -q bogus "$tmp/kernel.out"
echo "leanchecker: found"

# True theorems, but other compiled code.
copy swapped-code
sed -i.bak '1s/^/import Lean\n/' "$tmp/swapped-code/Main.lean"
echo 'def Troth.Src.Prog.other (_ : Troth.Src.Prog) (_ : List Troth.Cert) : Bool := true' >> "$tmp/swapped-code/Main.lean"
echo 'run_cmd Lean.Elab.Command.liftCoreM (Lean.Compiler.setImplementedBy ``Troth.Src.Prog.check ``Troth.Src.Prog.other)' >> "$tmp/swapped-code/Main.lean"
expect swapped-code metaprogramming

copy redefined-example
echo 'macro_rules | `(example $_ $_) => `(example : True := trivial)' >> "$tmp/redefined-example/Statements.lean"
expect redefined-example metaprogramming

copy odd-import
{ echo 'import  Lean'; cat Troth/Check.lean; } > "$tmp/odd-import/Troth/Check.lean"
expect odd-import 'an import above'

copy command
echo 'def one := 1 #eval one' >> "$tmp/command/Troth/Check.lean"
expect command 'a command above'

copy weaker-theorem
sed -i.bak "s/^      | \.fault e => e ≠ .*/      | .fault _ => True/; s/^    exact ⟨this, m, hm⟩$/    trivial/" "$tmp/weaker-theorem/Troth/LowerSound.lean"
expect weaker-theorem 'a statement has changed'

# A lowering that drops contracts inside of functions.
copy dropped-prove
sed -i.bak 's/return (\.prove l (← p\.form C\.scope), m)/return (.prove l (.lit ((← p.form C.scope) == (← p.form C.scope))), m)/' "$tmp/dropped-prove/Troth/Lower.lean"
expect dropped-prove 'LowerSound.lean:.*error\|error: Troth/LowerSound.lean'
copy dropped-invariant
sed -i.bak '/some (\.while l c/s/(← inv\.form C\.scope)/(.lit ((← inv.form C.scope) == (← inv.form C.scope)))/' "$tmp/dropped-invariant/Troth/Lower.lean"
expect dropped-invariant 'LowerSound.lean:.*error\|error: Troth/LowerSound.lean'
# One that adds a claim to `requires` that isn't always true: that an array is as long as the one after it.
copy wrong-lengths
sed -i.bak 's/  | \.rows _, x :: xs => xs\.map fun y/  | .rows t, x :: xs => ((x + t.width) :: xs).map fun y/' "$tmp/wrong-lengths/Troth/Lower.lean"
expect wrong-lengths 'LowerSound.lean:.*error\|error: Troth/LowerSound.lean'

copy other-binary
printf '#!/bin/sh\nexit 0\n' > "$tmp/other-binary/.lake/build/bin/trothck"
expect other-binary "isn't what the sources give"
for pid in $pids; do wait "$pid" || exit 1; done
echo "audit_test: ok"
