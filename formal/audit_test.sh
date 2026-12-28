#!/bin/sh
# Plants a false proof, a weaker theorem and an unfinished proof in copies, and expects audit.sh to fail.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
lake build > /dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

# expect NAME MESSAGE: audit.sh fails in the copy NAME and prints MESSAGE.
expect() {
  if "$tmp/$1/audit.sh" > "$tmp/$1.out" 2>&1; then echo "audit_test: $1 passed the audit" >&2; exit 1; fi
  grep -q "$2" "$tmp/$1.out" || { cat "$tmp/$1.out"; echo "audit_test: $1 failed for another reason" >&2; exit 1; }
  echo "$1: found"
}
copy() { cp -R . "$tmp/$1"; }

copy skipped-kernel
cat >> "$tmp/skipped-kernel/Troth/Erasure.lean" <<'L'

open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `Troth.bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
L
sed -i.bak '1s/^/import Lean\n/' "$tmp/skipped-kernel/Troth/Erasure.lean"
expect skipped-kernel bogus

copy weaker-theorem
sed -i.bak 's/^    | \.fault _ => False := by$/    | .fault _ => True := by/' "$tmp/weaker-theorem/Troth/Check.lean"
sed -i.bak 's/^  exact wp_safe hP hV hf hv hreq n$/  have := wp_safe hP hV hf hv hreq n; split <;> simp_all/' "$tmp/weaker-theorem/Troth/Check.lean"
expect weaker-theorem 'a statement has changed'

copy unproved
cat >> "$tmp/unproved/Troth/Erasure.lean" <<'L'

theorem Troth.unfinished : False := sorry
L
expect unproved 'forbidden word'
echo "audit_test: ok"
