#!/bin/sh
# The findings of this review, one small command each. findings.sh TROTH TROTHCK (both with their full path)
troth=$1; export TROTHCK=$2 TROTH_MEMORY_MB=1500
dir=$(mktemp -d) && cd "$dir" || exit 2
echo 'fn wrong(x: u64) -> u64 ensures { result > x } { x }' > wrong.troth
echo 'fn ok(x: u64) -> u64 ensures { result == x } { x }' > ok.troth
echo 'fn' > broken.troth
echo 'fn main() -> u8 { 1 }' > a.troth

echo '--- 1. a file that can be read only once is read twice. Has to be: NOT verified, exit code 1'
cat wrong.troth | "$troth" prove /dev/stdin ok.troth --evidence ev; echo "exit $?"
grep -A1 '"sources"' ev/manifest.json 2> /dev/null

echo '--- 2. a name with control characters is printed as it is. Has to be: the file name ".." has control characters'
"$troth" build a.troth "$(printf 'b\033[31m.troth')" 2>&1 | cat -v
"$troth" build a.troth "$(printf 'b\nout: built.troth')" 2>&1 | cat -v

echo '--- 3. the error in broken.troth was the answer before, with exit code 1'
"$troth" build broken.troth ok.troth; echo "exit $?"

echo '--- 4. one file and two files with the same answer'
cp a.troth 'a.troth + ok.troth'; "$troth" check 'a.troth + ok.troth'; "$troth" check a.troth ok.troth
rm -r "$dir"
