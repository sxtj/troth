#!/bin/sh
# Verifies each version of planted.py, then runs it. From the root: python3 tools/limit.py --seconds 280 4 sh out/planted.sh
for v in branch parts orphans last nothing; do
    f=out/planted/$v/parser.troth
    printf '%s: ' $v; target/release/troth prove $f 2>&1 | grep -v 'warning' | grep -E 'not proved|failed|verified|error' | head -5
done
k='[64,4,40,41,123,70,4,123,5,125,71,123,5,125,125,0]'   # fn f() { if c { 1 } else { 2 } }
echo "original:"; target/release/troth run frontend/parser.troth "$k"
echo "branch:"; target/release/troth run out/planted/branch/parser.troth "$k"
echo "orphans, fn f() { x }:"; target/release/troth run out/planted/orphans/parser.troth '[64,4,40,41,123,4,125,0]'
echo "parts, fn f() { 1 }:"; target/release/troth run out/planted/parts/parser.troth '[64,4,40,41,123,5,125,0]'
echo "last, fn f() { } }:"; target/release/troth run out/planted/last/parser.troth '[64,4,40,41,123,125,125]'
echo "original, the same:"; target/release/troth run frontend/parser.troth '[64,4,40,41,123,125,125]'
echo "nothing, fn f() { }:"; target/release/troth run out/planted/nothing/parser.troth '[64,4,40,41,123,125,0]'
