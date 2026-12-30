#!/bin/sh
# The test that compares the front ends, on the original and on each planted version.
for v in original parts orphans last branch; do
    d=out/planted/$v; mkdir -p $d; cp frontend/lexer.troth $d; [ $v = original ] && cp frontend/parser.troth $d
    printf '%s: ' $v; FRONTEND=$PWD/$d cargo test --release -q -p troth --test frontend --target-dir target/tests 2>&1 | grep -E '^test result|^error' | head -2
done
