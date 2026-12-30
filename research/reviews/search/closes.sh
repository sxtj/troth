#!/bin/sh
# closes.sh TROTH..: a `trothck` that closes its output and goes on for 60 s, with a limit of 8 s
for t in "$@"; do d=$(mktemp -d); s=$(date +%s)
REAL=$TROTHCK TROTHCK=$PWD/out/faulty.py MODE=closes COUNT=$d/count TROTH_SECONDS=8 $t prove examples/sort.troth > $d/out 2>&1; c=$?
echo "$t: exit $c after $(($(date +%s) - s)) s, $(tail -1 $d/out)"; done
