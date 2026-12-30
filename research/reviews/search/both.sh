#!/bin/sh
# both.sh TROTH FILE MB ARGS..: builds a program with and without the pass (KEEP_ALL is an addition to the copy), runs both with a limit
T=$1; F=$2; M=$3; shift 3
d=$(mktemp -d)
"$T" build "$F" $d/new > $d/log 2>&1 || { tail -20 $d/log; exit 1; }
grep -E "accepted|verified|proved" $d/log | head -3
KEEP_ALL=1 "$T" build "$F" $d/old > /dev/null || exit 1
for v in old new; do TROTH_MEMORY_MB=$M $d/$v "$@" > $d/out 2>&1; echo "$v: exit $?: $(head -c 200 $d/out)"; done
rm -r $d
