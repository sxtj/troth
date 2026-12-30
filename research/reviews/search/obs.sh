#!/bin/sh
# obs.sh OUT FILE..: the obligations of all these programs, one on each line, without repeated ones
O=$1; shift; d=$(mktemp -d); i=0
for f in "$@"; do target/release/troth tree "$f" > $d/t 2>/dev/null && ulimit -t 20 && "$TROTHCK" vcgen $d/t 2>/dev/null; done | sort -u > "$O"
wc -l "$O"
