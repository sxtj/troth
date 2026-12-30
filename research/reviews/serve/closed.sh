#!/bin/sh
# Input and output that can't be used, for `troth serve` and a native program. Exit code 0 is wrong in all of these.
#
#     sh research/reviews/serve/closed.sh target/debug/troth DIR
T=$1; U=examples/loops/upper.troth; cd "$(dirname "$0")/../../.." || exit 2
"$T" build $U "$2/upper" > "$2/log" || exit 2
echo hello > "$2/in"
loop() { if [ $1 = serve ]; then "$T" serve $U; else "$D/upper"; fi; }
D=$2
for name in serve native; do
  loop $name < "$D/in" 1< "$D/in"; echo "$name, output open for reading only: exit code $?"
  loop $name < "$D/in" >&-; echo "$name, output closed: exit code $?"
  loop $name 0> "$D/other"; echo "$name, input open for writing only: exit code $?"
  loop $name <&-; echo "$name, input closed: exit code $?"
done
