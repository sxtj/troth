#!/bin/sh
# oldnew.sh FILE..: `troth prove` at a8de8b0 and at 0e51064
for f in "$@"; do for t in target/release/troth target/old/release/troth; do
  s=$(python3 -c 'import time;print(time.time())'); $t prove $f > /tmp/x.$$ 2>&1; c=$?
  echo "$(basename $f) $t: exit $c, $(python3 -c "import time;print(round(time.time()-$s,1))") s, $(grep -E 'accepted' /tmp/x.$$)"; grep -E "error|not proved|can't|out of steps" /tmp/x.$$ | head -2
done; done
