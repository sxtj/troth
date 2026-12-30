#!/bin/sh
# parts.sh OBS STEPS SIZE FIRST LAST: compare.py on lines of OBS in parts, because of the memory
i=$4; while [ $i -lt $5 ]; do sed -n "$((i + 1)),$((i + $3))p" $1 > out/work/part.obs; [ -s out/work/part.obs ] || break
python3 out/compare.py out/work/part.obs $2 | grep -E '^new|certificates|LOST|slowest' | cut -c1-260; i=$((i + $3)); done
