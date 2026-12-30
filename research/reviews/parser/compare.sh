#!/bin/sh
# Random obligations and those of programs, with the search of this commit and of 474b87d. In parts: compare.sh wild|facts|real|front
export PYTHONDONTWRITEBYTECODE=1; W=out/work
case $1 in
wild) for s in 0 40000; do python3 out/randobs.py wild $s 30000 > $W/wild$s.obs; python3 out/compare.py $W/wild$s.obs 1000000; done;;
facts) for s in 0 9000; do python3 out/randobs.py facts $s 4000 > $W/facts$s.obs; python3 out/compare.py $W/facts$s.obs 3000000; done;;
real) sh out/obs.sh $W/real.obs $(find examples research benchmarks tests -name '*.troth' | grep -v reviews/search/programs); sh out/parts.sh $W/real.obs 10000000 500 0 5000;;
front) sh out/obs.sh $W/front.obs frontend/*.troth; awk 'NR % 4 == 1' $W/front.obs > $W/front4.obs; sh out/parts.sh $W/front4.obs 10000000 300 0 900;;
esac
