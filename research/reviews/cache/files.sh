#!/bin/sh
# What happens to files. files.sh TROTH DIRECTORY, in the root of the repository, with TROTHCK set. Run it under limit.py.
troth=$1; d=$2; ex=$PWD/examples; real=$TROTHCK
rm -rf "$d"; mkdir -p "$d"; cd "$d" || exit
say() { echo; echo "== $*"; }
prove() { "$troth" prove "$@" 2>&1 | tail -2; }

say "evidence of an earlier run, and then a cache that is somebody's notes"
"$troth" prove "$ex/binary_search.troth" --evidence ev > /dev/null; ls ev
echo mine > notes
TROTH_CACHE=notes "$troth" prove "$ex/binary_search.troth" --evidence ev; echo "exit $?"; ls ev; cat notes

say "a file with the name CACHE.PID"
TROTHCK=$real TROTH="$troth" EX="$ex" sh -c 'echo mine > "c1.$$"; echo "before: $(ls)"; TROTH_CACHE=c1 exec "$TROTH" prove "$EX/binary_search.troth"' | grep -v obligations$
echo "after: $(ls)"
say "the same, as a link to a file somewhere else"
mkdir other; echo mine > other/file
TROTH="$troth" EX="$ex" sh -c 'ln -s other/file "c2.$$"; TROTH_CACHE=c2 exec "$TROTH" prove "$EX/binary_search.troth"' | tail -1
head -c 40 other/file; ls -l c2 | cut -c1-10,40-

say "one failed check, and what is left of the certificates of other programs"
TROTH_CACHE=c3 prove "$ex/merge_sort.troth"; TROTH_CACHE=c3 prove "$ex/binary_search.troth"; wc -l c3
cat > fake <<'F'
#!/bin/sh
if [ "$1" = check ] && [ ! -e mark ]; then touch mark; kill -9 $$; fi
exec "$REAL" "$@"
F
chmod 755 fake
# One more obligation, so that something is new.
REAL=$real TROTHCK=$PWD/fake TROTH_CACHE=c3 prove "$ex/binary_search.troth"; wc -l c3

say "a link, a file with rights only for the owner, and one that is read-only"
TROTH_CACHE=real4 prove "$ex/sort.troth"; ln -s real4 c4; TROTH_CACHE=c4 prove "$ex/binary_search.troth"; ls -l c4 real4 | cut -c1-10,40-; wc -l c4 real4
touch c5; chmod 600 c5; ls -l c5 | cut -c1-10; TROTH_CACHE=c5 prove "$ex/binary_search.troth"; ls -l c5 | cut -c1-10
chmod 444 c5; TROTH_CACHE=c5 prove "$ex/sort.troth"; ls -l c5 | cut -c1-10; wc -l c5

say "a folder, a file that can't be read, and /dev/null"
mkdir c6; TROTH_CACHE=c6 prove "$ex/sort.troth"
cp c3 c7; chmod 000 c7; TROTH_CACHE=c7 prove "$ex/sort.troth"
TROTH_CACHE=/dev/null prove "$ex/sort.troth"

say "notes that somebody writes while the proof runs"
cat > slow <<'F'
#!/bin/sh
[ "$1" = check ] && sleep 1
exec "$REAL" "$@"
F
chmod 755 slow
REAL=$real TROTHCK=$PWD/slow TROTH_CACHE=c8 prove "$ex/binary_search.troth" & sleep 0.5; echo mine > c8; wait; head -c 40 c8

say "eight programs at once, again and again, until a run finds everything"
all="array_ops binary_search bounded buffer ledger orders prefix_sums sort"
for round in 1 2 3 4 5 6 7 8 9 10; do
  old=$(cat c9 2> /dev/null | cksum)
  for p in $all; do TROTH_CACHE=c9 "$troth" prove "$ex/$p.troth" > /dev/null 2> err.$p & done; wait
  echo "round $round: $(wc -l < c9) lines, errors: $(cat err.* | wc -l)"
  [ "$old" = "$(cksum < c9)" ] && break
done
rm -f c10; for p in $all; do TROTH_CACHE=c10 "$troth" prove "$ex/$p.troth" > /dev/null; done; echo "one after the other: $(wc -l < c10) lines"

say "killed while it writes"
ls
