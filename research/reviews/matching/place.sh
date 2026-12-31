# Where `troth build` can put a program. From the root of the repository, on macOS: python3 tools/limit.py --seconds 100 4 bash research/reviews/matching/place.sh
# "Another disk" is a small disk image, which is taken away again at the end.
T=$PWD/target/release/troth; rm -rf target/work/place; mkdir -p target/work/place; cd target/work/place || exit 1
printf 'fn main() -> i64 { 1 }\n' > one.troth
printf 'fn start() -> u8 { 0 }\nfn step(s: u8, input: [u8]) -> (u8, [u8]) { (s, input) }\n' > cat.troth
b() { "$T" build "$@" >/dev/null 2>err; echo "exit $? $(cut -c1-140 err | tail -1)"; }
try() { D=$1
echo "new file:            $(b one.troth $D/new) $($D/new) $(stat -f %Sp:%Sg $D/new)"
echo old > $D/old; chmod 600 $D/old; ln $D/old $D/link; echo "existing file:       $(b one.troth $D/old) $($D/old), its other link still has: $(cat $D/link)"
b cat.troth $D/runs > /dev/null; mkfifo $D/pipe; $D/runs < $D/pipe > $D/out & exec 9> $D/pipe; echo a >&9; sleep 0.5
echo "running program:     $(b one.troth $D/runs) $($D/runs)"; echo b >&9; exec 9>&-; wait; echo "  the old one wrote: $(tr '\n' ' ' < $D/out)"
echo keep > $D/target; ln -s target $D/sym; echo "symbolic link:       $(b one.troth $D/sym) $($D/sym), target: $(cat $D/target), still a link: $(test -L $D/sym && echo yes || echo no)"
mkdir $D/dir; echo "empty folder:        $(b one.troth $D/dir)"
echo "name with slash:     $(b one.troth $D/none/)"
echo "missing folder:      $(b one.troth $D/no/where)"
mkdir $D/ro; echo old > $D/ro/x; chmod 500 $D/ro; echo "read-only folder:    $(b one.troth $D/ro/x) $(cat $D/ro/x)"; chmod 700 $D/ro
echo "left behind:         $(ls -A $D $D/ro | grep -c '^\.troth')"; }
mkdir same; echo "SAME DISK"; try same
hdiutil create -quiet -size 40m -fs APFS -volname trothtest disk.dmg && mkdir other && hdiutil attach -quiet -nobrowse -mountpoint "$PWD/other" disk.dmg && { echo "ANOTHER DISK"; try other; hdiutil detach -quiet other; }
