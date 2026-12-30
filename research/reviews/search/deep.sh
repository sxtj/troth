#!/bin/sh
# deep.sh: the nested obligations with the default steps in release, and in a debug build like `cargo run` makes, and what trothck says to the certificates
cargo build -q --features stats --manifest-path out/drive/Cargo.toml --target-dir target/drive || exit 1
H=out/work/hand
for f in not and-deep and-left all-deep imp-deep imp-left add-deep mul-deep upd-deep last-var last-var-1 many minus minus-upper; do for b in "release 100000000" "debug 1000000"; do
  printf '%s\n' "$f ${b% *} ${b#* }"; done; done | xargs -P 5 -n 3 sh -c '
  c='$H'/$0.$1.certs; r=$(perl -e "alarm 60; exec @ARGV" env THREADS=1 target/drive/$1/drive '$H'/$0.obs $c $2 2>&1); e=$?
  v=; case "$r" in *" ok "*) v=$("$TROTHCK" refute '$H'/$0.obs $c 2>&1 | tail -1 | cut -c1-60);; esac
  echo "$0 $1 $2: exit $e, $(echo "$r" | cut -d" " -f2-4 | cut -c1-120 | head -1) $v"' | sort
