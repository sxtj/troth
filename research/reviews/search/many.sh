#!/bin/sh
# many.sh TROTH FILE..: how many of these programs `troth prove` accepts
T=$1; shift
printf '%s\n' "$@" | xargs -P 6 -n 1 sh -c '"$0" prove "$1" > "$1.proof" 2>&1; echo $?' "$T" | sort | uniq -c
