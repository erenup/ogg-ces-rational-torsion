#!/bin/bash
# consequence test at levels divisible by 4 (independent PARI/GP screening)
# usage: run4N.sh outfile N1 N2 ...
cd "$(dirname "$0")"
out=$1; shift
for N in "$@"; do
  echo "survey1($N, 10)" | timeout 2400 gp -q -D breakloop=0 survey_odd.gp 2>&1 | grep -v Warning >> "$out"
done
