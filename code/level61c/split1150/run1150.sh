#!/bin/bash
# 11+50 split of level 61, regime of tail.rs: 2 in P, z = max P >= 10^9, other primes of P <= 4095 (HP=12),
# primes of Q <= 2^30.  One process at a time, nice 19, a few MB.  Safe to re-launch: finished passes are kept,
# an interrupted pass is redone, a pass that hit its time limit is resumed from its RESUME split node.
# About two core-hours in all; the result is summary.txt.
cd "$(dirname "$0")" || exit 1
NSH=6
for sh in 0 1 2 3 4 5; do
  pass=0; start=0
  while :; do
    out=run_s${sh}_p${pass}.out
    if [ ! -f "$out" ] || ! grep -q "^DONE\|^INCOMPLETE" "$out"; then
      HP=12 nice -n 19 ./tail6 P 22 $NSH $sh $start 3000 30 0.1 0 > "$out" 2> run_s${sh}_p${pass}.err
    fi
    grep -q "^DONE" "$out" && break
    start=$(grep "^RESUME" "$out" | awk '{print $5}')
    [ -z "$start" ] && { echo "shard $sh pass $pass: no resume point" >&2; exit 1; }
    pass=$((pass+1))
  done
done
./mkcand.sh run_s*_p*.out
nice -n 19 gp -q cand.gp > candchk.txt 2>&1
grep -H "^DONE\|^INCOMPLETE" run_s*_p*.out | cut -c1-300 > summary.txt
tail -2 candchk.txt >> summary.txt
echo ALLDONE >> summary.txt
