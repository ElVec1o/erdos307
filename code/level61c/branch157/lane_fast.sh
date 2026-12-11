#!/bin/bash
# Two-lane version of phases 1-2 of drive.sh (phase 0 already done: cores.txt exists).  ./lane.sh K  (K = 0 or 1)
# Units are listed in drive.sh order (32 wheel groups, then the mitm blocks of mitm.conf); lane K runs the units with
# index = K mod 2, so the two lanes never share a unit.  Same commands, logs, DONE checks, STOP file and memory guard.
cd "$(dirname "$0")"; K=$1; LCUT=2000000000000; i=-1
[ -e cores.txt ] || { echo "no cores.txt"; exit 1; }
guard() {
  [ -e STOP ] && { echo "lane $K (fast) stopped by STOP file $(date)"; exit 0; }
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do
    echo "lane $K (fast) low memory, waiting $(date)"; sleep 120
    [ -e STOP ] && { echo "lane $K (fast) stopped by STOP file $(date)"; exit 0; }
  done
}
for ((g=0; g<32; g++)); do
  i=$((i+1)); [ $((i%2)) = $K ] || continue
  f=logs/wheel_$(printf %02d $g).log
  grep -q '^DONE' $f 2>/dev/null && continue
  guard
  nice -n 19 ./wheel run cores.txt $LCUT 1 $g 99999999 $((g+1)) > $f 2>&1 || { echo "FAILED $f"; exit 1; }
  echo "lane $K (fast) wheel $g done $(date '+%H:%M')"
done
while read -r tag kl excl nb; do
  case "$tag" in ''|\#*) continue;; esac
  for ((b=0; b<nb; b++)); do
    i=$((i+1)); [ $((i%2)) = $K ] || continue
    f=logs/${tag}_$(printf %03d $b).log
    grep -q '^DONE' $f 2>/dev/null && continue
    guard
    nice -n 19 ./mitm_fast run cores.txt $kl $LCUT $excl 1 $b $((b+1)) > $f 2>&1 < /dev/null || { echo "FAILED $f"; exit 1; }
    grep -q "^DONE blocks \[$b, $((b+1))) of $nb " $f || { echo "BLOCK COUNT MISMATCH $f"; exit 1; }
    echo "lane $K (fast) $tag $b done $(date '+%H:%M')"
  done
done < mitm.conf
echo "LANE $K ALLDONE $(date)"
