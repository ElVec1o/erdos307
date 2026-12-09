#!/bin/bash
# Branch "every prime <= 149 in U, 151 not in U", |U| = 61.  One process at a time, ONE thread, nice 19.
# Resumable: a unit (wheel group / mitm block) is done when its log has a DONE line; rerun ./drive.sh to resume.
# Stop: touch STOP (takes effect between units).  Memory guard: waits while free memory < 15%.
# Phase 1: wheel.rs, tails y <= 2e12, 32 pattern groups.   Phase 2: mitm.rs, tails y > 2e12
# (exc: cores with the first 37 but not the first 39 primes of SEQ; main: cores with the first 39).
# Phase 2 starts only when mitm.conf exists (written after the mitm binary is validated): NB_EXC=.. NB_MAIN=..
cd "$(dirname "$0")"
LCUT=2000000000000
guard() {
  [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do
    echo "low memory, waiting $(date)"; sleep 120
    [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  done
}
for ((g=0; g<32; g++)); do
  f=logs/wheel_$(printf %02d $g).log
  grep -q '^DONE' $f 2>/dev/null && continue
  guard
  nice -n 19 ./wheel run cores.txt $LCUT 1 $g 99999999 $((g+1)) > $f 2>&1 || { echo "FAILED $f"; exit 1; }
  echo "wheel $g done $(date '+%H:%M')"
done
echo "WHEELDONE $(date)"
until [ -e mitm.conf ]; do
  [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  sleep 60
done
. ./mitm.conf
run() { # tag KL EXCL nblocks
  for ((b=0; b<$4; b++)); do
    f=logs/$1_$(printf %03d $b).log
    grep -q '^DONE' $f 2>/dev/null && continue
    guard
    nice -n 19 ./mitm run cores.txt $2 $LCUT $3 1 $b $((b+1)) > $f 2>&1 || { echo "FAILED $f"; exit 1; }
    grep -q "^DONE blocks \[$b, $((b+1))) of $4 " $f || { echo "BLOCK COUNT MISMATCH $f"; exit 1; }
    echo "$1 $b done $(date '+%H:%M')"
  done
}
run exc 37 39 $NB_EXC
run main 39 0 $NB_MAIN
echo "ALLDONE $(date)"
