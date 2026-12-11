#!/bin/bash
# xpre.sh (2026-12-11, walltime seat): runs the reference wheel rerun of xcheck.sh EARLY, on the second thread, as soon
# as light.sh has finished (so that this project never holds more than two threads), while heavy.sh still runs.
# Same group rule and same command as xcheck.sh; output xcheck/wheel_G_old.log (written to .part, renamed when DONE).
# Does nothing if a wheel group is unfinished or heavy.sh has finished (xcheck.sh then reruns it itself).
cd "$(dirname "$0")"; . ./branch.conf; LCUT=2000000000000; mkdir -p xcheck
while kill -0 "$(cat light.pid)" 2>/dev/null; do sleep 60; done
[ -e STOP ] || [ -e ../branchtools/STOP ] && { echo "xpre: STOP file"; exit 0; }
grep -q '^HEAVY ALLDONE' heavy.log && { echo "xpre: heavy finished, left to xcheck.sh"; exit 0; }
for ((g=0; g<32; g++)); do grep -q '^DONE' logs/wheel_$(printf %02d $g).log 2>/dev/null || { echo "xpre: wheel group $g unfinished"; exit 0; }; done
g=$(grep -H '^GROUP' logs/wheel_??.log | awk '{if($4+0>m){m=$4+0; g=$2}} END{print g+0}')
echo "xpre: reference wheel group $g start $(date)"
nice -n 19 ./wheel run cores.txt $LCUT 1 $g 99999999 $((g+1)) > xcheck/wheel_${g}_old.log.part 2>&1 < /dev/null && grep -q '^DONE' xcheck/wheel_${g}_old.log.part && mv xcheck/wheel_${g}_old.log.part xcheck/wheel_${g}_old.log
echo "xpre: end $(date) $(grep -h '^GROUP' xcheck/wheel_${g}_old.log 2>/dev/null)"
