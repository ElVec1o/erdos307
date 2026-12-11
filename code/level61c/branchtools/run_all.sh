#!/bin/bash
# run_all.sh [H ...] : production runs of the branches (default: 107 109 113 127 131 137 139, smallest first), one
# branch at a time, two lanes (two threads in all, nice 19).  For each branch: ./early.sh must have finished
# (cores.txt, mitm.conf), then lane.sh 0 and lane.sh 1 in parallel, then xcheck.sh (reference binaries) and verify.sh.
# Resumable (finished units are skipped).  Stop: touch STOP in this folder (lanes stop between units); remove it and
# rerun to resume.  Log: run_all.log ; per branch: ../branchH/lane?.log, validation/verify.log
cd "$(dirname "$0")"; [ $# -gt 0 ] || set -- 107 109 113 127 131 137 139
echo "run_all start: $* $(date)"
for H in "$@"; do D=../branch$H
  [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  [ -e $D/cores.txt ] && [ -e $D/mitm.conf ] && [ -e $D/validation/chk.log ] || { echo "branch $H: early.sh not finished, skipped"; continue; }
  if $D/verify.sh 2>/dev/null | grep -q '^COMPLETE'; then $D/verify.sh > $D/validation/verify.log 2>&1; echo "branch $H: already $(tail -1 $D/validation/verify.log)"; continue; fi
  t0=$(date +%s)
  $D/lane.sh 0 >> $D/lane0.log 2>&1 & p0=$!; echo $p0 > $D/lane0.pid
  $D/lane.sh 1 >> $D/lane1.log 2>&1 & p1=$!; echo $p1 > $D/lane1.pid
  echo "branch $H: lanes started, pids $p0 $p1 $(date)"
  wait $p0; wait $p1
  [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  tail -1 $D/lane0.log | grep -q 'ALLDONE' && tail -1 $D/lane1.log | grep -q 'ALLDONE' || { echo "branch $H: a lane did not finish (see $D/lane?.log); stopping"; exit 1; }
  $D/xcheck.sh
  $D/verify.sh > $D/validation/verify.log 2>&1
  echo "branch $H: $(tail -1 $D/validation/xcheck.log) | $(tail -1 $D/validation/verify.log) | wall $(( $(date +%s) - t0 )) s $(date)"
  grep -q '^COMPLETE' $D/validation/verify.log || { echo "branch $H: NOT COMPLETE; stopping"; exit 1; }
done
echo "run_all end $(date)"
