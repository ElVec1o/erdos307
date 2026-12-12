#!/bin/bash
# run_all.sh (split1348): production of the one-large-prime case of the split 13+48 (cf1, continued fractions).
# NJ = 40 jobs (depth-19 DFS nodes interleaved mod 40), two workers (job claims by mkdir), every binary at nice 19
# under memguard.sh (3 GB).  Resumable: a job with a DONE line is skipped; `touch prod/STOP` stops both workers
# (the running jobs write STOPPED and are redone from scratch on the next run).  No law mod 4 (MOD4=0).
cd "$(dirname "$0")" || exit 1
HERE=$(pwd); P=$HERE/prod; mkdir -p "$P"; cd "$P" || exit 1
[ -e STOP ] && { echo "prod/STOP present; remove it to run"; exit 1; }
export Z1FILE=$HERE/Z1.txt
NJ=40
echo "run_all start $(date)"
if ! grep -q "GATE59 families 31441  q|W convergents 276375  hits p=q' 1087  integral splits 0" gate59.log 2>/dev/null; then
  "$HERE/memguard.sh" 3000000 "$HERE/cf1_bin" gate59 "$HERE/../cfbound/fam_alive.txt" > gate59.log 2>&1
  grep -q "GATE59 families 31441  q|W convergents 276375  hits p=q' 1087  integral splits 0" gate59.log || { echo "GATE59 FAILED"; exit 1; }
fi
rm -rf claims; mkdir claims
worker() { for j in $(seq 0 $((NJ-1))); do
    [ -e STOP ] && return
    grep -q " DONE$" job_$j.out 2>/dev/null && continue
    mkdir claims/$j 2>/dev/null || continue
    "$HERE/memguard.sh" 3000000 "$HERE/cf1_bin" job $j $NJ 0 job_$j.out 2>> memguard.log
  done; }
worker A & worker B & wait
echo "run_all end $(date)"
"$HERE/verify.sh"
