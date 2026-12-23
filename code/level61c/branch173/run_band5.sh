#!/bin/bash
# run_band5.sh: step 2 of h=173, band scan (bandscan5: window 2.0206/T*, 2-adic filters; gates/gateE.md, band/gate) for W2, W3 at T*=3e7, 128 jobs (family x stride-64 offset), P workers, nice 19, resumable.
# Waits for the generic run (generic/log.txt "stage C done"); ALARM on SURV lines or missing RESULT; touch STOP to stop.
cd "$(dirname "$0")"; P=${P:-4}; ROOT=$(pwd)
note(){ echo "- $(date '+%F %H:%M') band: $*" >> $ROOT/STATE.md; echo "$(date '+%F %H:%M') $*" >> band/log.txt; }
until grep -q 'stage C done' generic/log.txt 2>/dev/null; do [ -e STOP ] && exit 0; [ -e generic/ALARM.txt ] && exit 1; sleep 120; done
note "band scan start (generic run finished)"
job(){ j=$1; o=band/out2/$j; [ -e $o.res ] && return 0
  nice -n 19 band/bandscan5 < band/in2/$j.txt > $o.part 2>&1 || { echo "band $j failed" >> band/ALARM.txt; return 1; }
  grep -q '^RESULT' $o.part || { echo "band $j no RESULT" >> band/ALARM.txt; return 1; }
  grep -q '^SURV\|^SAMESURV' $o.part && echo "band $j SURV" >> band/ALARM.txt
  mv $o.part $o.res; }
export -f job; export ROOT
for FAM in 2 3; do seq 0 63 | sed "s/^/W${FAM}_/"; done | xargs -P $P -I{} bash -c 'job {}'
[ -e band/ALARM.txt ] && { note "ALARM: $(cat band/ALARM.txt | head -2)"; exit 1; }
note "band scan done: $(ls band/out2/*.res | wc -l) of 128 jobs; $(cat band/out2/*.res | grep -c '^NOFLOAT\|^SAMENOFLOAT') NOFLOAT dumps to check in GP"
echo "BAND DONE $(date)" >> band/log.txt
