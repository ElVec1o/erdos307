#!/bin/bash
# run_sample.sh: stages 1-4 on sample/sample1000_cores.txt (998 cores).  Resumable: a stage is skipped when its output file exists
# (written as .part, renamed at the end).  One thread, nice 19.  Timings: logs/sample_times.log; progress lines: STATE.md.
cd "$(dirname "$0")"; ROOT=$(pwd); export BRANCH_H=173; mkdir -p logs sample/wheel
G(){ ( echo "$2"; cat "$1" ) | nice -n 19 gp -q -s 600000000 2>&1; }
note(){ echo "- $(date '+%F %H:%M') $*" >> $ROOT/STATE.md; }
TL=$ROOT/logs/sample_times.log
if [ ! -e sample/s1_wds.txt ]; then rm -f sample/s1.part; s=$(date +%s)
  G wit_deep.gp 'FILE="sample/sample1000_cores.txt"; OUT="sample/s1.part"; LIM=10^6;' | grep -v progress > logs/s1_wit_deep.log; touch sample/s1.part; mv sample/s1.part sample/s1_wds.txt
  echo "wit_deep $(( $(date +%s)-s ))s survivors $(wc -l < sample/s1_wds.txt)" >> $TL; note "sample stage 1 wit_deep: $(wc -l < sample/s1_wds.txt) survivors of 998"; fi
if [ ! -e sample/s2_bgo.txt ]; then rm -f sample/s2c.part sample/s2o.part; s=$(date +%s)
  G bgh.gp 'FILE="sample/s1_wds.txt"; CERT="sample/s2c.part"; OPEN="sample/s2o.part"; LIMMAX=10^9;' | tail -1 > logs/s2_bgh.log; touch sample/s2c.part sample/s2o.part; mv sample/s2c.part sample/s2_bgc.txt; mv sample/s2o.part sample/s2_bgo.txt
  G bg_chk.gp 'FILE="sample/s1_wds.txt"; CERT="sample/s2_bgc.txt"; OPEN="sample/s2_bgo.txt";' | tail -1 > logs/s2_bg_chk.log
  echo "bgh $(( $(date +%s)-s ))s open $(wc -l < sample/s2_bgo.txt)" >> $TL; note "sample stage 2 bgh: $(wc -l < sample/s2_bgo.txt) open; $(cut -c1-110 logs/s2_bg_chk.log)"; fi
if [ ! -e sample/s3_open.txt ]; then rm -f sample/s3c.part sample/s3o.part; s=$(date +%s)
  G rs_run.gp 'FILE="sample/s2_bgo.txt"; SECS=0; CERT="sample/s3c.part"; OPEN="sample/s3o.part";' | tail -2 > logs/s3_rs.log; grep -q '^DONE' logs/s3_rs.log || { note "rs_run FAILED, see logs/s3_rs.log"; exit 1; }
  touch sample/s3c.part sample/s3o.part; mv sample/s3c.part sample/s3_rsc.txt; mv sample/s3o.part sample/s3_open.txt
  echo "rs_run $(( $(date +%s)-s ))s open $(wc -l < sample/s3_open.txt)" >> $TL; note "sample stage 3 rs_run: $(wc -l < sample/s3_open.txt) open (cores for wheel/mitm: sample/s3_open.txt); $(grep ^DONE logs/s3_rs.log | cut -c1-150)"; fi
for ((g=0; g<32; g++)); do f=sample/wheel/wheel_$(printf %02d $g).log
  grep -q '^DONE' $f 2>/dev/null && continue
  s=$(date +%s); nice -n 19 ./wheel173 run sample/s3_open.txt 2000000000000 1 $g 99999999 $((g+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; note "wheel group $g FAILED (see $f.part)"; exit 1; }
  mv $f.part $f; echo "wheel group $g $(( $(date +%s)-s ))s: $(grep -E '^(GROUP|DONE)' $f | tail -1 | cut -c1-150)" >> $TL
done
note "sample stage 4 wheel (y <= 2e12) done, 32 groups"
