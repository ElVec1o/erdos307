#!/bin/bash
# run_mitm.sh: mitm_fast (y > 2e12) on cores_small.txt (all sieve survivors with u <= 16000, W2 + W3: 537 cores), 107 blocks, one thread, nice 19.
# Resumable: a block is done when logs/main_NNN.log has a DONE line.  Timings in logs/mitm_times.log.  Stop: touch STOP.
cd "$(dirname "$0")"; export BRANCH_H=173; NB=107; LCUT=2000000000000
for ((b=0; b<NB; b++)); do f=logs/main_$(printf %03d $b).log
  [ -e STOP ] && { echo stopped; exit 0; }
  grep -q '^DONE' $f 2>/dev/null && continue
  s=$(date +%s); nice -n 19 ./mitm_fast run cores_small.txt 39 $LCUT 0 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  grep -q "^DONE blocks \[$b, $((b+1))) of $NB " $f.part || { echo "BLOCK COUNT MISMATCH $f.part"; exit 1; }
  mv $f.part $f; echo "block $b $(( $(date +%s)-s ))s $(grep ^DONE $f | cut -c1-140)" >> logs/mitm_times.log
done
echo "ALL BLOCKS DONE $(date)" >> logs/mitm_times.log
