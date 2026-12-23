#!/bin/bash
# run_scale.sh: mitm173 (y > 2e12) on scale/cores_20k.txt (19,822 survivors with u <= 3e7, NO sieve/bgh/rs pre-closure), 105 blocks (scale/plan.log).
# Purpose: how the cost grows with the number of cores.  Resumable (a block is done when scale/main_NNN.log has DONE).  One thread, nice 19.  Stop: touch STOP.
cd "$(dirname "$0")"; export BRANCH_H=173; NB=105; LCUT=2000000000000; D=scale
for ((b=0; b<NB; b++)); do f=$D/main_$(printf %03d $b).log
  [ -e STOP ] && { echo stopped; exit 0; }
  grep -q '^DONE' $f 2>/dev/null && continue
  s=$(date +%s); nice -n 19 ./mitm173 run scale/cores_20k.txt 39 $LCUT 0 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  grep -q "^DONE blocks \[$b, $((b+1))) of $NB " $f.part || { echo "BLOCK COUNT MISMATCH $f.part"; exit 1; }
  mv $f.part $f; echo "block $b $(( $(date +%s)-s ))s $(grep ^DONE $f | cut -c1-150)" >> $D/times.log
done
echo "ALL BLOCKS DONE $(date)" >> $D/times.log
