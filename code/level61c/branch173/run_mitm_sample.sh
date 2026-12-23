#!/bin/bash
# run_mitm_sample.sh: mitm173 (y > 2e12) on sample/s3_open.txt (698 open sample cores, u up to 3e7), 58 blocks (plan.log), one thread, nice 19.
# Resumable: a block is done when sample/mitm/main_NNN.log has a DONE line.  Timings: sample/mitm/times.log.  Stop: touch STOP.
cd "$(dirname "$0")"; export BRANCH_H=173; NB=58; LCUT=2000000000000; D=sample/mitm
for ((b=0; b<NB; b++)); do f=$D/main_$(printf %03d $b).log
  [ -e STOP ] && { echo stopped; exit 0; }
  grep -q '^DONE' $f 2>/dev/null && continue
  s=$(date +%s); nice -n 19 ./mitm173 run sample/s3_open.txt 39 $LCUT 0 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  grep -q "^DONE blocks \[$b, $((b+1))) of $NB " $f.part || { echo "BLOCK COUNT MISMATCH $f.part"; exit 1; }
  mv $f.part $f; echo "block $b $(( $(date +%s)-s ))s $(grep ^DONE $f | cut -c1-150)" >> $D/times.log
done
echo "ALL BLOCKS DONE $(date)" >> $D/times.log
