#!/bin/bash
# run_gate.sh: redo every block of cores_small.txt with mitm173 and compare the BLOCK line (without timings, hash included) with the reference
# run (branch167 binary, logs/main_NNN.log).  Resumable (gate/NNN.ok).  One thread, nice 19.
cd "$(dirname "$0")"; export BRANCH_H=173; NB=107
for ((b=0; b<NB; b++)); do k=$(printf %03d $b); [ -e gate/$k.ok ] && continue
  ref=$(grep -h '^BLOCK' logs/main_$k.log | sed 's/ tq.*//')
  new=$(nice -n 19 ./mitm173 run cores_small.txt 39 2000000000000 0 1 $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
  if [ "$ref" = "$new" ] && [ -n "$new" ]; then echo "$new" > gate/$k.ok; else echo "DIFFERENT block $b: REF $ref / NEW $new" >> gate/FAIL.txt; exit 1; fi
done
echo "GATE PASSED: all $NB BLOCK lines identical $(date)" > gate/PASSED.txt
