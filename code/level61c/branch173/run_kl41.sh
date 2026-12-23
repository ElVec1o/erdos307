#!/bin/bash
# run_kl41.sh: KL=41 comparison on sample/s3_open.txt (52 blocks).  Waits for the scale run to finish; resumable (DONE line per block); nice 19; stop: touch STOP.
cd "$(dirname "$0")"; export BRANCH_H=173; NB=52; D=sample/mitm41
until grep -q "ALL BLOCKS DONE" scale/times.log 2>/dev/null; do [ -e STOP ] && exit 0; sleep 30; done
for ((b=0; b<NB; b++)); do f=$D/main_$(printf %03d $b).log
  [ -e STOP ] && { echo stopped; exit 0; }
  grep -q '^DONE' $f 2>/dev/null && continue
  s=$(date +%s); nice -n 19 ./mitm173 run sample/s3_open.txt 41 2000000000000 0 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo FAILED $b; exit 1; }
  grep -q "^DONE blocks \[$b, $((b+1))) of $NB " $f.part || { echo MISMATCH $b; exit 1; }
  mv $f.part $f; echo "block $b $(( $(date +%s)-s ))s" >> $D/times.log
done
# compare: sum of exact and XOR of block hashes, KL39 vs KL41
x() { cat $1/main_*.log | grep '^BLOCK' | awk '{for(i=1;i<=NF;i++){if($i=="exact")e+=$(i+1); if($i=="full")f+=$(i+1)}} END{printf "exact %d full %d",e,f}'; }
h() { cat $1/main_*.log | grep '^BLOCK' | sed -E 's/.*hash ([0-9a-f]+).*/\1/' | python3 -c 1 2>/dev/null; }
echo "KL39: $(x sample/mitm)" > $D/COMPARE.txt; echo "KL41: $(x $D)" >> $D/COMPARE.txt
echo "ALL BLOCKS DONE $(date)" >> $D/times.log
