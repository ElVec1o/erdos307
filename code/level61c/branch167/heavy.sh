#!/bin/bash
# heavy.sh : ALL the blocks of the first mitm pass (main), ONE at a time (one thread, nice 19), before the two lanes.
# Reason: every main block of this branch holds 1.9 - 2.2 GB (measured: blocks 5, 20, 90: 1.94 - 1.97 GB; block 52:
# 2.23 GB; the size follows the 36 M slots, not the block), so two lanes side by side would hold over 4 GB.  The
# wheel groups and the pass exc38 (0.35 GB) are left to the two lanes.  Each block is run with the command of lane.sh and written to the
# same log (logs/main_0BB.log, .part until finished); lane.sh then skips these units.  Resumable; stop: touch STOP.
cd "$(dirname "$0")"; . ./branch.conf; export BRANCH_H=$H; LCUT=2000000000000
read -r tag kl excl nb <<< "$(awk '$1!~/^#/&&NF==4{print; exit}' mitm.conf)"; [ "$tag" = main ] || { echo "no main pass"; exit 1; }
for ((b=0; b<nb; b++)); do
  f=logs/${tag}_$(printf %03d $b).log
  grep -q '^DONE' $f 2>/dev/null && continue
  [ -e STOP ] || [ -e ../branchtools/STOP ] && { echo "heavy stopped by STOP file $(date)"; exit 2; }
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do echo "heavy: low memory, waiting $(date)"; sleep 120; done
  nice -n 19 ./mitm_fast run cores.txt $kl $LCUT $excl 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  grep -q "^DONE blocks \[$b, $((b+1))) of $nb " $f.part || { echo "BLOCK COUNT MISMATCH $f.part"; exit 1; }
  mv $f.part $f; echo "heavy $tag $b done $(date '+%H:%M')"
done
echo "HEAVY ALLDONE $(date)"
