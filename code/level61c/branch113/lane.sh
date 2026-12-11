#!/bin/bash
# lane.sh K (K = 0 or 1): tails of the open cores (cores.txt, written by early.sh) of the branch H of branch.conf.
# Units in order: 32 wheel groups (wheel_fast, y <= 2e12), then the mitm_fast blocks of mitm.conf (y > 2e12); lane K
# runs the units with index = K mod 2, so the two lanes never share a unit.  One thread each, nice 19.
# Resumable: a unit is done when its log has a DONE line (a unit is written to .part and renamed when it finishes).
# Stop: touch STOP here (or in ../branchtools, which stops every branch); takes effect between units.
# Memory guard: waits while the free memory is below 15%.
cd "$(dirname "$0")"; . ./branch.conf; export BRANCH_H=$H; K=$1; LCUT=2000000000000; i=-1
[ -e cores.txt ] && [ -e mitm.conf ] || { echo "no cores.txt / mitm.conf: run ./early.sh first"; exit 1; }
stopped(){ [ -e STOP ] || [ -e ../branchtools/STOP ]; }
guard() {
  stopped && { echo "lane $K stopped by STOP file $(date)"; exit 0; }
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do
    echo "lane $K low memory, waiting $(date)"; sleep 120
    stopped && { echo "lane $K stopped by STOP file $(date)"; exit 0; }
  done
}
mkdir -p logs
if [ -s cores.txt ]; then
for ((g=0; g<32; g++)); do
  i=$((i+1)); [ $((i%2)) = $K ] || continue
  f=logs/wheel_$(printf %02d $g).log
  grep -q '^DONE' $f 2>/dev/null && continue
  guard
  nice -n 19 ./wheel_fast run cores.txt $LCUT 1 $g 99999999 $((g+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  mv $f.part $f; echo "lane $K wheel $g done $(date '+%H:%M')"
done
while read -r tag kl excl nb; do
  case "$tag" in ''|\#*) continue;; esac
  for ((b=0; b<nb; b++)); do
    i=$((i+1)); [ $((i%2)) = $K ] || continue
    f=logs/${tag}_$(printf %03d $b).log
    grep -q '^DONE' $f 2>/dev/null && continue
    guard
    nice -n 19 ./mitm_fast run cores.txt $kl $LCUT $excl 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
    grep -q "^DONE blocks \[$b, $((b+1))) of $nb " $f.part || { echo "BLOCK COUNT MISMATCH $f.part"; exit 1; }
    mv $f.part $f; echo "lane $K $tag $b done $(date '+%H:%M')"
  done
done < mitm.conf
fi
echo "LANE $K ALLDONE $(date)"
