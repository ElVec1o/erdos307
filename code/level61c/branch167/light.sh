#!/bin/bash
# light.sh (added 2026-12-11 21:40, walltime seat): a second, LOW-MEMORY lane beside heavy.sh.  Runs only the units
# that need little memory: the 32 wheel groups (wheel_fast) and the 74 blocks of the pass exc38 (mitm_fast, 0.35 GB),
# with EXACTLY the commands and log names of lane.sh (logs/wheel_GG.log, logs/exc38_BBB.log; .part until finished),
# so that lane.sh (run_all.sh 167, started after heavy.sh) skips them.  Never runs a main block (heavy.sh does those).
# Safety: stops before a new unit if heavy.sh has finished (HEAVY ALLDONE in heavy.log; then lane.sh takes over and
# the two could otherwise share a unit), if a STOP file exists, or if free memory is below 15%.
# One thread, nice 19.
cd "$(dirname "$0")"; . ./branch.conf; export BRANCH_H=$H; LCUT=2000000000000
ok() {
  [ -e STOP ] || [ -e ../branchtools/STOP ] && { echo "light stopped by STOP file $(date)"; exit 0; }
  grep -q '^HEAVY ALLDONE' heavy.log && { echo "light: heavy.sh finished, leaving the rest to lane.sh $(date)"; exit 0; }
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do echo "light: low memory, waiting $(date)"; sleep 120; done
}
for ((g=0; g<32; g++)); do
  f=logs/wheel_$(printf %02d $g).log
  grep -q '^DONE' $f 2>/dev/null && continue
  ok
  nice -n 19 ./wheel_fast run cores.txt $LCUT 1 $g 99999999 $((g+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  mv $f.part $f; echo "light wheel $g done $(date '+%H:%M')"
done
read -r tag kl excl nb <<< "$(awk '$1!~/^#/&&NF==4{n++} $1!~/^#/&&NF==4&&n==2{print; exit}' mitm.conf)"
[ "$tag" = exc38 ] || { echo "second pass is not exc38: '$tag'"; exit 1; }
for ((b=0; b<nb; b++)); do
  f=logs/${tag}_$(printf %03d $b).log
  grep -q '^DONE' $f 2>/dev/null && continue
  ok
  nice -n 19 ./mitm_fast run cores.txt $kl $LCUT $excl 1 $b $((b+1)) > $f.part 2>&1 < /dev/null || { echo "FAILED $f.part"; exit 1; }
  grep -q "^DONE blocks \[$b, $((b+1))) of $nb " $f.part || { echo "BLOCK COUNT MISMATCH $f.part"; exit 1; }
  mv $f.part $f; echo "light $tag $b done $(date '+%H:%M')"
done
echo "LIGHT ALLDONE $(date)"
