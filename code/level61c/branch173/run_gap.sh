#!/bin/bash
until grep -q "NC DONE" nc/log.txt 2>/dev/null; do [ -e STOP ] && exit 0; [ -e nc/ALARM.txt ] && exit 1; sleep 60; done
# run_gap.sh: gap-2 cores (398) join y > 2e12, KL 41, NT=2, nice 19, resumable by block; ALARM on FULL != 0.
cd "$(dirname "$0")"; export BRANCH_H=173; D=gap/mitm; mkdir -p gap/mitm; NB=100; NT=${NT:-2}
for ((b=0; b<NB; b+=10)); do e=$((b+10)); ok=1
  for ((k=b; k<e; k++)); do grep -q '^BLOCK' $D/b$(printf %03d $k).line 2>/dev/null || ok=0; done; [ $ok = 1 ] && continue
  [ -e STOP ] && exit 0
  nice -n 19 ./mitm173 run gap/gap2_cores.txt 41 2000000000000 0 $NT $b $e > $D/call_$b.out 2> $D/call_$b.err < /dev/null || { echo "gap mitm $b failed" >> gap/ALARM.txt; exit 1; }
  grep '^BLOCK' $D/call_$b.out | while read -r l; do k=$(echo "$l" | awk '{print $2}'); echo "$l" > $D/b$(printf %03d $k).line; done
  grep -q 'FULL 0' $D/call_$b.out || { echo "gap mitm $b..$e FULL nonzero" >> gap/ALARM.txt; exit 1; }
  echo "$(date '+%H:%M') blocks $b..$e done" >> gap/log.txt
done
echo "GAP DONE $(date)" >> gap/log.txt
