#!/bin/bash
# run_nc.sh: near-critical cores (1641) join y > 2e12, KL 41, NT=2, nice 19, resumable by block; ALARM on FULL != 0.
cd "$(dirname "$0")"; export BRANCH_H=173; D=nc/mitm; mkdir -p $D; NB=100; NT=${NT:-2}
for ((b=0; b<NB; b+=10)); do e=$((b+10)); ok=1
  for ((k=b; k<e; k++)); do grep -q '^BLOCK' $D/b$(printf %03d $k).line 2>/dev/null || ok=0; done; [ $ok = 1 ] && continue
  [ -e STOP ] && exit 0
  nice -n 19 ./mitm173 run nc/cores_nc.txt 41 2000000000000 0 $NT $b $e > $D/call_$b.out 2> $D/call_$b.err < /dev/null || { echo "nc mitm $b failed" >> nc/ALARM.txt; exit 1; }
  grep '^BLOCK' $D/call_$b.out | while read -r l; do k=$(echo "$l" | awk '{print $2}'); echo "$l" > $D/b$(printf %03d $k).line; done
  grep -q 'FULL 0' $D/call_$b.out || { echo "nc mitm $b..$e FULL nonzero" >> nc/ALARM.txt; exit 1; }
  echo "$(date '+%H:%M') blocks $b..$e done" >> nc/log.txt
done
echo "NC DONE $(date)" >> nc/log.txt
