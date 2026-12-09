#!/bin/bash
# one block per process, one thread; a block is done when its log has a DONE line. Stop: touch STOP.
cd "$(dirname "$0")"
run() { # tag KL EXCL nblocks
  for ((b=0; b<$4; b++)); do
    f=logs/$1_$(printf %03d $b).log
    grep -q '^DONE' $f 2>/dev/null && continue
    [ -e STOP ] && { echo "stopped by STOP file"; exit 0; }
    while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do echo "low memory, waiting $(date)"; sleep 120; done
    nice -n 19 ./mitm run cores.txt $2 2000000000000 $3 1 $b $((b+1)) > $f 2>&1 || { echo "FAILED $f"; exit 1; }
    echo "$1 $b done $(date '+%H:%M')"
  done
}
run exc 36 39 71
run main 39 0 98
echo ALLDONE
