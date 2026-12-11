#!/bin/bash
# gate167.sh : gates of the two binaries REBUILT for this branch (larger prime tables), against finished results made
# with the earlier binaries.  One thread, nice 19.  Writes validation/gate_nearh.log and validation/gate_mitm_fast.log.
cd "$(dirname "$0")"; T=gate_tmp; mkdir -p $T validation
{ echo "gate of the rebuilt nearh (candidates below 16000) on h = 163: near.log and near_cores.txt of ../branch163"
  nice -n 19 ./nearh 163 $T/near163.txt > $T/near163.log 2>&1
  echo "lines of the .sup file written: $(($(wc -l < $T/near163.txt.sup)))"
  if cmp -s $T/near163.log ../branch163/validation/near.log; then echo "near.log: identical"; else echo "near.log: DIFFERS"; fi
  if cmp -s $T/near163.txt ../branch163/near_cores.txt; then echo "near_cores.txt: identical"; else echo "near_cores.txt: DIFFERS"; fi
  grep 'cores with S > 2' $T/near163.log; } > validation/gate_nearh.log
rm -f $T/near163.txt.sup
{ echo "gate of the rebuilt mitm_fast (prime table bound 16000) against production logs made with earlier binaries:"
  for spec in "139 main 42 39 0" "163 exc38 7 38 39" "163 main 53 39 0"; do set -- $spec
    echo "branch$1 $2 block $3 (BRANCH_H=$1), rebuilt binary, then ../branch$1/logs:"
    BRANCH_H=$1 nice -n 19 ./mitm_fast run ../branch$1/cores.txt $4 2000000000000 $5 1 $3 $(($3+1)) 2>/dev/null | grep '^BLOCK' | sed 's/ tq.*//'
    grep '^BLOCK' ../branch$1/logs/$2_$(printf %03d $3).log | sed 's/ tq.*//'
  done
  for h in 157 163; do echo "plan on branch$h/cores.txt (BRANCH_H=$h), rebuilt binary, then the plan line of that branch:"
    BRANCH_H=$h nice -n 19 ./mitm_fast plan ../branch$h/cores.txt 39 2000000000000 0 2>&1 | grep '^cores in file' | sed 's/  build.*//'
    head -1 ../branch$h/validation/mitm_plan.log | sed 's/  build.*//'; done
} > validation/gate_mitm_fast.log
awk 'NR>1 && !/^branch|^plan/{ if(k++%2==0) a=$0; else if($0!=a||a=="") bad=1 } END{print (bad||k==0||k%2) ? "GATE FAIL" : "GATE OK ("k/2" pairs identical)"}' validation/gate_mitm_fast.log >> validation/gate_mitm_fast.log
rmdir $T 2>/dev/null; rm -rf $T
