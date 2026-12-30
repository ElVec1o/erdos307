#!/bin/bash
# gates_wide_8e12.sh SCRATCH WIDEFILE NARROWFILE : plants 20/20 at base 8e12 (y in [8e12, 8e12+3e8]) on wide and narrow cores, h=191.  Appends to gates/gates_wide.log by the caller.
R=$(cd "$(dirname "$0")" && pwd); S=$1; mkdir -p $S; cd $R; export BRANCH_H=191 CORE_N=60
for f in $2 $3; do nice -n 10 ./bin/synj2 join $f 8000300000000 lo=8000000000000 plant=30 > $S/b.out 2>/dev/null
  if grep -qE "plants ([0-9]+) found \1 PLANTS-OK" $S/b.out && [ "$(grep -o 'plants [0-9]*' $S/b.out | cut -d' ' -f2)" -ge 20 ]; then echo "PASS plants at base 8e12 on $(basename $f): $(grep DONE $S/b.out | cut -c1-140)"; else echo "FAIL plants at base 8e12 on $(basename $f): $(grep DONE $S/b.out)"; fi; done
