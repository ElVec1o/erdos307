#!/bin/bash
cd /private/tmp/claude-501/s/877942808461/scratchpad/edge1
fam=$1
for o in $(seq 0 63); do j=W${fam}_$o; [ -e out/$j.res ] && continue
 NOFILTER=1 nice -n 19 /Users/vico/Documents/elvec1o/ERDOS/307/erdos307-1.0/code/level61c/branch173/band/bandscan5 < in/$j.txt > out/$j.part 2>/dev/null && grep -q '^RESULT' out/$j.part && mv out/$j.part out/$j.res || echo "FAIL $j" >> fail.txt
done
echo done > done$fam.txt
