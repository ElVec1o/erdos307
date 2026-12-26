#!/bin/bash
# stage0.sh : builds the INPUT of the pipeline for the branch H of H.conf: the cores with S(M) > 2 (candidate primes <= CANDB) and the subcritical cores
#   stage0/near.txt.sup   : every 60-set M = {primes < H} u (free primes > H, <= CANDB) with S(M) > 2, one per line (analogue of branch179 stage0/near179.txt.sup)
#   stage0/near.txt       : the cores with 2 - 1e-8 < S < 2, with a bound on the tail (analogue of near179.txt)
#   stage0/COUNT          : H, CORE_N, CANDB, number of S > 2 cores, number of subcritical cores, truncated loops, md5 of the sup file (prep checks them)
# Cost at h = 181: see README (a few minutes, one core, 1.3 GB of disk).  Re-run safe: writes .part files and renames.
cd "$(dirname "$0")"; . ./hconf.sh || exit 1; ./build.sh > /dev/null || exit 1; mkdir -p stage0
rm -f stage0/near.txt.part stage0/near.txt.part.sup
nice -n 19 bin/nearh_count $H stage0/near.txt.part > stage0/near.log.part 2>&1 || { echo "nearh_count failed"; exit 1; }
grep -q 'ambiguous: 0 ' stage0/near.log.part || { echo "ambiguous cores present"; exit 1; }
n=$(sed -nE 's/^cores with S > 2 \(certified\): ([0-9]+) .*/\1/p' stage0/near.log.part); nn=$(sed -nE 's/^subcritical cores with .*: ([0-9]+)$/\1/p' stage0/near.log.part)
tr=$(sed -nE 's/^truncated loops \(must be 0\): ([0-9]+)$/\1/p' stage0/near.log.part)
[ "$(wc -l < stage0/near.txt.part.sup | tr -d ' ')" = "$n" ] || { echo "sup line count != $n"; exit 1; }
[ "$(wc -l < stage0/near.txt.part | tr -d ' ')" = "$nn" ] || { echo "near line count != $nn"; exit 1; }
# every line: CORE_N primes, contains PREV, not H
awk -F, -v n=$CORE_N -v h=$H -v pv=$PREV '{ if (NF != n) bad++; s=","; gsub(/[\[\] ]/,""); t="," $0 ","; if (index(t, "," pv ",") == 0 || index(t, "," h ",") != 0) bad++ } END { exit (bad > 0) }' stage0/near.txt.part.sup || { echo "sup file has a wrong line (size, PREV missing or H present)"; exit 1; }
m=$(md5 -q stage0/near.txt.part.sup)
mv stage0/near.txt.part.sup stage0/near.txt.sup; mv stage0/near.txt.part stage0/near.txt; mv stage0/near.log.part stage0/near.log
echo "H=$H CORE_N=$CORE_N CANDB=$CANDB NSUP=$n NNEAR=$nn TRUNC=$tr SUPMD5=$m" > stage0/COUNT
echo "stage0 done: $(cat stage0/COUNT)"
