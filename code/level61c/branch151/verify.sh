#!/bin/bash
# read-only completeness check for the branch-151 run; prints COMPLETE or the list of problems
cd "$(dirname "$0")"; bad=0; p(){ echo "PROBLEM: $*"; bad=1; }
n=$(grep -l '^DONE L 2000000000000' logs/wheel_*.log 2>/dev/null | wc -l); n=$((n+0)); [ "$n" = 32 ] || p "wheel logs with DONE: $n/32"
cat logs/wheel_*.log | grep -q 'SURVIVOR' && p "wheel SURVIVOR line"
c=$(cat logs/wheel_*.log | grep '^DONE' | awk '{for(i=1;i<=NF;i++) if($i=="cores") s+=$(i+1)} END{print s+0}'); [ "$c" = 37594 ] || p "wheel cores sum $c != 37594"
cat logs/wheel_*.log | grep '^DONE' | grep -vq 'survivors 0' && p "wheel DONE with survivors != 0"
chk(){ tag=$1; N=$2; KL=$3; CORES=$4
  for ((b=0;b<N;b++)); do f=logs/${tag}_$(printf %03d $b).log
    l=$(grep '^DONE' $f 2>/dev/null)
    [ -n "$l" ] || { p "$f no DONE"; continue; }
    echo "$l" | grep -q "blocks \[$b, $((b+1))) of $N  KL $KL LCUT 2000000000000 cores $CORES " || p "$f DONE line mismatch: $(echo "$l" | cut -c1-90)"
    echo "$l" | grep -q 'FULL 0 ' || p "$f FULL != 0"
    grep -q '^FULL core' $f && p "$f FULL core line"
  done; }
chk exc 69 37 2; chk main 98 39 37592
tail -1 drive.log | grep -q ALLDONE || p "drive.log does not end in ALLDONE"
[ $bad = 0 ] && echo COMPLETE
