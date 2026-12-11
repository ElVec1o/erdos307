#!/bin/bash
# read-only completeness check for the branch-157 run; prints COMPLETE or the list of problems
# (the certificates of the root search are re-checked separately: ./verify_rs.sh)
cd "$(dirname "$0")"; bad=0; p(){ echo "PROBLEM: $*"; bad=1; }
SRC=wit157_deep_survivors.txt
n0=$(($(wc -l < $SRC))); [ "$n0" = 74768 ] || p "witness survivors $n0 != 74768"
nch=$(ls rs/chunk_???.txt 2>/dev/null | wc -l); nch=$((nch+0)); [ "$nch" = 38 ] || p "root-search chunks $nch != 38"
n=$(grep -l '^DONE' logs/rs_???.log 2>/dev/null | wc -l); n=$((n+0)); [ "$n" = "$nch" ] || p "root-search logs with DONE: $n/$nch"
cat logs/rs_???.log 2>/dev/null | grep -q '^HIT' && p "root-search HIT line (double square: examine)"
n1=$(($(cat rs/cert_???.txt 2>/dev/null | wc -l))); NC=$(($(wc -l < cores.txt)))
[ $((n1+NC)) = "$n0" ] || p "closed $n1 + open $NC != $n0"
cat rs/open_???.txt 2>/dev/null | cmp -s - cores.txt || p "cores.txt is not the concatenation of rs/open_*.txt"
n=$(grep -l '^DONE L 2000000000000' logs/wheel_*.log 2>/dev/null | wc -l); n=$((n+0)); [ "$n" = 32 ] || p "wheel logs with DONE: $n/32"
cat logs/wheel_*.log | grep -q 'SURVIVOR' && p "wheel SURVIVOR line"
c=$(cat logs/wheel_*.log | grep '^DONE' | awk '{for(i=1;i<=NF;i++) if($i=="cores") s+=$(i+1)} END{print s+0}'); [ "$c" = "$NC" ] || p "wheel cores sum $c != $NC"
cat logs/wheel_*.log | grep '^DONE' | grep -vq 'survivors 0' && p "wheel DONE with survivors != 0"
tot=0
chk(){ tag=$1; KL=$2; N=$4; CORES=""
  for ((b=0;b<N;b++)); do f=logs/${tag}_$(printf %03d $b).log
    l=$(grep '^DONE' $f 2>/dev/null)
    [ -n "$l" ] || { p "$f no DONE"; continue; }
    echo "$l" | grep -q "blocks \[$b, $((b+1))) of $N  KL $KL LCUT 2000000000000 cores " || p "$f DONE line mismatch: $(echo "$l" | cut -c1-90)"
    cc=$(echo "$l" | awk '{for(i=1;i<=NF;i++) if($i=="cores") print $(i+1)}')
    [ -z "$CORES" ] && CORES=$cc; [ "$cc" = "$CORES" ] || p "$f cores $cc != $CORES"
    echo "$l" | grep -q 'FULL 0 ' || p "$f FULL != 0"
    grep -q '^FULL core' $f && p "$f FULL core line"
  done; tot=$((tot+CORES)); }
# the passes must partition the cores: consecutive lines TAG KL EXCL NB with EXCL of a line = KL of the previous one, last EXCL... first line EXCL = 0
prev=""
while read -r tag kl excl nb; do case "$tag" in ''|\#*) continue;; esac
  chk $tag $kl $excl $nb
  if [ -z "$prev" ]; then [ "$excl" = 0 ] || p "first pass must have EXCL 0"; else [ "$excl" = "$prev" ] || p "pass $tag: EXCL $excl != KL $prev of the previous pass"; fi
  prev=$kl; last=$kl
done < mitm.conf
[ "$tot" = "$NC" ] || p "mitm passes cover $tot cores != $NC"
# every core contains the first $last primes of SEQ (2..151, 163, 167, ...), so the last pass has no lower exclusion
m=$(tr -d '[] ' < cores.txt | awk -F, -v k="$last" 'BEGIN{split("2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131 137 139 149 151 163 167 173 179 181",s," ")} {for(i=1;i<=k;i++) if($i!=s[i]){n++; break}} END{print n+0}')
[ "$m" = 0 ] || p "$m cores lack one of the first $last primes of SEQ"
tail -1 drive.log | grep -q ALLDONE || p "drive.log does not end in ALLDONE"
[ $bad = 0 ] && echo COMPLETE
