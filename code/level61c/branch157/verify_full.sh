#!/bin/bash
# Full read-only completeness check for branch 157, modelled on ../branchtools/tpl/verify.sh (157 predates the template:
# no batch-gcd stage; wheel/mitm by lane.sh to main 53, then lane_fast.sh after the gate on main 46).
cd "$(dirname "$0")"; H=157; bad=0; p(){ echo "PROBLEM: $*"; bad=1; }
n(){ echo $(($(cat "$@" 2>/dev/null | wc -l))); }
NSUP=$(n near_cores.txt.sup); NNEAR=$(n near_cores.txt); L=validation/near157.log
grep -q "cores with S > 2 (certified): $NSUP   ambiguous: 0 " $L || p "near157.log count != $NSUP"
grep -q 'no 59-set within 1e-7 of 2: true' $L || p "59-set"; grep -q 'truncated loops (must be 0): 0' $L || p truncated
grep -q "subcritical cores with 2 - 1e-8 < S < 2: $NNEAR\$" $L || p "near cores != $NNEAR"
w=$(awk -v h=$H '$1=="h="&&$2==h{print $3" "$8}' validation/wit.log); [ "$w" = "$NSUP 0" ] || p "second enumeration [$w]"
grep -q 'ambiguous=0 ' validation/wit.log || p "wit ambiguous"
ym=$(sed -n 's/^largest tail bound over these cores: //p' $L)
l=$(grep -h '^DONE L 3500000000 cores' validation/*.log | head -1)
echo "$l" | grep -q "cores $NNEAR .* survivors 0 " && [ 3500000000 -gt "$ym" ] || p "near wheel [$l] vs bound $ym"
ND=$(n wit157_deep_survivors.txt)
ci=$(grep '^GP deep' validation/gp_deep_all_464338_by_chunk.log | awk '{s+=$5} END{print s}')
cs=$(grep '^GP deep' validation/gp_deep_all_464338_by_chunk.log | sed 's/.*survivors \([0-9]*\).*/\1/' | awk '{s+=$1} END{print s}')
[ "$ci" = "$NSUP" ] && [ "$cs" = "$ND" ] || p "deep witnesses: in $ci (want $NSUP) survivors $cs (want $ND)"
NC=$(n cores.txt); nch=$(ls rs/chunk_???.txt | wc -l); nch=$((nch+0))
cat rs/chunk_???.txt | cmp -s - wit157_deep_survivors.txt || p "rs chunks != deep survivors"
k=$(grep -l '^DONE' logs/rs_???.log | wc -l); [ $((k+0)) = $nch ] || p "rs logs DONE $k/$nch"
cat logs/rs_???.log | grep -q '^HIT' && p "root-search HIT"
n1=$(n rs/cert_???.txt); [ $((n1+NC)) = $ND ] || p "rs closed $n1 + open $NC != $ND"
cat rs/open_???.txt | cmp -s - cores.txt || p "cores.txt != rs/open_*"
tail -1 validation/verify_rs.log | grep -q '^RS VERIFIED' || p "verify_rs.log"
k=$(grep -l '^DONE L 2000000000000' logs/wheel_??.log | wc -l); [ $((k+0)) = 32 ] || p "wheel DONE $k/32"
cat logs/wheel_??.log | grep -q SURVIVOR && p "wheel SURVIVOR"
c=$(grep -h '^DONE' logs/wheel_??.log | awk '{for(i=1;i<=NF;i++) if($i=="cores") s+=$(i+1)} END{print s+0}'); [ "$c" = "$NC" ] || p "wheel cores $c != $NC"
grep -h '^DONE' logs/wheel_??.log | grep -vq 'survivors 0' && p "wheel survivors"
tot=0; prev=""
while read -r tag kl excl nb; do case "$tag" in ''|\#*) continue;; esac
  CORES=""
  for ((b=0;b<nb;b++)); do f=logs/${tag}_$(printf %03d $b).log; l=$(grep '^DONE' $f 2>/dev/null)
    [ -n "$l" ] || { p "$f no DONE"; continue; }
    echo "$l" | grep -q "blocks \[$b, $((b+1))) of $nb  KL $kl LCUT 2000000000000 cores " || p "$f DONE mismatch"
    cc=$(echo "$l" | awk '{for(i=1;i<=NF;i++) if($i=="cores") print $(i+1)}'); [ -z "$CORES" ] && CORES=$cc; [ "$cc" = "$CORES" ] || p "$f cores"
    echo "$l" | grep -q 'FULL 0 ' || p "$f FULL"; grep -q '^FULL core' $f && p "$f FULL core"
  done; tot=$((tot+CORES))
  if [ -z "$prev" ]; then [ "$excl" = 0 ] || p "first EXCL"; else [ "$excl" = "$prev" ] || p "$tag EXCL"; fi; prev=$kl
done < mitm.conf
m=$(tr -d '[] ' < cores.txt | awk -F, -v k="$prev" -v h=$H 'BEGIN{n0=split("2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131 137 139 149 151 157 163 167 173 179 181 191 193 197 199",t," "); j=0; for(i=1;i<=n0;i++) if(t[i]!=h) s[++j]=t[i]} {if(NF!=60){n++; next} for(i=1;i<=k;i++) if($i!=s[i]){n++; break}} END{print n+0}')
[ "$m" = 0 ] || p "$m cores lack the first $prev primes"; [ "$tot" = "$NC" ] || p "mitm passes cover $tot != $NC"
grep -q PASS validation/mitm_test.log || p "mitm test"
grep -q "GATE OK main 46 identical" drive.log || p gate
for x in main_56 main_60 exc38_10; do t=${x%_*}; b=$(printf %03d ${x##*_})
  a=$(grep '^BLOCK' xcheck/${x}_old.log | sed 's/ tq.*//'); r=$(grep '^BLOCK' logs/${t}_$b.log | sed 's/ tq.*//')
  [ -n "$a" ] && [ "$a" = "$r" ] || p "xcheck $x"; done
[ $bad = 0 ] && echo "COMPLETE (h = 157: S>2 $NSUP, near $NNEAR, after witnesses < 1e6 $ND, open after root search $NC)"
