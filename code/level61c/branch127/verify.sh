#!/bin/bash
# read-only completeness check for the branch H of branch.conf; prints COMPLETE or the list of problems.
# (the root-search certificates are re-checked by ./verify_rs.sh, the batch-gcd ones by bg_chk.gp: their logs are read here)
cd "$(dirname "$0")"; . ./branch.conf; bad=0; p(){ echo "PROBLEM: $*"; bad=1; }
n(){ echo $(($(cat "$@" 2>/dev/null | wc -l))); }
NSUP=$(n near_cores.txt.sup); NNEAR=$(n near_cores.txt)
grep -q "^branch h = $H: " validation/near.log || p "near.log is not for h = $H"
grep -q "cores with S > 2 (certified): $NSUP   ambiguous: 0 " validation/near.log || p "near.log: count != $NSUP or ambiguous cores"
grep -q 'no 59-set within 1e-7 of 2: true' validation/near.log || p "near.log: 59-set"
grep -q 'truncated loops (must be 0): 0' validation/near.log || p "near.log: truncated"
grep -q "subcritical cores with 2 - 1e-8 < S < 2: $NNEAR\$" validation/near.log || p "near.log: near cores != $NNEAR"
w=$(awk -v h=$H '$1=="h="&&$2==h{print $3" "$8}' validation/wit.log); [ $NSUP = 0 ] && w="0 0"
[ "$w" = "$NSUP 0" ] || p "wit.log: second enumeration [$w] != [$NSUP 0]"
grep -q 'ambiguous=0 ' validation/wit.log || p "wit.log: ambiguous"
if [ $NNEAR -gt 0 ]; then
  ym=$(sed -n 's/^largest tail bound over these cores: //p' validation/near.log)
  l=$(grep '^DONE' validation/wheel_near_fast.log); L=$(echo "$l" | awk '{print $3}')
  [ -n "$L" ] && [ "$L" -gt "$ym" ] || p "near wheel limit [$L] not above the tail bound $ym"
  echo "$l" | grep -q "^DONE L $L cores $NNEAR .* survivors 0 " || p "near wheel DONE line"
  grep -q SURVIVOR validation/wheel_near_fast.log validation/wheel_near_old.log && p "near wheel SURVIVOR"
fi
ND=$(n wit_deep_survivors.txt)
grep -q "^GP deep: cores in $NSUP .* survivors $ND " validation/wit_deep.log || p "wit_deep.log: not $NSUP -> $ND"
NK=$(n bg/cert.txt); NB=$(n bg_survivors.txt); [ $((NK+NB)) = $ND ] || p "batch gcd: $NK + $NB != $ND"
grep -q "certificates: $NK ok $NK bad 0  open $NB  input $ND  partition problems 0  BG VERIFIED" validation/bg_chk.log || p "bg_chk.log"
NC=$(n cores.txt)
if [ $NB -gt 0 ]; then
  nch=$(ls rs/chunk_???.txt 2>/dev/null | wc -l); nch=$((nch+0)); [ $nch = $(( (NB+1999)/2000 )) ] || p "root-search chunks $nch"
  cat rs/chunk_???.txt | cmp -s - bg_survivors.txt || p "rs chunks are not bg_survivors.txt"
  k=$(grep -l '^DONE' logs/rs_???.log 2>/dev/null | wc -l); k=$((k+0)); [ $k = $nch ] || p "root-search logs with DONE: $k/$nch"
  cat logs/rs_???.log 2>/dev/null | grep -q '^HIT' && p "root-search HIT line (double square: examine)"
  n1=$(n rs/cert_???.txt); [ $((n1+NC)) = $NB ] || p "root search: closed $n1 + open $NC != $NB"
  cat rs/open_???.txt 2>/dev/null | cmp -s - cores.txt || p "cores.txt is not the concatenation of rs/open_*.txt"
  tail -1 validation/verify_rs.log | grep -q '^RS VERIFIED' || p "verify_rs.log"
  [ $(grep -c ' VERIFIED' validation/verify_rs.log) = $((nch+1)) ] || p "verify_rs.log: chunks"
else [ $NC = 0 ] || p "cores.txt not empty"; fi
if [ $NC -gt 0 ]; then
  k=$(grep -l '^DONE L 2000000000000' logs/wheel_??.log 2>/dev/null | wc -l); k=$((k+0)); [ $k = 32 ] || p "wheel logs with DONE: $k/32"
  cat logs/wheel_??.log | grep -q 'SURVIVOR' && p "wheel SURVIVOR line"
  c=$(cat logs/wheel_??.log | grep '^DONE' | awk '{for(i=1;i<=NF;i++) if($i=="cores") s+=$(i+1)} END{print s+0}'); [ "$c" = "$NC" ] || p "wheel cores sum $c != $NC"
  cat logs/wheel_??.log | grep '^DONE' | grep -vq 'survivors 0' && p "wheel DONE with survivors != 0"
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
  # the passes partition the cores: lines TAG KL EXCL NB, first EXCL = 0, EXCL of a line = KL of the previous one
  prev=""; last=""
  while read -r tag kl excl nb; do case "$tag" in ''|\#*) continue;; esac
    chk $tag $kl $excl $nb
    if [ -z "$prev" ]; then [ "$excl" = 0 ] || p "first pass must have EXCL 0"; else [ "$excl" = "$prev" ] || p "pass $tag: EXCL $excl != KL $prev of the previous pass"; fi
    prev=$kl; last=$kl
  done < mitm.conf
  [ "$tot" = "$NC" ] || p "mitm passes cover $tot cores != $NC"
  # every core contains the first $last primes of SEQ (the primes without H), so the last pass has no lower exclusion
  m=$(tr -d '[] ' < cores.txt | awk -F, -v k="$last" -v h=$H 'BEGIN{n0=split("2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131 137 139 149 151 157 163 167 173 179 181 191 193 197 199",t," "); j=0; for(i=1;i<=n0;i++) if(t[i]!=h) s[++j]=t[i]} {if(NF!=60){n++; next} for(i=1;i<=k;i++) if($i!=s[i]){n++; break}} END{print n+0}')
  [ "$m" = 0 ] || p "$m cores lack one of the first $last primes of SEQ"
  grep -q 'PASS' validation/mitm_test.log || p "mitm test"
  grep -q "WIN cores $NC of $NC not-covering 0 " validation/chk.log || p "chk.log windows"
  grep -q 'VT lines [1-9][0-9]* .* mismatches 0$' validation/chk.log || p "chk.log conditions"
  for K in 0 1; do tail -1 lane$K.log 2>/dev/null | grep -q "^LANE $K ALLDONE" || p "lane$K.log does not end in ALLDONE"; done
  tail -1 validation/xcheck.log 2>/dev/null | grep -q '^XCHECK OK' || p "xcheck.log (reference binaries) not OK"
fi
[ $bad = 0 ] && echo "COMPLETE (h = $H: S>2 $NSUP, near $NNEAR, after witnesses < 1e6 $ND, after batch gcd $NB, open after root search $NC)"
