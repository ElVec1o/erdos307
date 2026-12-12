#!/bin/bash
# verify_two.sh (split1348): prints COMPLETE only if
#  (1) every Part CF job 0..999 has exactly one DONE line with special=0 unres=0 surv=0 and stage 6 count 0; the
#      u counts add up to 148,503 (primes in (3000, 2*10^6]) and the pairs to the independent recount (cf2_bin
#      paircount, rerun here);
#  (2) every Part L job 0..999 has exactly one DONE line with surv=0 and families_total=31481, and the families add
#      up to 31,481 (the count of cf2_bin fam2, rerun here);
#  (3) no SURVIVOR / SPECIAL / UNRESOLVED / STOPPED line in any output, and no memguard kill.
cd "$(dirname "$0")/prod2" || exit 1
HERE=..; ok=1; bad() { echo "FAIL: $*"; ok=0; }; NJC=1000; NJL=1000
tu=0; tp=0
for j in $(seq 0 $((NJC-1))); do
  n=$(grep -c "^CFJOB $j/$NJC .* DONE$" cf_$j.out 2>/dev/null); n=${n:-0}
  [ "$n" = 1 ] || { bad "cf job $j: $n DONE lines"; continue; }
  l=$(grep "^CFJOB $j/$NJC .* DONE$" cf_$j.out)
  echo "$l" | grep -q " special=0 " || bad "cf job $j special"; echo "$l" | grep -q " unres=0 " || bad "cf job $j unres"
  echo "$l" | grep -q " surv=0 " || bad "cf job $j survivors"
  echo "$l" | grep -q "stages=\[[0-9]*, [0-9]*, [0-9]*, [0-9]*, [0-9]*, [0-9]*, 0, 0\]" || bad "cf job $j stage 6"
  tu=$((tu + $(echo "$l" | sed 's/.* u_count=\([0-9]*\) .*/\1/'))); tp=$((tp + $(echo "$l" | sed 's/.* pairs=\([0-9]*\) .*/\1/')))
done
pc=$(nice -n 19 $HERE/cf2_bin paircount); cu=$(echo "$pc" | sed 's/.*u_count=\([0-9]*\) .*/\1/'); cp=$(echo "$pc" | sed 's/.* pairs=\([0-9]*\) .*/\1/')
[ "$tu" = 148503 ] && [ "$cu" = 148503 ] || bad "u count $tu / recount $cu"
[ "$tp" = "$cp" ] || bad "pairs $tp != recount $cp"
tf=0
for j in $(seq 0 $((NJL-1))); do
  n=$(grep -c "^LJOB $j/$NJL .* DONE$" l_$j.out 2>/dev/null); n=${n:-0}
  [ "$n" = 1 ] || { bad "l job $j: $n DONE lines"; continue; }
  l=$(grep "^LJOB $j/$NJL .* DONE$" l_$j.out)
  echo "$l" | grep -q " surv=0 " || bad "l job $j survivors"
  echo "$l" | grep -q " families_total=31481 " || bad "l job $j families_total"
  tf=$((tf + $(echo "$l" | sed 's/.* fam=\([0-9]*\) .*/\1/')))
done
fc=$(nice -n 19 $HERE/cf2_bin fam2 | sed 's/.*(t_W != 3: \([0-9]*\)).*/\1/')
[ "$tf" = 31481 ] && [ "$fc" = 31481 ] || bad "families $tf / fam2 $fc"
cat cf_*.out l_*.out 2>/dev/null | grep -q "SURVIVOR\|SPECIAL\|UNRESOLVED\|STOPPED" && bad "SURVIVOR/SPECIAL/UNRESOLVED/STOPPED lines"
grep -q "killed=1" memguard.log 2>/dev/null && bad "memguard kill"
aggc=$(cat cf_*.out | grep "^CFJOB .* DONE$" | awk '{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="strong")s+=a[2]; if(a[1]=="weak")w+=a[2]; if(a[1]=="flagged")fl+=a[2]; if(a[1]=="conv")cv+=a[2]; if(a[1]=="min_margin"&&(m==""||a[2]<m))m=a[2]}} END{printf "strong=%d weak=%d conv=%d flagged=%d min_margin=%s", s,w,cv,fl,m}')
aggl=$(cat l_*.out | grep "^LJOB .* DONE$" | sed 's/C2: cand/c2cand/; s/C2.*work=/c2work=/' | awk '{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="cand")c+=a[2]; if(a[1]=="narrow")n+=a[2]; if(a[1]=="pass")p+=a[2]; if(a[1]=="exact")e+=a[2]; if(a[1]=="c2cand")c2+=a[2]; if(a[1]=="casc")cs+=a[2]}} END{printf "C1 cand=%d narrow=%d crt_pass=%d exact=%d  C2 cand=%d cascade_pass=%d", c,n,p,e,c2,cs}')
echo "Part CF: u=$tu pairs=$tp (recount $cp); $aggc"
echo "Part L : families=$tf (fam2 $fc); $aggl"
[ $ok = 1 ] && echo COMPLETE || echo "NOT COMPLETE"
