#!/bin/bash
# verify.sh (split1348): prints COMPLETE only if
#  (0) the CF engine reproduces cfbound/e4b.gp (gate59.log: 276,375 / 1,087 / 0);
#  (1) every job 0..39 has exactly one DONE line, with special=0 unres=0 surv=0 and stage 6 count 0, and there is no
#      SURVIVOR / SPECIAL / UNRESOLVED line in any job output;
#  (2) the families add up to 416,435,613, the independent floating-point recount (cf1 count, rerun here).
cd "$(dirname "$0")/prod" || exit 1
HERE=..; ok=1; bad() { echo "FAIL: $*"; ok=0; }; NJ=40
grep -q "GATE59 families 31441  q|W convergents 276375  hits p=q' 1087  integral splits 0" gate59.log || bad "gate59"
tot=0
for j in $(seq 0 $((NJ-1))); do
  n=$(grep -c "^JOB $j/$NJ .* DONE$" job_$j.out 2>/dev/null); n=${n:-0}
  [ "$n" = 1 ] || { bad "job $j: $n DONE lines"; continue; }
  l=$(grep "^JOB $j/$NJ .* DONE$" job_$j.out)
  echo "$l" | grep -q " special=0 " || bad "job $j special"; echo "$l" | grep -q " unres=0 " || bad "job $j unres"
  echo "$l" | grep -q " surv=0 " || bad "job $j survivors"
  echo "$l" | grep -q "stages=\[[0-9]*, [0-9]*, [0-9]*, [0-9]*, [0-9]*, [0-9]*, 0, 0\]" || bad "job $j stage 6"
  f=$(echo "$l" | sed 's/.* fam=\([0-9]*\) .*/\1/'); tot=$((tot+f))
done
cat job_*.out 2>/dev/null | grep -q "^SURVIVOR\|^SPECIAL\|^UNRESOLVED" && bad "SURVIVOR/SPECIAL/UNRESOLVED lines"
c=$(nice -n 19 $HERE/cf1_bin count | sed 's/.* = \([0-9]*\) .*/\1/')
[ "$c" = 416435613 ] || bad "independent recount $c"
[ "$tot" = "$c" ] || bad "families in jobs $tot != recount $c"
agg=$(cat job_*.out 2>/dev/null | grep "^JOB .* DONE$" | awk '{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="strong")s+=a[2]; if(a[1]=="weak")w+=a[2]; if(a[1]=="steps")st+=a[2]; if(a[1]=="flagged")fl+=a[2]; if(a[1]=="conv")cv+=a[2]; if(a[1]=="min_margin"&&(m==""||a[2]<m))m=a[2]; if(a[1]=="max_lnM"&&a[2]>M)M=a[2]}} END{printf "strong=%d weak=%d conv=%d steps=%d flagged=%d min_margin=%s max_lnM=%s", s,w,cv,st,fl,m,M}')
echo "families $tot (recount $c); $agg"
[ $ok = 1 ] && echo COMPLETE || echo "NOT COMPLETE"
