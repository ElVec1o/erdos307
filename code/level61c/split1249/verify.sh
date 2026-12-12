#!/bin/bash
# verify.sh (split1249): prints COMPLETE only if
#  (0) the family lists and the plan are reproduced by fresh runs (families: B 49,962 / 31,442 alive, C 130,626 /
#      83,550 alive; plan.txt identical) and the independent f64 recount gives the plan's A_in and item counts per j;
#  (1) every unit of the plan has exactly one DONE line in prod/w*.out, with surv=0 (and for A: jfail=0, items equal
#      to the plan, no stage-4 pass); the A items per j sum to the plan's totals;
#  (2) the DONE units of B (C) cover the positions 0..N-1 of the alive list exactly once, and the distinct family
#      indices with FAMB (FAMC) lines are exactly the alive families; no SURVIVOR line, no SURVIVOR_FOUND, no JFAIL.
cd "$(dirname "$0")/prod" || exit 1
HERE=..; ok=1; bad() { echo "FAIL: $*"; ok=0; }
T=vtmp_$$; mkdir -p $T
# (0)
$HERE/memguard.sh 3000000 $HERE/s1249_bin families $T/fb.txt $T/fc.txt > $T/fam.log 2>&1
grep -q "FAMILIES_B eps=2^-30+1/96737070: 49962 .* alive 31442 DEAD 18520" $T/fam.log || bad "family B recount"
grep -q "FAMILIES_C eps=1/3001+1/96737070: 130626 alive 83550 DEAD 47076" $T/fam.log || bad "family C recount"
cmp -s $T/fb.txt families_B.txt || bad "families_B.txt differs from a fresh run"
cmp -s $T/fc.txt families_C.txt || bad "families_C.txt differs from a fresh run"
$HERE/memguard.sh 3000000 $HERE/s1249_bin plan families_B.txt families_C.txt $T/plan.txt > /dev/null 2>&1
cmp -s $T/plan.txt plan.txt || bad "plan.txt differs from a fresh run"
$HERE/memguard.sh 3000000 $HERE/s1249_bin recount 2>/dev/null | grep "^RECOUNT j=" | sed 's/RECOUNT j=\([0-9]*\) ain_listed=\([0-9]*\) items=\([0-9]*\)/\1 \2 \3/' > $T/rc.txt
grep "^# PLAN j=" plan.txt | sed 's/# PLAN j=\([0-9]*\) ain_listed=\([0-9]*\) ain_with_items=[0-9]* items=\([0-9]*\)/\1 \2 \3/' > $T/pl.txt
cmp -s $T/rc.txt $T/pl.txt || bad "independent recount differs from the plan"
echo "inputs: families, plan, recount checked"
# (1)
grep "^UNIT " plan.txt | awk '{print $2}' | sort > $T/units.txt
cat w*.out 2>/dev/null | grep "^DONE unit=" > $T/done.txt
sed 's/^DONE unit=\([^ ]*\) .*/\1/' $T/done.txt | sort > $T/doneu.txt
[ "$(uniq -d $T/doneu.txt | wc -l)" -eq 0 ] || bad "units with more than one DONE line: $(uniq -d $T/doneu.txt | head -3 | tr '\n' ' ')"
cmp -s $T/units.txt <(sort -u $T/doneu.txt) || bad "DONE units ($(sort -u $T/doneu.txt | wc -l)) != plan units ($(wc -l < $T/units.txt))"
grep -v " surv=0 " $T/done.txt | grep -q . && bad "DONE lines with survivors"
grep " kind=A " $T/done.txt | grep -v " jfail=0 " | grep -q . && bad "A units with an item whose z bound reaches M (jfail)"
# items per A unit = plan
grep "^UNIT A" plan.txt | sed 's/UNIT \([^ ]*\) .* items=\([0-9]*\)/\1 \2/' | sort > $T/pa.txt
grep " kind=A " $T/done.txt | sed 's/DONE unit=\([^ ]*\) .* items=\([0-9]*\) rej.*/\1 \2/' | sort > $T/da.txt
cmp -s $T/pa.txt $T/da.txt || bad "A unit item counts differ from the plan"
for j in 0 1 2 3 4 5 6 7 8 9 10 11; do
  want=$(grep "^# PLAN j=$j " plan.txt | sed 's/.* items=//')
  got=$(grep " kind=A j=$j " $T/done.txt | sed 's/.* items=\([0-9]*\) .*/\1/' | awk '{s+=$1} END{print s+0}')
  [ "$want" = "$got" ] || bad "A j=$j items $got != plan $want"
done
cat w*.out | grep -q "^APASS stage=4" && bad "case A stage-4 pass (survivor)"
cat w*.out | grep -q "^JFAIL" && bad "JFAIL lines"
A=$(grep " kind=A " $T/done.txt | awk '{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="items")it+=a[2]; if(a[1]=="rej")rj+=a[2]; if(a[1]=="pass")ps+=a[2]; if(a[1]=="kchk")kc+=a[2]; if(a[1]=="minmarg"){if(mm==""||a[2]<mm)mm=a[2]}}} END{printf "items=%d rejected(w=0 mod q)=%d passes=%d kchk=%d min ln(M/zmax)=%s", it, rj, ps, kc, mm}')
echo "case A: $A"
# (2)
for K in B C; do
  F=families_$K.txt; N=$(grep -c " | alive | " $F)
  grep " kind=$K " $T/done.txt | sed 's/.* pos=\([0-9]*\)\.\.\([0-9]*\) nfam=\([0-9]*\) .*/\1 \2 \3/' | sort -n > $T/r$K.txt
  awk -v n=$N 'BEGIN{e=0; ok=1} {if($1!=e||$2-$1!=$3)ok=0; e=$2} END{if(e!=n)ok=0; print ok}' $T/r$K.txt | grep -q 1 || bad "case $K: DONE units do not partition 0..$N"
  awk -F' \\| ' '$3=="alive"{print $1}' $F | sort > $T/alive$K.txt
  cat w*.out | grep "^FAM$K .* DONE$" | sed 's/^FAM. i=\([0-9]*\) .*/\1/' | sort -u > $T/got$K.txt
  cmp -s $T/alive$K.txt $T/got$K.txt || bad "case $K: FAM$K lines ($(wc -l < $T/got$K.txt)) != alive families ($N)"
  cat w*.out | grep "^FAM$K " | grep -v " surv=0 " | grep -q . && bad "case $K: FAM$K lines with survivors"
  S=$(grep " kind=$K " $T/done.txt | awk '{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="nfam")f+=a[2]; if(a[1]=="cand")c+=a[2]; if(a[1]=="inwin"||a[1]=="casc")w+=a[2]}} END{printf "families=%d cand=%d %s=%d", f, c, "'$( [ $K = B ] && echo inwin || echo cascade_pass )'", w}')
  echo "case $K: $S"
done
cat w*.out | grep -q "^SURVIVOR" && bad "SURVIVOR lines"
[ -e SURVIVOR_FOUND ] && bad "SURVIVOR_FOUND present"
rm -rf $T
[ $ok = 1 ] && echo COMPLETE || echo "NOT COMPLETE"
