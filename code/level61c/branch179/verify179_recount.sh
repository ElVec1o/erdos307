#!/bin/bash
# verify179_recount.sh : read-only independent recount of branch 179 (bash/awk/md5; no Python, no queue state q/done used).
# Usage: nice -n 19 ./verify179_recount.sh   Prints PASS/FAIL lines and a final TOTAL.
cd "$(dirname "$0")"; bad=0
ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; bad=$((bad+1)); }
eq(){ [ "$2" = "$3" ] && ok "$1: $2" || no "$1: got $2 expected $3"; }
nl(){ cat "$@" 2>/dev/null | wc -l | tr -d ' '; }
# ---------- generic ----------
G=generic
eq "generic cores lines" $(nl $G/generic_cores.txt) 3871701
eq "generic sorted md5" "$(sort $G/generic_cores.txt | md5 -q)" "$(cat $G/sorted.md5)"
eq "sorted md5 vs STATE.md" "$(cat $G/sorted.md5)" bfbf3eb382346c7dabcfdb0c64e06f5e
t=0; o=0; cs=0
for i in $(seq 0 64); do n=$(printf %02d $i)
  for x in s1 cert open wd.log rs.log; do [ -s $G/rs/$n.$x ] || [ $x = open ] || no "rs/$n.$x missing"; done
  a=$(nl $G/rs/$n.s1); c=$(nl $G/rs/$n.cert); p=$(nl $G/rs/$n.open)
  # s1 file = cores surviving wit_deep; cert+open must equal it
  [ $((c+p)) = $a ] || no "rs chunk $n: cert $c + open $p != s1 $a"
  grep -q '^DONE' $G/rs/$n.rs.log && grep -q 'HIT 0' $G/rs/$n.rs.log || no "rs chunk $n DONE/HIT 0"
  t=$((t+a)); o=$((o+p)); done
eq "rs: open total over 65 chunks" $o 557088
eq "open_all lines" $(nl $G/open_all.txt) 557088
eq "open_all duplicate lines" $(sort $G/open_all.txt | uniq -d | wc -l | tr -d " ") 0
eq "open_all lines not in generic_cores" $(sort $G/open_all.txt | comm -23 - <(sort $G/generic_cores.txt) | wc -l | tr -d " ") 0
eq "open_all == cat rs/*.open" "$(cat $G/rs/??.open | md5 -q)" "$(md5 -q $G/open_all.txt)"
wd=$(cat $G/rs/??.wd.log | sed -E 's/.*survivors ([0-9]+).*/\1/' | awk '{s+=$1} END{print s}')
eq "wit_deep survivors == sum s1 lines" $wd $t
# wheel groups
w=0; wc=0; for g in $(seq 0 31); do f=$G/wheel/w_$(printf %02d $g).log
  if grep -q "^DONE L 2000000000000 .* survivors 0 " $f 2>/dev/null; then w=$((w+1)); else no "wheel $g"; fi
  c=$(sed -nE 's/^DONE L [0-9]+ cores ([0-9]+) .*/\1/p' $f); wc=$((wc+c)); done
eq "wheel groups DONE survivors 0" $w 32
# each core appears in exactly one group? 'cores' of a group log counts cores in that group; open_all is partitioned by residue
eq "wheel: sum of group cores = open_all (partition, each core in one group)" $wc 557088
# mitm
mc=0
for m in mcA_0 mcA_1 mcR_0; do f=$G/$m; nb=$(cat $G/mitm/plan_$m); mc=$((mc+$(nl $f)))
  exp=0; case $m in mcA_0) exp=101;; mcA_1) exp=96;; mcR_0) exp=83;; esac; eq "plan $m" $nb $exp
  d=$G/mitm/$m; miss=0; dup=0
  for k in $(seq 0 $((nb-1))); do kk=$(printf %03d $k); l=$d/b$kk.line
    [ -s $l ] || { miss=$((miss+1)); continue; }
    [ "$(grep -c '^BLOCK' $l)" = 1 ] && head -1 $l | awk -v k=$k '$1=="BLOCK" && $2==k && /full 0/ {r=1} END{exit !r}' || { no "$m b$kk.line bad"; }
    # same line inside the call file of its call
    c=$((k/8*8)); [ -s $d/call_$c.out ] || { no "$m call_$c.out missing"; continue; }
    [ "$(grep -c "^BLOCK $k " $d/call_$c.out)" = 1 ] || no "$m block $k occurs $(grep -c "^BLOCK $k " $d/call_$c.out) times in call_$c.out"
    cmp -s <(sed 's/ tq.*//' $l) <(grep "^BLOCK $k " $d/call_$c.out | sed 's/ tq.*//') || no "$m block $k line differs from call_$c.out"
  done
  [ $miss = 0 ] && ok "$m: $nb of $nb block lines present" || no "$m missing $miss block lines"
  ncall=$(( (nb+7)/8 )); np=$(ls $d/call_*.out | wc -l | tr -d ' '); eq "$m call files" $np $ncall
  for c in $(seq 0 8 $((nb-1))); do e=$((c+8)); [ $e -gt $nb ] && e=$nb
    ks=$(grep "^BLOCK" $d/call_$c.out | awk "{print \$2}" | sort -n | tr "\n" " "); ex=$(seq $c $((e-1)) | tr '\n' ' ')
    [ "$ks" = "$ex" ] || no "$m call_$c block set [$ks] != [$ex]"
    grep -q '^FULL 0' $d/call_$c.out || grep -q 'FULL 0' $d/call_$c.out || no "$m call_$c no FULL 0"
    grep -v '^BLOCK\|FULL 0\|^cores in file\|^$' $d/call_$c.out | grep -qi 'ALARM\|FULL [1-9]' && no "$m call_$c alarm text"
  done
done
eq "mcA_0+mcA_1+mcR_0 cores" $mc 557088
eq "union of mitm files == open_all (sorted md5)" "$(cat $G/mcA_0 $G/mcA_1 $G/mcR_0 | sort | md5 -q)" "$(sort $G/open_all.txt | md5 -q)"
echo "generic BLOCK 'full' fields all 0: $(cat $G/mitm/mc*/b*.line | awk '{for(i=1;i<NF;i++) if($i=="full" && $(i+1)!=0) b++} END{print b+0}') nonzero; distinct hash fields: $(cat $G/mitm/mc*/b*.line | awk '{for(i=1;i<NF;i++) if($i=="hash") print $(i+1)}' | sort -u | tr '\n' ' ')"
echo "generic: total blocks $(ls $G/mitm/mc*/b*.line | wc -l | tr -d ' ') ; call files $(ls $G/mitm/mc*/call_*.out | wc -l | tr -d ' ') ; times.log ALL DONE: $(grep -c 'ALL DONE' $G/mitm/times.log)"
# ---------- tails ----------
T=tails
ten=0; cores_all=0
for g in F1 F4 F5 F7 F9 F10 F12 F13 nc; do d=$T/s1/$g; ex=$(cat $d/cores.txt.n); sc=0; sa=0; so=0; nc=0
  for f in $d/c_*; do n=${f##*c_}; sc=$((sc+$(nl $f))); nc=$((nc+1))
    a=$(nl $d/$n.s1); c=$(nl $d/$n.cert); p=$(nl $d/$n.open); [ $((c+p)) = $a ] || no "$g $n cert+open != s1"
    grep -q '^DONE' $d/$n.rs.log && grep -q 'HIT 0' $d/$n.rs.log || no "$g $n rs DONE/HIT0"
    [ -s $d/$n.open ] && { grep -q 'survivors 0 ' $d/$n.wheel || no "$g $n wheel survivors"; } || grep -q 'no open cores' $d/$n.wheel || no "$g $n empty-open wheel"
    sa=$((sa+a)); so=$((so+p)); done
  [ $sc = $ex ] && ok "tails s1/$g: $nc chunks, $sc cores = cores.txt.n" || no "tails s1/$g chunk lines $sc != $ex"
  # sv.log cand/surv: surv equals cores
  sv=$(sed -nE 's/.*surv ([0-9]+).*/\1/p' $d/sv.log 2>/dev/null | head -1); [ $g = nc ] || { [ "$sv" = "$sc" ] && ok "tails s1/$g sv.log surv $sv == cores" || no "tails s1/$g sv surv $sv != $sc"; }
  ten=$((ten+so)); echo "   s1/$g: wit_deep survivors $sa open $so"; done
eq "tails step-1 open total" $ten 290668
eq "mf files lines" $(nl $T/mitm/mf_0 $T/mitm/mf_1 $T/mitm/mf_2) 290668
eq "mf union == concatenated s1 opens" "$(for g in F1 F4 F5 F7 F9 F10 F12 F13 nc; do for f in $T/s1/$g/c_*; do cat $T/s1/$g/${f##*c_}.open; done; done | md5 -q)" "$(cat $T/mitm/mf_0 $T/mitm/mf_1 $T/mitm/mf_2 | md5 -q)"
eq "mitm/open_all == mf" "$(md5 -q $T/mitm/open_all)" "$(cat $T/mitm/mf_0 $T/mitm/mf_1 $T/mitm/mf_2 | md5 -q)"
for m in mf_0 mf_1 mf_2; do nb=$(cat $T/mitm/plan_$m); d=$T/mitm/out_$m; miss=0
  for k in $(seq 0 $((nb-1))); do kk=$(printf %03d $k); f=$d/k$kk.out
    [ -s $f ] && grep -q 'FULL 0' $f && [ "$(grep -c '^BLOCK' $f)" = 1 ] && head -n 50 $f | grep -q "^BLOCK $k .*full 0" || { miss=$((miss+1)); echo "   $m k$kk bad"; }
    c=$((k/8*8)); [ "$(grep -c "^BLOCK $k " $d/call_$c.out)" = 1 ] || no "$m block $k in call_$c"; done
  [ $miss = 0 ] && ok "tails $m: $nb of $nb blocks FULL 0" || no "tails $m $miss bad blocks"
  eq "tails $m call files" $(ls $d/call_*.out | wc -l | tr -d ' ') $(( (nb+7)/8 ))
  for c in $(seq 0 8 $((nb-1))); do e=$((c+8)); [ $e -gt $nb ] && e=$nb; ks=$(grep "^BLOCK" $d/call_$c.out | awk "{print \$2}" | sort -n | tr "\n" " "); [ "$ks" = "$(seq $c $((e-1)) | tr '\n' ' ')" ] || no "$m call_$c block set"; done
  echo "   $m cores in file: $(grep -h '^cores in file' $d/k000.out | head -1 | sed -E 's/.*file \(h=179\) ([0-9]+) .*selected.* ([0-9]+) sources.*/\1 selected \2/')"; done
echo "tails mitm hash fields distinct: $(cat $T/mitm/out_mf_?/k*.out | awk '/^BLOCK/{for(i=1;i<NF;i++) if($i=="hash") print $(i+1)}' | sort -u | tr '\n' ' ')"
# middle: every s1-like chunk of mid has wheel
for g in F1 F4 F5 F7 F9 F10 F12 F13; do d=$T/mid/$g; sc=0; for f in $d/c_*; do n=${f##*c_}; sc=$((sc+$(nl $f)))
    [ -s $d/$n.open ] && { grep -q 'survivors 0 ' $d/$n.wheel || no "mid $g $n wheel"; } || grep -q 'no open cores' $d/$n.wheel || no "mid $g $n"
    grep -q 'HIT 0' $d/$n.rs.log || no "mid $g $n HIT"; done
  [ $sc = $(cat $d/cores.txt.n) ] && ok "tails mid/$g: $(ls $d/c_* | wc -l | tr -d ' ') chunks, $sc cores" || no "mid/$g lines"; done
# band: 64 offsets per family + edge
for g in F1 F4 F5 F7 F9 F10 F12 F13; do d=$T/band/$g; m=0; for o in $(seq 0 63); do f=$d/o_$o
    [ "$(nl $f.in)" = 7 ] && grep -q '^RESULT' $f.res && grep -q '^EXACT .* hits 0 surv 0$' $f.ex || { m=$((m+1)); echo "   band $g off $o bad"; }
    head -5 $f.in | tail -1 | awk -v o=$o '$1==64 && $2==o {r=1} END{exit !r}' || echo "   band $g off $o: stride/offset line differs"; done
  [ "$(grep -c '^RESULT' $d/edge.res)" = 64 ] && grep -q 'hits 0 surv 0$' $d/edge.ex && ok "band $g edge 64 RESULT" || no "band $g edge"
  [ $m = 0 ] && ok "band $g: 64/64 offsets .in/.res/.ex consistent" || no "band $g $m bad offsets"
  echo "   band $g: SURV/hit lines in res: $(cat $d/o_*.res $d/edge.res | grep -c '^SURV\|^SAMESURV\|^HIT')"; done
grep -q 'survivors 0 ' $T/sub/wheel && grep -q '^cores 99 ' $T/sub/wheel && ok "subcritical: 99 cores, survivors 0" || no subcritical
grep -c '^GROUP' $T/sub/wheel | { read x; eq "sub groups" $x 32; }
echo "TOTAL failures: $bad"; [ $bad = 0 ] && echo ALLPASS
