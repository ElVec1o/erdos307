#!/bin/bash
# verify_recount.sh : read-only independent recount of the branch H run (bash/awk/md5/sort; no Python; q/done NOT used).  Ported from verify179_recount.sh (2026-12-26),
# parameterised by H.conf and the plan/stage0 files: no constant of h = 179 inside.  Expected totals come from stage0/COUNT, the plan_* files and the
# STATE.md log lines (prep / Cprep / T1Cprep), cross-checked against the raw files.
# Usage: nice -n 19 ./verify_recount.sh > verify_recount.out      Prints PASS/FAIL lines and a final TOTAL.
cd "$(dirname "$0")"; . ./H.conf; bad=0
ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; bad=$((bad+1)); }
eq(){ [ "$2" = "$3" ] && ok "$1: $2" || no "$1: got $2 expected $3"; }
nl(){ cat "$@" 2>/dev/null | wc -l | tr -d ' '; }
echo "H=$H CORE_N=$CORE_N CANDB=$CANDB"
C0=$(cat stage0/COUNT); cv(){ echo "$C0" | tr ' ' '\n' | sed -n "s/^$1=//p"; }
eq "stage0 H" $(cv H) $H; eq "stage0 CORE_N" $(cv CORE_N) $CORE_N; eq "stage0 CANDB" $(cv CANDB) $CANDB
NSUP=$(cv NSUP); SUPMD5=$(cv SUPMD5); NNEAR=$(cv NNEAR)
sl(){ grep "$1" STATE.md | sed -nE "$2" | tail -1; }
# ---------- generic ----------
G=generic
NCH=$(cat $G/NCH)
eq "generic cores lines = stage0 NSUP" $(nl $G/generic_cores.txt) $NSUP
eq "generic_cores md5 (file order) = stage0 SUPMD5" "$(md5 -q $G/generic_cores.txt)" $SUPMD5
eq "generic/sorted.md5 (written by prep: md5 of the file in file order) = md5 of generic_cores.txt" "$(cat $G/sorted.md5)" "$(md5 -q $G/generic_cores.txt)"
echo "generic_cores sorted (LC_ALL=C sort) md5, MEASURED here (NOT equal to sorted.md5; the file is not sorted, see VERIFICATION.md): $(LC_ALL=C sort $G/generic_cores.txt | md5 -q)"
eq "every core line has $CORE_N primes (awk NF)" $(awk -v n=$CORE_N 'NF!=n' $G/generic_cores.txt | wc -l | tr -d ' ') 0
eq "STATE prep line: cores" "$(sl ' prep: generic cores' 's/.*generic cores ([0-9]+),.*/\1/p')" $NSUP
eq "STATE prep line: chunks" "$(sl ' prep: generic cores' 's/.*cores [0-9]+, ([0-9]+) chunks.*/\1/p')" $NCH
eq "rs chunk files present" $(ls $G/rs/*.s1 | wc -l | tr -d ' ') $NCH
t=0; o=0; cc=0
for i in $(seq 0 $((NCH-1))); do n=$(printf %02d $i)
  for x in s1 cert wd.log rs.log; do [ -s $G/rs/$n.$x ] || no "rs/$n.$x missing"; done; [ -e $G/rs/$n.open ] || no "rs/$n.open missing"
  a=$(nl $G/rs/$n.s1); c=$(nl $G/rs/$n.cert); p=$(nl $G/rs/$n.open)
  [ $((c+p)) = $a ] || no "rs chunk $n: cert $c + open $p != s1 $a"
  grep -q '^DONE' $G/rs/$n.rs.log && grep -q 'HIT 0' $G/rs/$n.rs.log || no "rs chunk $n DONE/HIT 0"
  t=$((t+a)); o=$((o+p)); cc=$((cc+c)); done
OPEN=$o
echo "rs: s1 total $t cert total $cc open total $o over $NCH chunks"
eq "STATE Cprep line open total" "$(sl 'Cprep: open' 's/.*Cprep: open ([0-9]+) cores.*/\1/p')" $OPEN
eq "open_all lines" $(nl $G/open_all.txt) $OPEN
eq "open_all duplicate lines" $(sort $G/open_all.txt | uniq -d | wc -l | tr -d " ") 0
eq "open_all lines not in generic_cores" $(LC_ALL=C sort $G/open_all.txt | LC_ALL=C comm -23 - <(LC_ALL=C sort $G/generic_cores.txt) | wc -l | tr -d " ") 0
eq "open_all == cat rs/*.open" "$(cat $G/rs/??.open | md5 -q)" "$(md5 -q $G/open_all.txt)"
eq "chunk lines: every s1 core is a generic core (cat rs/*.s1 vs generic_cores subset)" $(cat $G/rs/??.s1 | LC_ALL=C sort | LC_ALL=C comm -23 - <(LC_ALL=C sort $G/generic_cores.txt) | wc -l | tr -d ' ') 0
wd=$(cat $G/rs/??.wd.log | sed -E 's/.*survivors ([0-9]+).*/\1/' | awk '{s+=$1} END{print s}')
eq "wit_deep survivors == sum s1 lines" $wd $t
# wheel groups
NW=$(ls $G/wheel/w_*.log | wc -l | tr -d ' '); w=0; wc=0
for g in $(seq 0 $((NW-1))); do f=$G/wheel/w_$(printf %02d $g).log
  if grep -q "^DONE L 2000000000000 .* survivors 0 " $f 2>/dev/null; then w=$((w+1)); else no "wheel $g"; fi
  grep -q "^GROUP $g cores" $f || no "wheel $g: no GROUP $g line"
  grep -q "loaded: $OPEN " $f || no "wheel $g: loaded count != $OPEN"
  c=$(sed -nE 's/^DONE L [0-9]+ cores ([0-9]+) .*/\1/p' $f); wc=$((wc+c)); done
eq "wheel groups DONE survivors 0 (of $NW)" $w $NW
eq "wheel: sum of group cores = open total (partition)" $wc $OPEN
echo "wheel skip fields: $(cat $G/wheel/w_*.log | sed -nE 's/^DONE .*\(skip ([0-9]+)\).*/\1/p' | sort -n | uniq -c | tr '\n' ' ')"
# generic mitm
mc=0; NMF=$(ls $G/mitm/plan_mc* | wc -l | tr -d ' '); stb=$(grep 'Cprep: open' STATE.md | tail -1 | sed -nE 's/.*blocks ([0-9 ]+)$/\1/p'); i=0
for pf in $G/mitm/plan_mc*; do m=${pf##*plan_}; i=$((i+1)); f=$G/$m; nb=$(cat $pf); mc=$((mc+$(nl $f)))
  eq "plan $m (STATE Cprep blocks field $i)" $nb $(echo $stb | awk -v i=$i '{print $i}')
  d=$G/mitm/$m; miss=0
  for k in $(seq 0 $((nb-1))); do kk=$(printf %03d $k); l=$d/b$kk.line
    [ -s $l ] || { miss=$((miss+1)); continue; }
    [ "$(grep -c '^BLOCK' $l)" = 1 ] && head -1 $l | awk -v k=$k '$1=="BLOCK" && $2==k && /full 0/ {r=1} END{exit !r}' || { no "$m b$kk.line bad"; }
    c=$((k/8*8)); [ -s $d/call_$c.out ] || { no "$m call_$c.out missing"; continue; }
    [ "$(grep -c "^BLOCK $k " $d/call_$c.out)" = 1 ] || no "$m block $k occurs $(grep -c "^BLOCK $k " $d/call_$c.out) times in call_$c.out"
    cmp -s <(sed 's/ tq.*//' $l) <(grep "^BLOCK $k " $d/call_$c.out | sed 's/ tq.*//') || no "$m block $k line differs from call_$c.out"
  done
  [ $miss = 0 ] && ok "$m: $nb of $nb block lines present" || no "$m missing $miss block lines"
  eq "$m b*.line files" $(ls $d/b*.line | wc -l | tr -d ' ') $nb
  ncall=$(( (nb+7)/8 )); np=$(ls $d/call_*.out | wc -l | tr -d ' '); eq "$m call files" $np $ncall
  for c in $(seq 0 8 $((nb-1))); do e=$((c+8)); [ $e -gt $nb ] && e=$nb
    ks=$(grep "^BLOCK" $d/call_$c.out | awk "{print \$2}" | sort -n | tr "\n" " "); ex=$(seq $c $((e-1)) | tr '\n' ' ')
    [ "$ks" = "$ex" ] || no "$m call_$c block set [$ks] != [$ex]"
    grep -q 'FULL 0' $d/call_$c.out || no "$m call_$c no FULL 0"
    grep -v '^BLOCK\|FULL 0\|^cores in file\|^$' $d/call_$c.out | grep -qi 'ALARM\|FULL [1-9]' && no "$m call_$c alarm text"
  done
  eq "$m 'cores in file' header = file lines" $(grep -h '^cores in file' $d/call_0.out | head -1 | sed -E 's/.*\(h=[0-9]+\) ([0-9]+) .*/\1/') $(nl $f)
done
eq "mitm files cores total" $mc $OPEN
eq "union of mitm files == open_all (sorted md5)" "$(cat $G/mcA_* | LC_ALL=C sort | md5 -q)" "$(LC_ALL=C sort $G/open_all.txt | md5 -q)"
echo "generic BLOCK 'full' fields nonzero: $(cat $G/mitm/mc*/b*.line | awk '{for(i=1;i<NF;i++) if($i=="full" && $(i+1)!=0) b++} END{print b+0}'); distinct hash fields: $(cat $G/mitm/mc*/b*.line | awk '{for(i=1;i<NF;i++) if($i=="hash") print $(i+1)}' | sort -u | wc -l | tr -d ' ')"
echo "generic: total blocks $(ls $G/mitm/mc*/b*.line | wc -l | tr -d ' ') ; call files $(ls $G/mitm/mc*/call_*.out | wc -l | tr -d ' ') ; times.log ALL DONE: $(grep -c 'ALL DONE' $G/mitm/times.log)"
# ---------- tails ----------
T=tails; FAMS="$(for K in $(cat $T/live.txt); do echo F$K; done | tr '\n' ' ') nc"; NLIVE=$(cat $T/live.txt | wc -w | tr -d ' ')
eq "live families (live.txt) vs mod4 files" $NLIVE $(grep -c . $T/w/F*.txt 2>/dev/null | awk -F: '{n++} END{print n+0}')
ten=0
for g in $FAMS; do d=$T/s1/$g; ex=$(cat $d/cores.txt.n); sc=0; sa=0; so=0; nc=0
  for f in $d/c_*; do n=${f##*c_}; sc=$((sc+$(nl $f))); nc=$((nc+1))
    a=$(nl $d/$n.s1); c=$(nl $d/$n.cert); p=$(nl $d/$n.open); [ $((c+p)) = $a ] || no "$g $n cert+open != s1"
    grep -q '^DONE' $d/$n.rs.log && grep -q 'HIT 0' $d/$n.rs.log || no "$g $n rs DONE/HIT0"
    { [ -s $d/$n.open ] && grep -q 'survivors 0 ' $d/$n.wheel; } || { [ ! -s $d/$n.open ] && grep -q 'no open cores' $d/$n.wheel; } || no "$g $n wheel survivors"
    sa=$((sa+a)); so=$((so+p)); done
  [ $sc = $ex ] && ok "tails s1/$g: $nc chunks, $sc cores = cores.txt.n" || no "tails s1/$g chunk lines $sc != $ex"
  eq "tails s1/$g core md5 file" "$(cat $d/c_* | md5 -q)" "$(cat $d/cores.txt.md5 2>/dev/null | awk '{print $1}' | head -1)"
  sv=$(sed -nE 's/.*surv ([0-9]+).*/\1/p' $d/sv.log 2>/dev/null | head -1); [ $g = nc ] || { [ "$sv" = "$sc" ] && ok "tails s1/$g sv.log surv $sv == cores" || no "tails s1/$g sv surv $sv != $sc"; }
  ten=$((ten+so)); echo "   s1/$g: wit_deep survivors $sa open $so"; done
eq "STATE T1Cprep open total" "$(sl 'T1Cprep:' 's/.*T1Cprep: ([0-9]+) open.*/\1/p')" $ten
tb=$(grep 'T1Cprep:' STATE.md | tail -1 | sed -nE 's/.*blocks ([0-9 ]+)$/\1/p')
eq "tails step-1 open total" $ten $(cat $T/mitm/mf_? | wc -l | tr -d ' ')
eq "mf union == concatenated s1 opens (same order)" "$(for g in $FAMS; do for f in $T/s1/$g/c_*; do cat $T/s1/$g/${f##*c_}.open; done; done | md5 -q)" "$(cat $T/mitm/mf_? | md5 -q)"
eq "mitm/open_all == mf" "$(md5 -q $T/mitm/open_all)" "$(cat $T/mitm/mf_? | md5 -q)"
i=0
for pf in $T/mitm/plan_mf_*; do m=${pf##*plan_}; i=$((i+1)); nb=$(cat $pf); d=$T/mitm/out_$m; miss=0
  eq "tails plan $m (STATE T1Cprep blocks field $i)" $nb $(echo $tb | awk -v i=$i '{print $i}')
  for k in $(seq 0 $((nb-1))); do kk=$(printf %03d $k); f=$d/k$kk.out
    [ -s $f ] && grep -q 'FULL 0' $f && [ "$(grep -c '^BLOCK' $f)" = 1 ] && head -n 50 $f | grep -q "^BLOCK $k .*full 0" || { miss=$((miss+1)); echo "   $m k$kk bad"; }
    c=$((k/8*8)); [ "$(grep -c "^BLOCK $k " $d/call_$c.out)" = 1 ] || no "$m block $k in call_$c"; done
  [ $miss = 0 ] && ok "tails $m: $nb of $nb blocks FULL 0" || no "tails $m $miss bad blocks"
  eq "tails $m k files" $(ls $d/k*.out | wc -l | tr -d ' ') $nb
  eq "tails $m call files" $(ls $d/call_*.out | wc -l | tr -d ' ') $(( (nb+7)/8 ))
  for c in $(seq 0 8 $((nb-1))); do e=$((c+8)); [ $e -gt $nb ] && e=$nb; ks=$(grep "^BLOCK" $d/call_$c.out | awk "{print \$2}" | sort -n | tr "\n" " "); [ "$ks" = "$(seq $c $((e-1)) | tr '\n' ' ')" ] || no "$m call_$c block set"; grep -q 'FULL 0' $d/call_$c.out || no "$m call_$c no FULL 0"; done
  eq "tails $m 'cores in file' = file lines" $(grep -h '^cores in file' $d/k000.out | head -1 | sed -E 's/.*\(h=[0-9]+\) ([0-9]+) .*/\1/') $(nl $T/mitm/$m); done
echo "tails mitm distinct hash fields: $(cat $T/mitm/out_mf_?/k*.out | awk '/^BLOCK/{for(i=1;i<NF;i++) if($i=="hash") print $(i+1)}' | sort -u | wc -l | tr -d ' '); nonzero full: $(cat $T/mitm/out_mf_?/k*.out | awk '/^BLOCK/{for(i=1;i<NF;i++) if($i=="full" && $(i+1)!=0) b++} END{print b+0}')"
# middle
for K in $(cat $T/live.txt); do g=F$K; d=$T/mid/$g; sc=0; for f in $d/c_*; do n=${f##*c_}; sc=$((sc+$(nl $f)))
    { [ -s $d/$n.open ] && grep -q 'survivors 0 ' $d/$n.wheel; } || { [ ! -s $d/$n.open ] && grep -q 'no open cores' $d/$n.wheel; } || no "mid $g $n wheel"
    a=$(nl $d/$n.s1); c=$(nl $d/$n.cert); p=$(nl $d/$n.open); [ $((c+p)) = $a ] || no "mid $g $n cert+open != s1"
    grep -q 'HIT 0' $d/$n.rs.log || no "mid $g $n HIT"; done
  [ $sc = $(cat $d/cores.txt.n) ] && ok "tails mid/$g: $(ls $d/c_* | wc -l | tr -d ' ') chunks, $sc cores" || no "mid/$g lines"; done
# band: 64 offsets per family + edge
for K in $(cat $T/live.txt); do g=F$K; d=$T/band/$g; m=0; for o in $(seq 0 63); do f=$d/o_$o
    [ "$(nl $f.in)" = 7 ] && grep -q '^RESULT' $f.res && grep -q '^EXACT .* hits 0 surv 0$' $f.ex || { m=$((m+1)); echo "   band $g off $o bad"; }
    head -5 $f.in | tail -1 | awk -v o=$o '$1==64 && $2==o {r=1} END{exit !r}' || { m=$((m+1)); echo "   band $g off $o: stride/offset line differs"; }; done
  [ "$(grep -c '^RESULT' $d/edge.res)" = 64 ] && grep -q 'hits 0 surv 0$' $d/edge.ex && ok "band $g edge 64 RESULT" || no "band $g edge"
  [ $m = 0 ] && ok "band $g: 64/64 offsets .in/.res/.ex consistent" || no "band $g $m bad offsets"
  echo "   band $g: SURV/hit lines in res: $(cat $d/o_*.res $d/edge.res | grep -c '^SURV\|^SAMESURV\|^HIT')"; done
eq "band families dirs" $(ls -d $T/band/F* | wc -l | tr -d ' ') $NLIVE
# subcritical
grep -q 'survivors 0 ' $T/sub/wheel && grep -q "^cores $NNEAR " $T/sub/wheel && ok "subcritical: $NNEAR cores, survivors 0; $(tail -1 $T/sub/wheel)" || no subcritical
grep -c '^GROUP' $T/sub/wheel | { read x; eq "sub groups" $x 32; }
grep "^DONE" $T/sub/wheel
eq "tails/DONE exists" $([ -s $T/DONE ] && echo 1 || echo 0) 1
echo "TOTAL failures: $bad"; [ $bad = 0 ] && echo ALLPASS
