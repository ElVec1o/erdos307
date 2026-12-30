#!/bin/bash
# verify_recount.sh (branch191, plan A; rewritten from the branch181 script for the new unit structure, 2026-12-27): read-only independent recount of the finished run.
# bash/awk/md5/sort only, q/done NOT used.  Usage: nice -n 19 ./verify_recount.sh > verify_recount.out.   Prints PASS/FAIL lines and a final TOTAL.  NOT RUN at full size (no data yet); run on the mini-queue folder in the gates.
cd "$(dirname "$0")"; . ./H.conf; bad=0
ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; bad=$((bad+1)); }
eq(){ [ "$2" = "$3" ] && ok "$1: $2" || no "$1: got $2 expected $3"; }
nl(){ cat "$@" 2>/dev/null | wc -l | tr -d ' '; }
echo "H=$H CORE_N=$CORE_N CANDB=$CANDB LCUT=$LCUT BPU=$BPU NB_SYNJ=$NB_SYNJ"
C0=$(cat stage0/COUNT); cv(){ echo "$C0" | tr ' ' '\n' | sed -n "s/^$1=//p"; }
eq "stage0 H" $(cv H) $H; eq "stage0 CORE_N" $(cv CORE_N) $CORE_N; NSUP=$(cv NSUP); SUPMD5=$(cv SUPMD5); NNEAR=$(cv NNEAR)
sl(){ grep "$1" STATE.md | sed -nE "$2" | tail -1; }
G=generic; NCH=$(cat $G/NCH)
eq "generic cores lines = NSUP" $(nl $G/generic_cores.txt) $NSUP; eq "generic_cores md5 = SUPMD5" "$(md5 -q $G/generic_cores.txt)" $SUPMD5
eq "every core line has $CORE_N primes" $(awk -F, -v n=$CORE_N 'NF!=n' $G/generic_cores.txt | wc -l | tr -d ' ') 0
t=0; o0=0; o=0; cc=0; gc=0
for i in $(seq 0 $((NCH-1))); do n=$(printf %02d $i)
  for x in s1 cert open0 open wd.log rs.log g1.log g1v.log; do [ -e $G/rs/$n.$x ] || no "rs/$n.$x missing"; done
  a=$(nl $G/rs/$n.s1); c=$(nl $G/rs/$n.cert); p0=$(nl $G/rs/$n.open0); p=$(nl $G/rs/$n.open)
  [ $((c+p0)) = $a ] || no "chunk $n: rs cert $c + open0 $p0 != s1 $a"
  grep -q '^DONE' $G/rs/$n.rs.log && grep -q 'HIT 0' $G/rs/$n.rs.log || no "chunk $n rs DONE/HIT 0"
  if [ $p0 -gt 0 ]; then grep -q ' HIT 0 ' $G/rs/$n.g1.log && grep -q 'bad 0$' $G/rs/$n.g1v.log || no "chunk $n g1 HIT 0 / g1_verify bad 0"
    k=$(sed -nE 's/^g1_verify: ([0-9]+) cert.*/\1/p' $G/rs/$n.g1v.log); [ "$k" = $((p0-p)) ] || no "chunk $n: g1 certificates $k != closed $((p0-p))"; gc=$((gc+k)); fi
  cmp -s $G/rs/$n.open $G/rs/$n.g1.open || [ $p0 = 0 ] || no "chunk $n: open != g1.open"
  t=$((t+a)); o0=$((o0+p0)); o=$((o+p)); cc=$((cc+c)); done
OPEN=$o; echo "rs+G1b: s1 $t, rs-certified $cc, open after rs $o0, closed by G1b $gc, open after G1b $o"
eq "wit_deep survivors == sum s1" "$(cat $G/rs/??.wd.log | sed -E 's/.*survivors ([0-9]+).*/\1/' | awk '{s+=$1} END{print s}')" $t
eq "STATE Afin open" "$(sl 'stage A done' 's/.*G1b X=[0-9]+\) ([0-9]+) of.*/\1/p')" $OPEN
eq "open_all lines" $(nl $G/open_all.txt) $OPEN; eq "open_all == cat rs/*.open" "$(cat $G/rs/??.open | md5 -q)" "$(md5 -q $G/open_all.txt)"
eq "open_all duplicates" $(sort $G/open_all.txt | uniq -d | wc -l | tr -d ' ') 0
eq "open_all lines not in generic_cores" $(LC_ALL=C sort $G/open_all.txt | LC_ALL=C comm -23 - <(LC_ALL=C sort $G/generic_cores.txt) | wc -l | tr -d ' ') 0
# stage B: synj2 ranges tile [1, LCUT], all open cores seen, survivors 0
W=$(( (LCUT + NB_SYNJ - 1) / NB_SYNJ )); prev=0; tp=0
for i in $(seq 0 $((NB_SYNJ-1))); do f=$G/synj/s_$(printf %02d $i).out; dl=$(grep '^DONE' $f | tail -1)
  echo "$dl" | grep -q "^DONE H $H .* cores $OPEN primes [0-9]* survivors 0 plants 0 found 0 " || no "synj $i DONE line [$dl]"
  grep -q '^SURV' $f && no "synj $i SURV lines"
  hi=$(echo "$dl" | sed -nE 's/.* L ([0-9]+) cores.*/\1/p'); lo=$(echo "$dl" | sed -nE 's/.* LO ([0-9]+) L .*/\1/p'); pr=$(echo "$dl" | sed -nE 's/.* primes ([0-9]+) survivors.*/\1/p')
  [ $i = 0 ] || [ "$lo" = $((prev+1)) ] || no "synj range $i starts at $lo, previous ended $prev"; prev=$hi; tp=$((tp+pr)); done
eq "synj ranges end at LCUT" $prev $LCUT; echo "synj primes tested (generic): $tp"
# generic mitm: range calls of BPU blocks
mc=0; stb=$(grep 'Cprep: open' STATE.md | tail -1 | sed -nE 's/.*blocks ([0-9 ]+)$/\1/p'); i=0
for pf in $G/mitm/plan_mcA_*; do m=${pf##*plan_}; i=$((i+1)); f=$G/$m; nb=$(cat $pf); mc=$((mc+$(nl $f))); d=$G/mitm/$m
  eq "plan $m (STATE field $i)" $nb $(echo $stb | awk -v i=$i '{print $i}'); [ -n "$TEST_MAXBLK" ] && [ $nb -gt $TEST_MAXBLK ] && nb=$TEST_MAXBLK; ncall=$(( (nb+BPU-1)/BPU )); eq "$m call files" $(ls $d/call_*.out | wc -l | tr -d ' ') $ncall
  for c in $(seq 0 $BPU $((nb-1))); do e=$((c+BPU)); [ $e -gt $nb ] && e=$nb; ks=$(grep '^BLOCK' $d/call_$c.out | awk '{print $2}' | sort -n | tr '\n' ' ')
    [ "$ks" = "$(seq $c $((e-1)) | tr '\n' ' ')" ] || no "$m call_$c block set [$ks]"; grep -q 'FULL 0' $d/call_$c.out || no "$m call_$c no FULL 0"
    grep '^BLOCK' $d/call_$c.out | awk '{for(i=1;i<NF;i++) if($i=="full" && $(i+1)!=0) x++} END{exit x>0}' || no "$m call_$c full nonzero"; done
  eq "$m 'cores in file' = file lines" $(grep -h '^cores in file' $d/call_0.out | head -1 | sed -E 's/.*\(h=[0-9]+\) ([0-9]+) .*/\1/') $(nl $f); done
eq "mitm files cores total" $mc $OPEN
# tails
T=tails; LIVE=$(if [ -n "$TEST_LIVE" ]; then echo $TEST_LIVE; else cat $T/live.txt; fi); NLIVE=$(echo $LIVE | wc -w | tr -d " "); echo "live families $NLIVE"
# S3: per-family U1_F / T*_F.  With a frozen table every live family's step-1 and band stamps must equal its table row and every step-1 core must be <= U1_F; without a table the global U1 / TSTAR apply.
TT=$T/tstar_table.txt; trow(){ if [ -s $TT ]; then awk -v k=$1 '$1 !~ /^#/ && $1==k {print $2, $3}' $TT; else echo "$TSTAR $U1"; fi; }
[ -s $TT ] && { [ -s $T/tstar_table.src ] && cmp -s $TT $T/tstar_table.src && ok "frozen table == tstar_table.src" || no "frozen table differs from tstar_table.src"; }
ntab=$(grep -vc '^#' $TT 2>/dev/null); [ -s $TT ] && [ -z "$TEST_LIVE" ] && eq "table rows = live families" $ntab $(echo $LIVE | wc -w | tr -d " ")
for K in $LIVE; do row=$(trow $K); [ -n "$row" ] || no "no table row for F$K"
  [ "$(cat $T/s1/F$K/TSTAR 2>/dev/null)" = "$row" ] || no "F$K step-1 stamp [$(cat $T/s1/F$K/TSTAR 2>/dev/null)] != table [$row]"
  [ "$(cat $T/band/F$K/TSTAR 2>/dev/null)" = "$row" ] || no "F$K band stamp != table [$row]"
  [ "$(sed -n 3p $T/band/F$K/o_0.in | wc -c)" -gt 3 ] || no "F$K band window line missing"
  u1f=${row#* }; grep -q "^DONE cls .* u in \[[0-9]*, $u1f\]" $T/s1/F$K/sv.log || no "F$K sv.log u range != U1_F $u1f"; done
echo "per-family stamps checked for $(echo $LIVE | wc -w | tr -d " ") live families (T*_F, U1_F)"
ten=0
for g in $(for K in $LIVE; do echo F$K; done) nc; do d=$T/s1/$g; sc=0
  for f in $d/c_*; do n=${f##*c_}; sc=$((sc+$(nl $f))); a=$(nl $f); c=$(nl $d/$n.cert); p=$(nl $d/$n.open); [ $((c+p)) = $a ] || no "$g $n cert+open != chunk"
    grep -q '^DONE' $d/$n.rs.log && grep -q 'HIT 0' $d/$n.rs.log || [ ! -s $f ] || no "$g $n rs DONE/HIT0"; ten=$((ten+p)); done
  [ $sc = $(cat $d/cores.txt.n) ] && ok "tails s1/$g: $sc cores" || no "tails s1/$g chunk lines"
  [ $g = nc ] || { [ -d $T/mid/$g ] && no "tails/mid/$g exists (S4 drops the middle row)"; } ; done
eq "STATE T1Cprep open total" "$(sl 'T1Cprep:' 's/.*T1Cprep: ([0-9]+) open.*/\1/p')" $ten
if [ $ten -gt 0 ]; then
  eq "tails open_all lines" $(nl $T/mitm/open_all) $ten
  prev=0; for i in $(seq 0 $((NB_SYNJ-1))); do f=$T/synj/t_$(printf %02d $i).out; dl=$(grep '^DONE' $f | tail -1)
    echo "$dl" | grep -q "^DONE H $H .* cores $ten primes [0-9]* survivors 0 plants 0 found 0 " || no "tails synj $i DONE [$dl]"; hi=$(echo "$dl" | sed -nE 's/.* L ([0-9]+) cores.*/\1/p'); lo=$(echo "$dl" | sed -nE 's/.* LO ([0-9]+) L .*/\1/p')
    [ $i = 0 ] || [ "$lo" = $((prev+1)) ] || no "tails synj range $i gap"; prev=$hi; done; eq "tails synj ends at LCUT" $prev $LCUT
  # G2 passes (mitm_g2h1, H1): plan_<p> / files_<p>; each call file must show ENDBLK = its blocks, BF = blocks x files with full 0, DONEF x files full 0, no FULL lines, FILEINFO selected == cores; H1 on
  tb=$(grep 'T1Cprep:' STATE.md | tail -1 | sed -nE 's/.*blocks ([0-9 ]+)$/\1/p'); i=0; TB=${TAILS_BPU:-4}; mfc=0
  for pf in $T/mitm/plan_p*; do m=${pf##*plan_}; i=$((i+1)); nb0=$(cat $pf); nb=$nb0; [ -n "$TEST_TMAXBLK" ] && [ $nb -gt $TEST_TMAXBLK ] && nb=$TEST_TMAXBLK; d=$T/mitm/out_$m; fl=$(cat $T/mitm/files_$m | tr ',' ' '); nf=$(echo $fl | wc -w | tr -d ' '); eq "tails plan $m (STATE field, uncapped)" $nb0 $(echo $tb | awk -v i=$i '{print $i}')
    for f in $fl; do [ -s $f ] || no "pass $m file $f missing"; mfc=$((mfc+$(nl $f))); done
    eq "tails $m call files" $(ls $d/call_*.out | wc -l | tr -d ' ') $(( (nb+TB-1)/TB ))
    for c in $(seq 0 $TB $((nb-1))); do e=$((c+TB)); [ $e -gt $nb ] && e=$nb; o=$d/call_$c.out
      ks=$(grep '^ENDBLK' $o | awk '{print $2}' | sort -n | tr '\n' ' '); [ "$ks" = "$(seq $c $((e-1)) | tr '\n' ' ')" ] || no "tails $m call_$c ENDBLK set [$ks]"
      grep -q "^DONE blocks \[$c, $e) .* FULL 0 " $o && ! grep -q '^FULL ' $o || no "tails $m call_$c FULL"
      ex=$(sed -nE "s/^DONE blocks .* exact ([0-9]+) FULL .*/\1/p" $o); grep "^BF " $o | awk '$6!="full" || $7!=0 {x++} END{exit x>0}' && [ "$(grep "^BF " $o | awk "{s+=\$5} END{print s+0}")" = "$ex" ] || no "tails $m call_$c BF lines / full / exact sum"
      grep "^DONEF " $o | awk -v n=$nf '$6!="full" || $7!=0 || $3>=n {x++} END{exit x>0}' || no "tails $m call_$c DONEF"
      grep "^FILEINFO" ${o%.out}.err | awk '$5!=$7 {x++} END{exit x>0}' || no "tails $m call_$c FILEINFO selected != cores"
      grep -q '^MEM model.* H1 true' $o || no "tails $m call_$c H1 not on"; done; done
  eq "tails pass files cores total" $mfc $ten; [ -s $T/gate/a1.out ] && ok "Tgate outputs present" || no "Tgate outputs missing"; grep -q 'Tgate passed' STATE.md && ok "STATE Tgate passed" || no "STATE: no Tgate line"; fi
# band
for K in $LIVE; do e=0; for o in $(seq 0 63); do grep -q '^EXACT .* hits 0 surv 0$' $T/band/F$K/o_$o.ex 2>/dev/null && e=$((e+1)); done; eq "band F$K offsets exact hits 0 surv 0" $e 64; [ -s $T/band/F$K/edge.ex ] || no "edge F$K"; done
grep -q 'survivors 0 ' $T/sub/wheel && grep -q "^cores $NNEAR " $T/sub/wheel && ok "subcritical: $NNEAR cores, survivors 0" || no subcritical
echo "TOTAL: FAIL $bad"; [ $bad = 0 ]
