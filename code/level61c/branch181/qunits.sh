#!/bin/bash
# qunits.sh : the units of the generic part of branch H (sourced by qworker.sh / qctl.sh).  Parameterised clone (2026-12-25) of branch179/qunits.sh:
# H, CORE_N, CANDB come from H.conf (hconf.sh); the core count, chunk count, KL and the file split are COMPUTED (stage0/COUNT, generic/NCH, KL), not hard-coded.
# A unit is idempotent: it removes its own outputs, writes NAME.part, renames, and only then is q/done/ID written.
#   prep          : checks stage0/COUNT (H, CORE_N, CANDB, line count, md5), generic/generic_cores.txt (hard link), chunks of 60000, generic/NCH
#   A_NN          : wit_deep (witnesses < 1e6) then rs_run (root search) on chunk NN -> generic/rs/NN.open
#   Afin          : open_all.txt = cat of the NN.open
#   B_GG (0..31)  : wheel (y <= 2e12) on open_all, group GG, survivors must be 0
#   Cgate         : mitm_tail vs the independent older engine ../branch167/mitm_fast (BLOCK lines identical) on 300 generic cores, 20 plants found
#   Cprep         : open_all split into files of at most GEN_MF cores (every core contains the KL = 41 primes below h); plan of each
#   C_<file>_<b>  : mitm_tail blocks b..b+7 of that file (one call per block), FULL 0 required
#   Cfin          : all blocks present -> generic/mitm/times.log 'ALL DONE'
# then the tails units (tails/tails_units.sh).
. "${ROOT:-$(pwd)}/hconf.sh" || return 1
LIM=2000000000000; CHK=60000; GEN_MF=${GEN_MF:-300000}
note(){ echo "- $(date '+%F %H:%M') $TAG $*" >> $ROOT/STATE.md; }
qnote(){ echo "$(date '+%F %T') $*" >> $Q/log.txt; }
G(){ ( echo "default(nbthreads, 1);"; echo "$2"; cat "$1" ) | nice -n $(qnice) gp -q -s 600000000 2>&1; }
cn(){ printf '%02d' "$1"; }
nch(){ cat generic/NCH 2>/dev/null || echo 0; }                 # number of chunks, written by prep (0 before)
nworkers_target(){ cat $Q/TARGET_WORKERS 2>/dev/null || echo 2; }
mitm_nt(){ o=$(ls -d $Q/claim/* 2>/dev/null | wc -l); o=$((o-1)); t=$(nworkers_target); n=$((t-o)); [ $n -lt 1 ] && n=1; echo $n; }
cplanfiles(){ ls generic/mitm/plan_* 2>/dev/null | sed 's|.*/plan_||'; }
ncalls(){ nb=$(cat generic/mitm/plan_$1 2>/dev/null); echo $(( (nb+7)/8 )); }
unit_list(){
  echo prep
  n=$(nch); i=0; while [ $i -lt $n ]; do echo A_$(cn $i); i=$((i+1)); done
  echo Afin
  i=0; while [ $i -lt 32 ]; do echo B_$(cn $i); i=$((i+1)); done
  echo Cgate; echo Cprep
  for m in $(cplanfiles); do n=$(ncalls $m); i=0; while [ $i -lt $n ]; do echo C_${m}_$(cn $i); i=$((i+1)); done; done
  tails_unit_list; echo Cfin
}
all_done(){ for u in $(unit_list); do [ -e $Q/done/$u ] || return 1; done; return 0; }
unit_class(){ case "$1" in C_*|Cgate) echo mitm;; T*) tails_unit_class "$1";; *) echo light;; esac; }
qnice(){ v=$(cat ${Q:-q}/NICE 2>/dev/null); echo ${v:-19}; }
unit_classmax(){ v=$(cat ${Q:-q}/CLASSMAX_$1 2>/dev/null); [ -n "$v" ] && { echo $v; return; }; case "$1" in mitm) echo 5;; band) echo 3;; *) echo 64;; esac; }
d(){ [ -e $Q/done/$1 ]; }
unit_ready(){ case "$1" in
  prep) return 0;; A_*) d prep;; Afin) d prep && for i in $(seq 0 $(( $(nch) - 1 ))); do d A_$(cn $i) || return 1; done;;
  B_*) d Afin;; Cgate) d Afin;; Cprep) d Afin && d Cgate;; C_*) d Cprep && [ ! -e ${Q:-q}/MITM_HOLD ];;
  Cfin) d Cprep && for m in $(cplanfiles); do n=$(ncalls $m); for i in $(seq 0 $((n-1))); do d C_${m}_$(cn $i) || return 1; done; done;;
  T*) tails_unit_ready "$1";; *) return 1;; esac; }
unit_clean(){ u=$1; case "$u" in
  prep) rm -f generic/*.part;; A_*) n=${u#A_}; rm -f generic/rs/$n.*.part generic/rs/$n.s1.part;;
  B_*) g=${u#B_}; rm -f generic/wheel/w_$g.log.part;; Afin) rm -f generic/open_all.txt.part;;
  C_*) r=${1#C_}; m=${r%_*}; c=$((10#${r##*_})); rm -f generic/mitm/$m/call_$((c*8)).out.part generic/mitm/$m/k*.out.part generic/mitm/$m/b*.line.part;; T*) tails_unit_clean "$1";; *) :;; esac; }
unit_run(){ u=$1; case "$u" in
  prep) run_prep;; A_*) run_A ${u#A_};; Afin) run_Afin;; B_*) run_B ${u#B_};; Cgate) run_Cgate;; Cprep) run_Cprep;; C_*) run_C "$u";; Cfin) run_Cfin;; T*) tails_unit_run "$u";; esac; }

stval(){ sed -nE "s/.*(^| )$1=([0-9a-f]+)( |\$).*/\2/p" stage0/COUNT; }     # a field of stage0/COUNT
run_prep(){ mkdir -p generic/chunks generic/rs generic/wheel generic/mitm
  [ -s stage0/COUNT ] || { echo "stage0/COUNT missing: run ./stage0.sh first"; return 1; }
  [ "$(stval H)" = "$H" ] && [ "$(stval CORE_N)" = "$CORE_N" ] && [ "$(stval CANDB)" = "$CANDB" ] || { echo "stage0/COUNT is for another H / CORE_N / CANDB: $(cat stage0/COUNT)"; return 1; }
  [ -s stage0/near.txt.sup ] || { echo "stage0/near.txt.sup missing"; return 1; }
  n=$(wc -l < stage0/near.txt.sup | tr -d ' '); [ "$n" = "$(stval NSUP)" ] || { echo "core count $n != stage0/COUNT NSUP $(stval NSUP)"; return 1; }
  m=$(md5 -q stage0/near.txt.sup); [ "$m" = "$(stval SUPMD5)" ] || { echo "stage0 file md5 $m != $(stval SUPMD5)"; return 1; }
  rm -f generic/generic_cores.txt.part generic/generic_cores.txt; ln stage0/near.txt.sup generic/generic_cores.txt.part || return 1   # hard link: no second copy of the file
  mv generic/generic_cores.txt.part generic/generic_cores.txt
  rm -f generic/chunks/g_??; split -l $CHK -d -a 2 generic/generic_cores.txt generic/chunks/g_
  c=$(ls generic/chunks | wc -l | tr -d ' '); want=$(( (n + CHK - 1) / CHK )); [ "$c" = "$want" ] || { echo "chunks $c != $want"; return 1; }
  [ $c -le 100 ] || { echo "more than 100 chunks: file names g_NN / unit names A_NN need a wider index"; return 1; }
  echo $m > generic/sorted.md5; echo $c > generic/NCH.part; mv generic/NCH.part generic/NCH
  note "prep: generic cores $n, $c chunks of $CHK, md5 of the stage0 file (unsorted; = stage0/COUNT) $m"; return 0; }

run_A(){ n=$1; f=generic/chunks/g_$n; o=generic/rs/$n; [ -e $f ] || return 1
  rm -f $o.s1 $o.cert $o.open $o.wd.log $o.rs.log $o.s1.part $o.cert.part $o.open.part; touch $o.s1.part
  G wit_deep.gp "FILE=\"$f\"; OUT=\"$o.s1.part\"; LIM=10^6;" | grep -v progress > $o.wd.log; grep -q 'survivors' $o.wd.log || { echo "wit_deep $n"; return 1; }
  touch $o.cert.part $o.open.part
  G rs_run.gp "FILE=\"$o.s1.part\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open.part\";" > $o.rs.log; grep -q '^DONE' $o.rs.log || { echo "rs_run $n"; return 1; }
  grep -q 'HIT [1-9]' $o.rs.log && { echo "rs HIT chunk $n"; return 1; }
  mv $o.s1.part $o.s1; mv $o.cert.part $o.cert; mv $o.open.part $o.open; return 0; }

run_Afin(){ rm -f generic/open_all.txt.part; cat generic/rs/??.open > generic/open_all.txt.part || return 1
  [ "$(ls generic/rs/*.open | wc -l | tr -d ' ')" = "$(nch)" ] || { echo "open files != chunks"; return 1; }
  mv generic/open_all.txt.part generic/open_all.txt
  note "stage A done: open $(wc -l < generic/open_all.txt | tr -d ' ') of $(wc -l < generic/generic_cores.txt | tr -d ' '); after wit_deep $(cat generic/rs/??.wd.log | sed -E 's/.*survivors ([0-9]+).*/\1/' | awk '{s+=$1} END{print s}')"; return 0; }

run_B(){ g=$1; f=generic/wheel/w_$g.log; rm -f $f $f.part
  nice -n $(qnice) ./bin/wheel run generic/open_all.txt $LIM 1 $((10#$g)) 99999999 $((10#$g+1)) > $f.part 2>&1 < /dev/null || { echo "wheel $g failed"; return 1; }
  grep -q 'survivors 0 ' $f.part || { echo "wheel $g survivors?"; return 1; }; mv $f.part $f; return 0; }

run_Cgate(){ mkdir -p generic/gate; GD=generic/gate; NT=$(mitm_nt)
  awk '{ok=1; n=split($0,a,/[^0-9]+/); for(i=1;i<=n;i++) if (a[i]+0>=3000) ok=0; if(ok) print}' generic/open_all.txt | head -300 > $GD/g300.txt
  [ $(wc -l < $GD/g300.txt | tr -d ' ') -ge 200 ] || { echo "gate cores too few"; return 1; }
  for b in 3 12; do
    r1=$(nice -n $(qnice) ./bin/mitm_tail run $GD/g300.txt $KL $LIM 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    r2=$(nice -n $(qnice) ../branch167/mitm_fast run $GD/g300.txt $KL $LIM 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    [ -n "$r1" ] && [ "$r1" = "$r2" ] || { echo "gate differs at block $b: [$r1] [$r2]"; return 1; }; done
  p=$(nice -n $(qnice) ./bin/mitm_tail run $GD/g300.txt $KL $LIM 0 $NT 3 4 20 2>&1 | grep '^PLANT'); echo "$p" | grep -q 'found 20 of 20' || { echo "plants: $p"; return 1; }
  note "Cgate passed: mitm_tail = mitm_fast at KL=$KL on $(wc -l < $GD/g300.txt | tr -d ' ') generic cores (blocks 3, 12), plants 20 of 20"; return 0; }

run_Cprep(){ rm -f generic/mc_* generic/mitm/plan_*; mkdir -p generic/mitm
  # every core contains the primes below h, i.e. the first KL = 41 primes of the sequence (mitm_tail asserts it at build time and stops loudly otherwise)
  no=$(wc -l < generic/open_all.txt | tr -d ' '); [ $no -gt 0 ] || { echo "no open cores"; return 1; }
  nf=$(( (no + GEN_MF - 1) / GEN_MF )); split -l $(( (no + nf - 1) / nf )) -d -a 2 generic/open_all.txt generic/mcA_
  tot=0; for f in generic/mcA_??; do tot=$((tot + $(wc -l < $f))); m=$(basename $f)
    nb=$(nice -n $(qnice) ./bin/mitm_tail plan $f $KL $LIM 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$nb" ] || { echo "plan $m"; return 1; }; echo $nb > generic/mitm/plan_$m; done
  [ $tot = $no ] || { echo "split $tot != $no"; return 1; }
  note "Cprep: open $no cores in $nf file(s) of at most $GEN_MF, KL $KL, blocks $(cat generic/mitm/plan_* | tr '\n' ' ')"; return 0; }

run_C(){ u=$1; r=${u#C_}; m=${r%_*}; c=$((10#${r##*_})); f=generic/$m; nb=$(cat generic/mitm/plan_$m); b=$((c*8)); e=$((b+8)); [ $e -gt $nb ] && e=$nb
  NT=$(mitm_nt); mkdir -p generic/mitm/$m
  s=$(date +%s); G=generic/mitm/$m
  # checkpoint per block: one mitm_tail call per block; a block whose b<k>.line exists was checked (FULL 0) and is skipped
  k=$b; while [ $k -lt $e ]; do kk=$(printf %03d $k)
    if [ ! -e $G/b$kk.line ]; then rm -f $G/k$kk.out.part
      /usr/bin/time -l nice -n $(qnice) ./bin/mitm_tail run $f $KL $LIM 0 $NT $k $((k+1)) > $G/k$kk.out.part 2> $G/k$kk.err < /dev/null || { echo "mitm $m block $k"; return 1; }
      grep -q 'FULL 0' $G/k$kk.out.part || { echo "mitm $m block $k: FULL nonzero or missing"; return 1; }
      [ "$(grep -c '^BLOCK' $G/k$kk.out.part)" = 1 ] || { echo "mitm $m block $k: BLOCK line count"; return 1; }
      grep '^BLOCK' $G/k$kk.out.part > $G/b$kk.line.part; mv $G/k$kk.out.part $G/k$kk.out; mv $G/b$kk.line.part $G/b$kk.line; fi
    k=$((k+1)); done
  k=$b; while [ $k -lt $e ]; do [ -e $G/b$(printf %03d $k).line ] || { echo "block $k line missing"; return 1; }; k=$((k+1)); done
  k=$b; : > $G/call_$b.out.part; while [ $k -lt $e ]; do kk=$(printf %03d $k); if [ -e $G/k$kk.out ]; then cat $G/k$kk.out >> $G/call_$b.out.part; else cat $G/b$kk.line >> $G/call_$b.out.part; fi; k=$((k+1)); done
  echo "FULL 0 (per-block calls, blocks $b..$e)" >> $G/call_$b.out.part; cat $G/k*.err 2>/dev/null | grep 'maximum resident' | sort -n | tail -1 > $G/call_$b.err
  mv $G/call_$b.out.part $G/call_$b.out
  echo "$m blocks $b..$e of $nb KL$KL NT$NT $(( $(date +%s)-s ))s rss $(grep 'maximum resident' generic/mitm/$m/call_$b.err | awk '{printf "%.1fGB",$1/1e9}')" >> generic/mitm/times.log; return 0; }

run_Cfin(){ echo "ALL DONE $(date)" >> generic/mitm/times.log; note "generic part DONE: stage C all blocks FULL 0; wheel groups survivors 0 ($(ls generic/wheel/w_*.log 2>/dev/null | wc -l | tr -d ' ') of 32)"; return 0; }
. ./tails/tails_units.sh
