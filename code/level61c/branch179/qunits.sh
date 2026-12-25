#!/bin/bash
# qunits.sh : the units of the generic part of branch 179 (sourced by qworker.sh).  Same programs and checks as branch173/run_generic.sh,
# cut into restartable units.  A unit is idempotent: it removes its own outputs, writes NAME.part, renames, and only then is q/done/ID written.
#   prep          : cores list (nearh179_count, S>2, candidate primes <= 6400) -> generic/generic_cores.txt, 65 chunks of 60,000
#   A_NN          : wit_deep (witnesses < 1e6) then rs_run (root search) on chunk NN -> generic/rs/NN.open
#   Afin          : open_all.txt = cat of the NN.open
#   B_GG (0..31)  : wheel173 (y <= 2e12) on open_all, group GG, survivors must be 0
#   Cgate         : mitm_fast KL=41 vs mitm173 KL=41 (BLOCK lines identical) on 300 generic cores, 20 plants found
#   Cprep         : open_all split by 'contains the first 41 primes' (KL=41, two files mcA0, mcA1) and the rest (KL=39, file mcR); plan
#   C_<file>_<b>  : mitm blocks b..b+7 of that file, FULL 0 required
#   Cfin          : all blocks present -> generic/mitm/times.log 'ALL DONE'
NCH=65; LIM=2000000000000
note(){ echo "- $(date '+%F %H:%M') branch179 $*" >> $ROOT/STATE.md; }
qnote(){ echo "$(date '+%F %T') $*" >> $Q/log.txt; }
G(){ ( echo "$2"; cat "$1" ) | nice -n $(qnice) gp -q -s 600000000 2>&1; }
cn(){ printf '%02d' "$1"; }
nworkers_target(){ cat $Q/TARGET_WORKERS 2>/dev/null || echo 2; }
mitm_nt(){ o=$(ls -d $Q/claim/* 2>/dev/null | wc -l); o=$((o-1)); t=$(nworkers_target); n=$((t-o)); [ $n -lt 1 ] && n=1; echo $n; }
cplanfiles(){ ls generic/mitm/plan_* 2>/dev/null | sed 's|.*/plan_||'; }
ncalls(){ nb=$(cat generic/mitm/plan_$1 2>/dev/null); echo $(( (nb+7)/8 )); }
unit_list(){
  echo prep
  i=0; while [ $i -lt $NCH ]; do echo A_$(cn $i); i=$((i+1)); done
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
  prep) return 0;; A_*) d prep;; Afin) d prep && for i in $(seq 0 $((NCH-1))); do d A_$(cn $i) || return 1; done;;
  B_*) d Afin;; Cgate) d Afin;; Cprep) d Afin && d Cgate;; C_*) d Cprep && [ ! -e ${Q:-q}/MITM_HOLD ];;
  Cfin) d Cprep && for m in $(cplanfiles); do n=$(ncalls $m); for i in $(seq 0 $((n-1))); do d C_${m}_$(cn $i) || return 1; done; done;;
  T*) tails_unit_ready "$1";; *) return 1;; esac; }
unit_clean(){ u=$1; case "$u" in
  prep) rm -f generic/*.part;; A_*) n=${u#A_}; rm -f generic/rs/$n.*.part generic/rs/$n.s1.part;;
  B_*) g=${u#B_}; rm -f generic/wheel/w_$g.log.part;; Afin) rm -f generic/open_all.txt.part;;
  C_*) r=${1#C_}; m=${r%_*}; c=$((10#${r##*_})); rm -f generic/mitm/$m/call_$((c*8)).out.part;; T*) tails_unit_clean "$1";; *) :;; esac; }
unit_run(){ u=$1; case "$u" in
  prep) run_prep;; A_*) run_A ${u#A_};; Afin) run_Afin;; B_*) run_B ${u#B_};; Cgate) run_Cgate;; Cprep) run_Cprep;; C_*) run_C "$u";; Cfin) run_Cfin;; T*) tails_unit_run "$u";; esac; }

run_prep(){ mkdir -p generic/chunks generic/rs generic/wheel generic/mitm
  rm -f generic/generic_cores.txt.part; cp stage0/near179.txt.sup generic/generic_cores.txt.part || return 1
  n=$(wc -l < generic/generic_cores.txt.part | tr -d ' '); [ "$n" = 3871701 ] || { echo "core count $n"; return 1; }
  mv generic/generic_cores.txt.part generic/generic_cores.txt
  rm -f generic/chunks/g_??; split -l 60000 -d -a 2 generic/generic_cores.txt generic/chunks/g_
  c=$(ls generic/chunks | wc -l | tr -d ' '); [ "$c" = $NCH ] || { echo "chunks $c"; return 1; }
  m=$(sort generic/generic_cores.txt | md5 -q); echo "$m" > generic/sorted.md5
  note "prep: generic cores $n, $c chunks of 60000, sorted-list md5 $m"; return 0; }

run_A(){ n=$1; f=generic/chunks/g_$n; o=generic/rs/$n; [ -e $f ] || return 1
  rm -f $o.s1 $o.cert $o.open $o.wd.log $o.rs.log $o.s1.part $o.cert.part $o.open.part; touch $o.s1.part
  G wit_deep.gp "FILE=\"$f\"; OUT=\"$o.s1.part\"; LIM=10^6;" | grep -v progress > $o.wd.log; grep -q 'survivors' $o.wd.log || { echo "wit_deep $n"; return 1; }
  touch $o.cert.part $o.open.part
  G rs_run.gp "FILE=\"$o.s1.part\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open.part\";" > $o.rs.log; grep -q '^DONE' $o.rs.log || { echo "rs_run $n"; return 1; }
  grep -q 'HIT [1-9]' $o.rs.log && { echo "rs HIT chunk $n"; return 1; }
  mv $o.s1.part $o.s1; mv $o.cert.part $o.cert; mv $o.open.part $o.open; return 0; }

run_Afin(){ rm -f generic/open_all.txt.part; cat generic/rs/??.open > generic/open_all.txt.part || return 1
  mv generic/open_all.txt.part generic/open_all.txt
  note "stage A done: open $(wc -l < generic/open_all.txt | tr -d ' ') of $(wc -l < generic/generic_cores.txt | tr -d ' '); after wit_deep $(cat generic/rs/??.wd.log | sed -E 's/.*survivors ([0-9]+).*/\1/' | awk '{s+=$1} END{print s}')"; return 0; }

run_B(){ g=$1; f=generic/wheel/w_$g.log; rm -f $f $f.part
  nice -n $(qnice) ./wheel179 run generic/open_all.txt $LIM 1 $((10#$g)) 99999999 $((10#$g+1)) > $f.part 2>&1 < /dev/null || { echo "wheel $g failed"; return 1; }
  grep -q 'survivors 0 ' $f.part || { echo "wheel $g survivors?"; return 1; }; mv $f.part $f; return 0; }

run_Cgate(){ mkdir -p generic/gate; GD=generic/gate; NT=$(mitm_nt)
  awk '{ok=1; n=split($0,a,/[^0-9]+/); for(i=1;i<=n;i++) if (a[i]+0>=3000) ok=0; if(ok) print}' generic/open_all.txt | head -300 > $GD/g300.txt
  [ $(wc -l < $GD/g300.txt | tr -d ' ') -ge 200 ] || { echo "gate cores too few"; return 1; }
  for b in 3 12; do
    r1=$(nice -n $(qnice) ./mitm173 run $GD/g300.txt 41 $LIM 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    r2=$(nice -n $(qnice) ../branch167/mitm_fast run $GD/g300.txt 41 $LIM 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    [ -n "$r1" ] && [ "$r1" = "$r2" ] || { echo "gate differs at block $b: [$r1] [$r2]"; return 1; }; done
  p=$(nice -n $(qnice) ../branch167/mitm_fast run $GD/g300.txt 41 $LIM 0 $NT 3 4 20 2>&1 | grep '^PLANT'); echo "$p" | grep -q 'found 20 of 20' || { echo "plants: $p"; return 1; }
  note "Cgate passed: mitm_fast = mitm173 at KL=41 on $(wc -l < $GD/g300.txt | tr -d ' ') generic cores (blocks 3, 12), plants 20 of 20"; return 0; }

run_Cprep(){ rm -f generic/mc_* generic/mitm/plan_*; mkdir -p generic/mitm
  # cores that contain the first 41 primes of the sequence (the 40 primes <= 173 and 181) go to KL=41, the rest to KL=39 (all contain the 39 primes <= 167)
  awk '{ if (index($0, " 181,")>0 || index($0, "181]")>0) print > "generic/mc_A.txt.part"; else print > "generic/mc_R.txt.part" }' generic/open_all.txt
  [ -e generic/mc_R.txt.part ] || : > generic/mc_R.txt.part
  na=$(wc -l < generic/mc_A.txt.part | tr -d ' '); nr=$(wc -l < generic/mc_R.txt.part | tr -d ' '); no=$(wc -l < generic/open_all.txt | tr -d ' ')
  [ $((na+nr)) = $no ] || { echo "split $na + $nr != $no"; return 1; }
  split -l $(( (na+1)/2 )) -d -a 1 generic/mc_A.txt.part generic/mcA_; rm -f generic/mc_A.txt.part; mv generic/mc_R.txt.part generic/mcR_0
  for f in generic/mcA_0 generic/mcA_1; do [ -e $f ] || : > $f; done
  for m in mcA_0 mcA_1; do nb=$(nice -n $(qnice) ../branch167/mitm_fast plan generic/$m 41 $LIM 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$nb" ] || { echo "plan $m"; return 1; }; echo $nb > generic/mitm/plan_$m; done
  if [ $nr -gt 0 ]; then nb=$(nice -n $(qnice) ../branch167/mitm_fast plan generic/mcR_0 39 $LIM 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$nb" ] || { echo "plan mcR_0"; return 1; }; echo $nb > generic/mitm/plan_mcR_0; fi
  note "Cprep: open $no = KL41 $na (two files) + KL39 rest $nr"; return 0; }

run_C(){ u=$1; r=${u#C_}; m=${r%_*}; c=$((10#${r##*_})); f=generic/$m; nb=$(cat generic/mitm/plan_$m); b=$((c*8)); e=$((b+8)); [ $e -gt $nb ] && e=$nb
  case "$m" in mcR*) KL=39;; *) KL=41;; esac; NT=$(mitm_nt); mkdir -p generic/mitm/$m
  s=$(date +%s); G=generic/mitm/$m
  # checkpoint per block (2026-12-24): one mitm_opt call per block; a block whose b<k>.line exists was checked (FULL 0) and is skipped
  k=$b; while [ $k -lt $e ]; do kk=$(printf %03d $k)
    if [ ! -e $G/b$kk.line ]; then rm -f $G/k$kk.out.part
      /usr/bin/time -l nice -n $(qnice) ./mitm_opt run $f $KL $LIM 0 $NT $k $((k+1)) > $G/k$kk.out.part 2> $G/k$kk.err < /dev/null || { echo "mitm $m block $k"; return 1; }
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
