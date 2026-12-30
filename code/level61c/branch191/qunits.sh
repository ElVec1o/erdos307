#!/bin/bash
# qunits.sh : the units of the generic part of branch191 (sourced by qworker.sh / qctl.sh / qlist.sh).  Clone of branch181/qunits.sh with the plan-A pieces (build191/PLAN.md):
#   A_NN    : wit_deep (witnesses < 1e6, KEPT on generic) -> rs_run (root search) -> G1b remainder tree (g1.gp, primes <= G1X = 1e8, on the open cores only) -> certificates re-checked by g1_verify.gp
#   Bs_NN   : stage B by the syndrome join synj2 (replaces the wheel): y in (lo_NN, hi_NN] of [1, LCUT], NB_SYNJ equal-width ranges, survivors 0 required; Bfin checks that the ranges tile [1, LCUT] and every run saw all open cores
#   Cprep   : open_all split into files of at most GEN_MF cores; mitm_tail plan at LIM = LCUT
#   C_<f>_<ii> : ONE mitm_tail call over BPU blocks (range call, NT threads, NT read live from q/THREADS_mitm, default 2); FULL 0 and one BLOCK line per block required; unit-level checkpoint
#   Cgate   : mitm_tail vs the older independent engine ../branch167/mitm_fast on 300 generic cores (LIM 2e12, both engines), 20 plants
# Unit ORDER in unit_list is the priority (workers take the first ready unit): longest classes first (band units, longest family first), then the generic chain.
# A unit is idempotent: removes its outputs, writes NAME.part, renames, and only then q/done/ID is written by the worker.
. "${ROOT:-$(pwd)}/hconf.sh" || return 1
LIM=$LCUT
note(){ echo "- $(date '+%F %H:%M') $TAG $*" >> $ROOT/STATE.md; }
qnote(){ echo "$(date '+%F %T') $*" >> $Q/log.txt; }
qnice(){ v=$(cat ${Q:-q}/NICE 2>/dev/null); echo ${v:-10}; }
G(){ ( echo "default(nbthreads, 1);"; echo "$2"; cat "$1" ) | nice -n $(qnice) gp -q -s 600000000 2>&1; }
G1(){ ( echo "default(nbthreads, 1); default(parisizemax, 3000000000);"; echo "$1" ) | nice -n $(qnice) gp -q -s 600000000 2>&1; }
cn(){ printf '%02d' "$1"; }
nch(){ cat generic/NCH 2>/dev/null || echo 0; }
mthreads(){ v=$(cat ${Q:-q}/THREADS_mitm 2>/dev/null); echo ${v:-2}; }          # live parameter file: threads of one mitm_tail call
cplanfiles(){ ls generic/mitm/plan_* 2>/dev/null | sed 's|.*/plan_||'; }
planb(){ nb=$(cat generic/mitm/plan_$1 2>/dev/null); [ -n "$TEST_MAXBLK" ] && [ "${nb:-0}" -gt "$TEST_MAXBLK" ] && nb=$TEST_MAXBLK; echo $nb; }   # TEST_MAXBLK: tests only
ncalls(){ nb=$(planb $1); echo $(( (nb+BPU-1)/BPU )); }
unit_list(){
  echo prep
  tails_unit_list_front
  n=$(nch); i=0; while [ $i -lt $n ]; do echo A_$(cn $i); i=$((i+1)); done
  echo Afin
  i=0; while [ $i -lt $NB_SYNJ ]; do echo Bs_$(cn $i); i=$((i+1)); done; echo Bfin
  echo Cgate; echo Cprep
  for m in $(cplanfiles); do n=$(ncalls $m); i=0; while [ $i -lt $n ]; do echo C_${m}_$(cn $i); i=$((i+1)); done; done
  tails_unit_list_back; echo Cfin
}
all_done(){ for u in $(unit_list); do [ -e $Q/done/$u ] || return 1; done; return 0; }
unit_class(){ case "$1" in C_*|Cgate) echo mitm;; Bs_*) echo synj;; A_*) echo gp;; T*) tails_unit_class "$1";; *) echo light;; esac; }
# class caps = LIVE files q/CLASSMAX_<class>; state defaults here (RAM about 2.2 GB + 0.1 GB per thread per mitm process, 6 GB guard per process)
unit_classmax(){ v=$(cat ${Q:-q}/CLASSMAX_$1 2>/dev/null); [ -n "$v" ] && { echo $v; return; }; case "$1" in mitm) echo 3;; band) echo 5;; synj) echo 4;; gp) echo 6;; sieve) echo 2;; *) echo 64;; esac; }
d(){ [ -e $Q/done/$1 ]; }
unit_ready(){ case "$1" in
  prep) return 0;; A_*) d prep;; Afin) d prep && for i in $(seq 0 $(( $(nch) - 1 ))); do d A_$(cn $i) || return 1; done;;
  Bs_*) d Afin;; Bfin) d Afin && for i in $(seq 0 $((NB_SYNJ-1))); do d Bs_$(cn $i) || return 1; done;;
  Cgate) d Afin;; Cprep) d Afin && d Cgate;; C_*) d Cprep && [ ! -e ${Q:-q}/MITM_HOLD ];;
  Cfin) d Cprep && d Bfin && for m in $(cplanfiles); do n=$(ncalls $m); for i in $(seq 0 $((n-1))); do d C_${m}_$(cn $i) || return 1; done; done;;
  T*) tails_unit_ready "$1";; *) return 1;; esac; }
unit_clean(){ u=$1; case "$u" in
  prep) rm -f generic/*.part;; A_*) n=${u#A_}; rm -f generic/rs/$n.*.part generic/rs/$n.s1.part generic/rs/$n.g1.cert generic/rs/$n.g1.open;;
  Bs_*) g=${u#Bs_}; rm -f generic/synj/s_$g.out generic/synj/s_$g.out.part generic/synj/s_$g.ck generic/synj/s_$g.ck.tmp generic/synj/s_$g.log.part;;
  Bfin) rm -f generic/synj/BFIN.part;; Afin) rm -f generic/open_all.txt.part;;
  C_*) r=${1#C_}; m=${r%_*}; c=$((10#${r##*_})); rm -f generic/mitm/$m/call_$((c*BPU)).out.part generic/mitm/$m/call_$((c*BPU)).err.part;; T*) tails_unit_clean "$1";; *) :;; esac; }
unit_run(){ u=$1; case "$u" in
  prep) run_prep;; A_*) run_A ${u#A_};; Afin) run_Afin;; Bs_*) run_Bs ${u#Bs_};; Bfin) run_Bfin;; Cgate) run_Cgate;; Cprep) run_Cprep;; C_*) run_C "$u";; Cfin) run_Cfin;; T*) tails_unit_run "$u";; esac; }

stval(){ sed -nE "s/.*(^| )$1=([0-9a-f]+)( |\$).*/\2/p" stage0/COUNT; }
run_prep(){ mkdir -p generic/chunks generic/rs generic/synj generic/mitm
  [ -s stage0/COUNT ] || { echo "stage0/COUNT missing: run ./stage0.sh first"; return 1; }
  [ "$(stval H)" = "$H" ] && [ "$(stval CORE_N)" = "$CORE_N" ] && [ "$(stval CANDB)" = "$CANDB" ] || { echo "stage0/COUNT is for another H / CORE_N / CANDB: $(cat stage0/COUNT)"; return 1; }
  [ -s stage0/near.txt.sup ] || { echo "stage0/near.txt.sup missing"; return 1; }
  n=$(wc -l < stage0/near.txt.sup | tr -d ' '); [ "$n" = "$(stval NSUP)" ] || { echo "core count $n != stage0/COUNT NSUP $(stval NSUP)"; return 1; }
  m=$(md5 -q stage0/near.txt.sup); [ "$m" = "$(stval SUPMD5)" ] || { echo "stage0 file md5 $m != $(stval SUPMD5)"; return 1; }
  rm -f generic/generic_cores.txt.part generic/generic_cores.txt; ln stage0/near.txt.sup generic/generic_cores.txt.part || return 1
  mv generic/generic_cores.txt.part generic/generic_cores.txt
  [ $(( (n + CHK - 1) / CHK )) -le 100 ] || { echo "CHK=$CHK gives $(( (n + CHK - 1) / CHK )) chunks for $n cores, but split -a 2 allows at most 100: raise CHK to at least $(( (n + 99) / 100 ))"; return 1; }
  rm -f generic/chunks/g_??; split -l $CHK -d -a 2 generic/generic_cores.txt generic/chunks/g_
  c=$(ls generic/chunks | wc -l | tr -d ' '); want=$(( (n + CHK - 1) / CHK )); [ "$c" = "$want" ] || { echo "chunks $c != $want"; return 1; }
  [ $c -le 200 ] || { echo "more than 200 chunks: unit names A_NN need a wider index"; return 1; }
  echo $m > generic/sorted.md5; echo $c > generic/NCH.part; mv generic/NCH.part generic/NCH
  note "prep: generic cores $n, $c chunks of $CHK, md5 $m"; return 0; }

run_A(){ n=$1; f=generic/chunks/g_$n; o=generic/rs/$n; [ -e $f ] || return 1
  rm -f $o.s1 $o.cert $o.open $o.open0 $o.wd.log $o.rs.log $o.g1.log $o.g1.cert $o.g1.open $o.s1.part $o.cert.part $o.open.part $o.open0.part $o.g1v.log; touch $o.s1.part
  G wit_deep.gp "FILE=\"$f\"; OUT=\"$o.s1.part\"; LIM=10^6;" | grep -v progress > $o.wd.log; grep -q 'survivors' $o.wd.log || { echo "wit_deep $n"; return 1; }
  touch $o.cert.part $o.open0.part
  G rs_run.gp "FILE=\"$o.s1.part\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open0.part\";" > $o.rs.log; grep -q '^DONE' $o.rs.log || { echo "rs_run $n"; return 1; }
  grep -q 'HIT [1-9]' $o.rs.log && { echo "rs HIT chunk $n"; return 1; }
  # G1b: remainder tree on the cores still open after rs (generic only); certificates re-checked independently; every output line of the tree must show HIT 0
  if [ -s $o.open0.part ]; then
    G1 "read(\"g1.gp\"); g1_run(\"$o.open0.part\", 1, $G1X, \"$o.g1\", 1); quit" > $o.g1.log; grep -q '^g1 DONE cores' $o.g1.log || { echo "g1 $n"; return 1; }
    grep -q ' HIT 0 ' $o.g1.log || { echo "g1 HIT chunk $n"; return 1; }
    [ -e $o.g1.open ] || : > $o.g1.open
    nin=$(wc -l < $o.open0.part | tr -d ' '); nop=$(wc -l < $o.g1.open | tr -d ' '); [ $nop -le $nin ] || { echo "g1 open > in"; return 1; }
    G1 "read(\"g1_verify.gp\"); g1_verify(\"$o.open0.part\", 1, \"$o.g1.cert\"); quit" > $o.g1v.log; grep -q 'bad 0$' $o.g1v.log || { echo "g1_verify $n"; return 1; }
    ncert=$(sed -nE 's/^g1_verify: ([0-9]+) cert.*/\1/p' $o.g1v.log); [ $((nin - nop)) = "$ncert" ] || { echo "g1 closed $((nin-nop)) != certificates $ncert"; return 1; }
    cp $o.g1.open $o.open.part
  else : > $o.open.part; echo "g1: no open cores" > $o.g1.log; fi
  mv $o.s1.part $o.s1; mv $o.cert.part $o.cert; mv $o.open0.part $o.open0; mv $o.open.part $o.open; return 0; }

run_Afin(){ rm -f generic/open_all.txt.part; cat generic/rs/??.open > generic/open_all.txt.part || return 1
  [ "$(ls generic/rs/??.open | wc -l | tr -d ' ')" = "$(nch)" ] || { echo "open files != chunks"; return 1; }
  mv generic/open_all.txt.part generic/open_all.txt
  note "stage A done: open (after wit_deep, rs, G1b X=$G1X) $(wc -l < generic/open_all.txt | tr -d ' ') of $(wc -l < generic/generic_cores.txt | tr -d ' ')"; return 0; }

# synj range j of NB: lo = j W + 1, hi = min(LCUT, (j+1) W), W = ceil(LCUT / NB); the ranges tile [1, LCUT]
synj_lo(){ W=$(( (LCUT + NB_SYNJ - 1) / NB_SYNJ )); echo $(( $1 * W + 1 )); }
synj_hi(){ W=$(( (LCUT + NB_SYNJ - 1) / NB_SYNJ )); h=$(( ($1 + 1) * W )); [ $h -gt $LCUT ] && h=$LCUT; echo $h; }
synj_run(){ # $1 cores file, $2 index, $3 out dir, $4 name prefix
  j=$((10#$2)); lo=$(synj_lo $j); hi=$(synj_hi $j); f=$3/$4_$(cn $j); mkdir -p $3; rm -f $f.out $f.out.part $f.ck $f.ck.tmp $f.log.part
  nice -n $(qnice) ./bin/synj2 join $1 $hi lo=$lo out=$f.out ckpt=$f.ck blk=4294967296 rss=${SYNJ_RSS_GB:-6} > $f.log.part 2>$f.err < /dev/null || { echo "synj2 $2 failed"; return 1; }
  [ -s $f.out ] || { echo "synj2 $2: no output"; return 1; }
  nc=$(wc -l < $1 | tr -d ' ')
  dl=$(grep '^DONE' $f.out | tail -1); echo "$dl" | grep -q "^DONE H $H LO .* L $hi cores $nc primes [0-9]* survivors 0 plants 0 found 0 " || { echo "synj2 $2 DONE line: [$dl] (H $H L $hi cores $nc survivors 0 expected)"; return 1; }
  grep -q '^SURV' $f.out && { echo "synj2 $2: SURV lines"; return 1; }
  mv $f.log.part $f.log; rm -f $f.ck; return 0; }
run_Bs(){ synj_run generic/open_all.txt $1 generic/synj s; }
run_Bfin(){ rm -f generic/synj/BFIN.part; nc=$(wc -l < generic/open_all.txt | tr -d ' '); prev=0; tot=0; i=0
  while [ $i -lt $NB_SYNJ ]; do f=generic/synj/s_$(cn $i).out; dl=$(grep '^DONE' $f | tail -1)
    lo=$(echo "$dl" | sed -nE 's/.* LO ([0-9]+) L .*/\1/p'); hi=$(echo "$dl" | sed -nE 's/.* L ([0-9]+) cores.*/\1/p'); pr=$(echo "$dl" | sed -nE 's/.* primes ([0-9]+) survivors.*/\1/p')
    [ "$lo" = "$(synj_lo $i)" ] || [ $i = 0 ] || { echo "range $i: LO $lo != $(synj_lo $i)"; return 1; }   # LO of unit 0 is clamped to 175 by synj2
    [ "$hi" = "$(synj_hi $i)" ] || { echo "range $i: L $hi"; return 1; }
    [ $i = 0 ] || [ "$lo" = $((prev+1)) ] || { echo "gap before range $i"; return 1; }
    echo "$dl" | grep -q " cores $nc " || { echo "range $i: core count"; return 1; }
    prev=$hi; tot=$((tot+pr)); i=$((i+1)); done
  [ $prev = $LCUT ] || { echo "ranges end at $prev != LCUT $LCUT"; return 1; }
  echo "ranges $NB_SYNJ tile [1, $LCUT], cores $nc, primes tested $tot, survivors 0" > generic/synj/BFIN.part; mv generic/synj/BFIN.part generic/synj/BFIN
  note "stage B (synj2) done: $NB_SYNJ ranges of [1, $LCUT], $tot primes tested against $nc open cores, survivors 0"; return 0; }

run_Cgate(){ mkdir -p generic/gate; GD=generic/gate; NT=$(mthreads); GL=2000000000000
  awk '{ok=1; n=split($0,a,/[^0-9]+/); for(i=1;i<=n;i++) if (a[i]+0>=3000) ok=0; if(ok) print}' generic/open_all.txt | head -${CGATE_N:-300} > $GD/g300.txt
  [ $(wc -l < $GD/g300.txt | tr -d ' ') -ge ${CGATE_MIN:-200} ] || { echo "gate cores too few"; return 1; }
  for b in 3 12; do
    r1=$(nice -n $(qnice) ./bin/mitm_tail run $GD/g300.txt $KL $GL 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    r2=$(nice -n $(qnice) ../branch167/mitm_fast run $GD/g300.txt $KL $GL 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    [ -n "$r1" ] && [ "$r1" = "$r2" ] || { echo "gate differs at block $b: [$r1] [$r2]"; return 1; }; done
  p=$(nice -n $(qnice) ./bin/mitm_tail run $GD/g300.txt $KL $GL 0 $NT 3 4 20 2>&1 | grep '^PLANT'); echo "$p" | grep -q 'found 20 of 20' || { echo "plants: $p"; return 1; }
  note "Cgate passed: mitm_tail = mitm_fast at KL=$KL on $(wc -l < $GD/g300.txt | tr -d ' ') generic cores (blocks 3, 12, LIM 2e12), plants 20 of 20"; return 0; }

# SRC_CAP: sources (cores x windows) allowed in one planned file / G2 pass = 80% of the 2^20 the record packing allows (tests may override SRC_CAP).  plan_sources prints the 'sources N' of a plan output.
SRC_CAP=${SRC_CAP:-$(( (1 << 20) * 8 / 10 ))}
plan_sources(){ echo "$1" | sed -nE 's/.* sources ([0-9]+) slots.*/\1/p' | tail -1; }
run_Cprep(){ rm -f generic/mc_* generic/mitm/plan_*; mkdir -p generic/mitm
  no=$(wc -l < generic/open_all.txt | tr -d ' '); [ $no -gt 0 ] || { echo "no open cores"; return 1; }
  nf=$(( (no + GEN_MF - 1) / GEN_MF )); rm -f generic/mcA_*; split -l $(( (no + nf - 1) / nf )) -d -a 2 generic/open_all.txt generic/mcA_
  tot=0; for f in generic/mcA_??; do tot=$((tot + $(wc -l < $f))); m=$(basename $f)
    pl=$(nice -n $(qnice) ./bin/mitm_tail plan $f $KL $LCUT 0 2>&1); rc=$?; nb=$(echo "$pl" | sed -nE 's/.* blocks ([0-9]+) .*/\1/p' | tail -1); { [ $rc = 0 ] && [ -n "$nb" ]; } || { echo "plan $m FAILED (exit $rc, no 'blocks N' line; a file with more than 2^20 sources stops here: lower GEN_MF); engine output (last 15 lines):"; echo "$pl" | tail -15; return 1; }
    s=$(plan_sources "$pl"); { [ -n "$s" ] && [ "$s" -le "$SRC_CAP" ]; } || { echo "file $m has '$s' sources > cap $SRC_CAP (80% of 2^20): lower GEN_MF"; return 1; }; echo $nb > generic/mitm/plan_$m; done
  [ $tot = $no ] || { echo "split $tot != $no"; return 1; }
  note "Cprep: open $no cores in $nf file(s) of at most $GEN_MF, KL $KL, LIM $LCUT, blocks $(cat generic/mitm/plan_* | tr '\n' ' ')"; return 0; }

# range call: one mitm_tail process over the BPU blocks of the unit, NT threads (the threads pull blocks of the range; MEASURED at 181: with one block per call NT never worked)
mitm_range(){ # $1 cores file, $2 plan nb, $3 call index, $4 BPU, $5 outdir, $6 label
  b=$(( $3 * $4 )); e=$((b+$4)); [ $e -gt $2 ] && e=$2; NT=$(mthreads); o=$5/call_$b; mkdir -p $5; rm -f $o.out.part $o.err.part
  /usr/bin/time -l nice -n $(qnice) ./bin/mitm_tail run $1 $KL $LCUT 0 $NT $b $e > $o.out.part 2> $o.err.part < /dev/null || { echo "mitm $6 blocks $b..$e failed"; return 1; }
  grep -q 'FULL 0' $o.out.part || { echo "mitm $6 blocks $b..$e: FULL nonzero or missing"; return 1; }
  [ "$(grep -c '^BLOCK' $o.out.part)" = $((e-b)) ] || { echo "mitm $6 blocks $b..$e: BLOCK line count $(grep -c '^BLOCK' $o.out.part) != $((e-b))"; return 1; }
  echo "$6 blocks $b..$e of $2 KL$KL LIM$LCUT NT$NT $(( $(date +%s)-$7 ))s rss $(grep -E 'maximum resident|peak memory footprint' $o.err.part | awk '{printf "%.1fGB",$1/1e9}')" >> $5/times.log
  mv $o.err.part $o.err; mv $o.out.part $o.out; return 0; }
run_C(){ u=$1; r=${u#C_}; m=${r%_*}; c=$((10#${r##*_})); s=$(date +%s); mitm_range generic/$m $(planb $m) $c $BPU generic/mitm/$m $m $s; }

run_Cfin(){ echo "ALL DONE $(date)" >> generic/mitm/times.log; note "generic part DONE: stage C all blocks FULL 0; stage B synj2 ranges survivors 0"; return 0; }
. ./tails/tails_units.sh
