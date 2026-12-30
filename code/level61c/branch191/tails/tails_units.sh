#!/bin/bash
# tails_units.sh : the NON-generic parts of branch191 (two free tails u, y; W one of the live 59-sets with S(W) > 2; near-critical sets; subcritical cores) as queue units.
# Clone of branch181/tails/tails_units.sh with the plan-A changes (build191/PLAN.md):
#   * S2  u-sieve with witnesses up to USIEVE_T = 1e9 (usieve_prod; byte-identical to usieve at the old bound, build191/usieve_g1/gate)
#   * S4  (build191/usieve_g1/S4_proof.md, S4_check.md; PROVED, check seat CLEAN; depends only on prop:l61height1e10, i.e. max U > 1e10):
#         U1 = ceil(1/(2/T* - 1e-10)) = 3000901 (asserted in Tprep); step 1 covers u <= U1 with ANY tail y; there is NO middle sieve, NO TM unit, NO middle wheel.
#         Row 7 (band, tau = 1/u + 1/y < 2/T*) is unchanged.
#   * S1/G3  the tails wheel (T1B) is replaced by the syndrome join synj2 on the pooled step-1 open cores (units T1S_NN, y <= LCUT); mitm_tail from LCUT on
#   * wit_deep is DROPPED on tails (MEASURED at 181: kills 0 there); rs_run runs on the chunk directly.  G1b is NOT used on tails (generic only).
#   * range calls with threads for T1C (TAILS_BPU blocks per unit, NT = q/THREADS_mitm), band units sized by tails/bandplan.txt (cost per family), longest family first.
#   * S3  (build191/s3): per-family T* from tails/tstar_table.src (frozen as tstar_table.txt at Tprep); ABSENT table = global TSTAR / U1 as before.  Step 1 of family F uses U1_F, the band of F uses T*_F; stamps tails/s1/F<K>/TSTAR and tails/band/F<K>/TSTAR are checked at reuse and at Tfin.
#   * G2+H1 (build191/g2h1, integrated 2026-12-27): T1C runs bin/mitm_g2h1 (not mitm_tail) with H1=1 (mod-8 join class, prop:onemodfour, w = 60) on PASSES: tails/mitm/files_<p> = comma list of up to TAILS_GRP (5) files of MF (1e5) open cores,
#         one list per pass (G2, ids stay local per file).  Output lines BF / ENDBLK / DONEF replace the old per-file BLOCK sums for the checks.  Generic C units stay on mitm_tail (query-bound, keeps the independent Cgate vs mitm_fast).
#         Tgate (new): mitm_g2h1 H1=0 == mitm_tail on 2 blocks, H1=1 hash == AUDIT hash8 of the old join, plants 20/20 with H1=1.  TAILS_AUDIT=1 adds AUDIT=1 to every T1C unit (hash8 == hash required).
# Units:  Tprep | Tsv_F<K> | Tsv_nc | TB_F<K>_<g> | TE_F<K> | T1A_<g>_<NN> | T1Cprep | Tgate | T1S_<NN> | T1C_<pass>_<ii> | Tsub | Tfin
# Sourced with cwd = the branch folder (by qunits.sh).  TAILS_OFF=1 (tests only) removes every tails unit from the list.
TD=tails; TS=$TSTAR; CH=${TAILS_CH:-2000}; TBPU=${TAILS_BPU:-4}; MF=${TAILS_MF:-100000}; GRP=${TAILS_GRP:-5}; TKL=${TAILS_KL:-$KL}; TG2=bin/mitm_g2h1; export H1=${H1:-1}
TSB=bin; TBS=$TSB/bandscan30
. $TD/tstar.sh || return 1
tnote(){ echo "- $(date '+%F %H:%M') $TAG tails: $*" >> $ROOT/STATE.md; }
TG(){ ( echo "default(nbthreads, 1);"; echo "$2"; cat "$1" ) | nice -n $(qnice) gp -q -s 600000000 2>&1; }
tlive(){ if [ -n "$TEST_LIVE" ]; then echo $TEST_LIVE; else cat $TD/live.txt 2>/dev/null; fi; }      # TEST_LIVE (tests only): restrict the tails units to these families and skip the near sets
torder(){ if [ -s $TD/bandplan.txt ]; then sort -k2 -nr $TD/bandplan.txt | cut -d" " -f1 | grep -x -f <(tlive | tr " " "\n"); else tlive; fi; }      # family numbers, estimated band cost descending (longest first)
tgroups(){ for K in $(tlive); do echo F$K; done; echo nc; }
tchunks(){ ls $TD/s1/$1/ 2>/dev/null | sed -n 's/^c_\([0-9]*\)$/\1/p'; }
nbper(){ awk -v k=$1 '$1==k{print $4}' $TD/bandplan.txt 2>/dev/null | head -1 | grep . || echo 1; }       # offsets per band unit of family K (64 / n units)
td(){ [ -e $Q/done/$1 ]; }
tplan(){ nb=$(cat $TD/mitm/plan_$1); [ -n "$TEST_TMAXBLK" ] && [ "${nb:-0}" -gt "$TEST_TMAXBLK" ] && nb=$TEST_TMAXBLK; echo $nb; }   # TEST_TMAXBLK: tests only (caps the blocks per T1C pass)

tails_unit_list_front(){ [ -n "$TAILS_OFF" ] && return 0
  echo Tprep
  for K in $(tlive); do echo Tsv_F$K; done; echo Tsv_nc
  for K in $(torder); do nb=$(nbper $K); g=0; while [ $((g*nb)) -lt 64 ]; do echo TB_F${K}_$g; g=$((g+1)); done; done
  for K in $(torder); do echo TE_F$K; done; }
tails_unit_list_back(){ [ -n "$TAILS_OFF" ] && return 0
  for g in $(tgroups); do for n in $(tchunks $g); do echo T1A_${g}_$n; done; done
  echo T1Cprep
  [ -s $TD/mitm/open_all ] && echo Tgate
  [ -s $TD/mitm/open_all ] && { i=0; while [ $i -lt $NB_SYNJ ]; do echo T1S_$(cn $i); i=$((i+1)); done; }
  for m in $(ls $TD/mitm/plan_* 2>/dev/null | sed "s|.*/plan_||"); do nb=$(tplan $m); i=0; while [ $((i*TBPU)) -lt $nb ]; do echo T1C_${m}_$(printf %03d $i); i=$((i+1)); done; done
  echo Tsub; echo Tfin; }
tails_unit_list(){ tails_unit_list_front; tails_unit_list_back; }
tails_unit_class(){ case "$1" in T1C_*|Tgate) echo mitm;; T1S_*) echo synj;; TB_*|TE_*) echo band;; Tsv_*) echo sieve;; T1A_*) echo gp;; *) echo light;; esac; }
tails_unit_ready(){ u=$1; case "$u" in
  Tprep) return 0;;
  Tsv_*|TB_*|TE_*|Tsub) td Tprep;;
  T1A_*) g=${u#T1A_}; g=${g%_*}; td Tsv_$g;;
  T1Cprep) td Tprep || return 1; for g in $(tgroups); do td Tsv_$g || return 1; for n in $(tchunks $g); do td T1A_${g}_$n || return 1; done; done; return 0;;
  T1S_*) td T1Cprep && [ ! -e ${Q:-q}/MITM_HOLD ];;
  Tgate|T1C_*) td T1Cprep && [ ! -e ${Q:-q}/MITM_HOLD ];;
  Tfin) for v in $(tails_unit_list); do [ $v = Tfin ] && continue; td $v || return 1; done; return 0;;
  *) return 1;; esac; }
tails_unit_clean(){ u=$1; case "$u" in
  Tprep) rm -rf $TD/fam.part $TD/w.part;;
  Tsv_*) g=${u#Tsv_}; rm -rf $TD/s1/$g.part;;
  T1A_*) r=${u#T1A_}; g=${r%_*}; n=${r##*_}; rm -f $TD/s1/$g/$n.*.part;;
  T1Cprep) rm -rf $TD/mitm.part;;
  T1S_*) g=${u#T1S_}; rm -f $TD/synj/t_$g.out $TD/synj/t_$g.out.part $TD/synj/t_$g.ck $TD/synj/t_$g.ck.tmp $TD/synj/t_$g.log.part;;
  Tgate) rm -rf $TD/gate.part;;
  T1C_*) r=${u#T1C_}; m=${r%_*}; c=$((10#${r##*_})); rm -f $TD/mitm/out_$m/call_$((c*TBPU)).*.part;;
  TB_*|TE_*) rm -f $TD/band/*/*.part;;
  Tsub) rm -f $TD/sub/*.part;; *) :;; esac; }
tails_unit_run(){ u=$1; case "$u" in
  Tprep) t_prep;; Tsv_nc) t_svnc;; Tsv_*) t_sv ${u#Tsv_F};;
  T1A_*) r=${u#T1A_}; t_A $TD/s1/${r%_*} ${r##*_};;
  T1Cprep) t_Cprep;; Tgate) t_gate;; T1S_*) synj_run $TD/mitm/open_all ${u#T1S_} $TD/synj t;;
  T1C_*) r=${u#T1C_}; m=${r%_*}; c=$((10#${r##*_})); s=$(date +%s); mitm_range_g2 $(cat $TD/mitm/files_$m) $(tplan $m) $c $TBPU $TD/mitm/out_$m $m $s;;
  TB_*) r=${u#TB_F}; t_band ${r%_*} ${r##*_};; TE_*) t_edge ${u#TE_F};;
  Tsub) t_sub;; Tfin) t_fin;; *) return 1;; esac; }

t_prep(){ rm -rf $TD/fam.part $TD/w.part; mkdir -p $TD/fam.part $TD/w.part
  ./build.sh > /dev/null || { echo "build"; return 1; }
  # S4: U1 must be the exact ceiling of the proof (S4_proof.md); skipped only in tests (TEST_SMALL=1)
  # S3: legacy global check (no table) or per-family check of the frozen table below (after live.txt exists); USIEVE_T must cover the largest U1_F
  if [ -z "$TEST_SMALL" ]; then u1=$(TG /dev/null "print(ceil(1/(2/$TS - 1/10^10))); quit;" | head -1); [ "$u1" = "$U1" ] || { echo "U1 $U1 != ceil(1/(2/T* - 1e-10)) = $u1 (T* = $TS)"; return 1; }
    [ "$USIEVE_T" -ge "$U1" ] || { echo "USIEVE_T < U1"; return 1; }; fi
  if [ -e $TD/tstar_table.src ]; then cp $TD/tstar_table.src $TD/w.part/tstar_table.new; elif [ -e $TD/tstar_table.txt ]; then echo "tstar_table.txt exists but tstar_table.src is gone"; return 1; fi
  ( cd $TD/fam.part && TG ../fam.gp "" > ../w.part/fam.log ) || return 1
  nf=$(grep -c . $TD/fam.part/families.txt); nn=$(grep -c . $TD/fam.part/near.txt)
  [ "$nf" -gt 0 ] && [ "$nn" -ge 0 ] || { echo "family counts"; return 1; }
  tr=$(sed -nE 's/.* TRUNC=([0-9]+) .*/\1/p' stage0/COUNT); [ "$tr" = $((nf+nn)) ] || { echo "stage0 truncated loops $tr != families $nf + near $nn"; return 1; }
  if [ -e $TD/families.txt ]; then cmp -s $TD/fam.part/families.txt $TD/families.txt && cmp -s $TD/fam.part/near.txt $TD/near.txt || { echo "families differ from the adopted list"; return 1; }; fi
  nice -n $(qnice) $TSB/famcount > $TD/w.part/famcount.out 2> $TD/w.part/famcount.err
  grep -q "sets $((nf+nn)) S>2 $nf S<2 $nn ambiguous 0" $TD/w.part/famcount.err && ! grep -q TRUNCATED $TD/w.part/famcount.err || { echo famcount; return 1; }
  a(){ sed -E 's/.*F \[//; s/[] ]//g' "$@" | sort; }
  [ "$(a $TD/fam.part/families.txt $TD/fam.part/near.txt | md5 -q)" = "$(a $TD/w.part/famcount.out | md5 -q)" ] || { echo "two counts differ"; return 1; }
  grep -n -v 'class DEAD' $TD/fam.part/families.txt | cut -d: -f1 | tr '\n' ' ' | sed 's/ $//' > $TD/w.part/live.txt; echo >> $TD/w.part/live.txt
  for K in $(cat $TD/w.part/live.txt); do l=$(sed -n ${K}p $TD/fam.part/families.txt); TG /dev/null "print(concat(primes([2,$PREV]), eval(Str(\"[\", strsplit(\"$l\", \"F [\")[2])))); quit;" | head -1 > $TD/w.part/F$K.txt
    c=$(echo "$l" | sed -E 's/.*class \(([13]),([13])\).*/\1\2/'); case $c in 11) echo 1;; 33) echo 3;; 13) echo 0;; *) echo "class $K"; return 1;; esac > $TD/w.part/cls_F$K; done
  j=0; grep -v 'class DEAD' $TD/fam.part/near.txt | while read -r l; do j=$((j+1)); TG /dev/null "print(concat(primes([2,$PREV]), eval(Str(\"[\", strsplit(\"$l\", \"F [\")[2])))); quit;" | head -1 > $TD/w.part/N$j.txt
    c=$(echo "$l" | sed -E 's/.*class \(([13]),([13])\).*/\1\2/'); case $c in 11) echo 1;; 33) echo 3;; 13) echo 0;; esac > $TD/w.part/cls_N$j; done
  nl=$(grep -c -v 'class DEAD' $TD/fam.part/near.txt); [ "$(ls $TD/w.part/N*.txt 2>/dev/null | wc -l | tr -d ' ')" = "$nl" ] || { echo "near live sets"; return 1; }
  nlf=$(wc -w < $TD/w.part/live.txt | tr -d ' ')
  [ "$(for f in $TD/w.part/F*.txt $TD/w.part/N*.txt; do [ -e $f ] && awk -F, '{ if (NF == 59) print "ok" }' $f; done | grep -c ok)" = "$((nlf+nl))" ] || { echo "W files not 59 primes"; return 1; }
  # band plan (REFIT 2026-12-27, probe_f104/RESULTS.txt: (a) S-2 printed as "mantissa E-n" was parsed as the mantissa only (40 families: wrong tw ratio, 8.25 instead of 8.84 at F104 T 1.2e7); (b) measured/model at F104 offset 31 = 1.00 (6e6), 0.66 (1.2e7), 0.73 (2e7): factor BAND_GT6E6 = 0.70 for T > 6e6, ONE family one offset, ESTIMATE): cost of family K (core-h, ESTIMATE: fit 0.10 + 0.0094 sqrt(1/(S-2)) of idea191_opus section 1; x2 for a mixed class; x1.11 above 1/(S-2) = 1e5, MEASURED +11% at line 104) and units of at most 0.3 core-h (a power of 2 of the 64 offsets)
  TT=$TD/w.part/tstar_table.new; [ -e $TT ] || TT=/dev/null
  awk -v tt=$TT -v tdef=$TS -v u1def=$U1 -v gband=${BAND_GT6E6:-0.70} 'function r2f(s){ return (s+sqrt(s*s-4))/2 } function tw(sm,T,  S,d,c,E){ S=2+sm; d=sqrt(sm*(S+2)); c=2*r2f(S+2/T); E=c*(1+1e-6)/T; return (-d+sqrt(d*d+4*E))/2 }
    BEGIN{ while ((getline l < tt) > 0) { if (substr(l,1,1) == "#" || l == "") continue; split(l, a, " "); TT[a[1]] = a[2]; UU[a[1]] = a[3] } }
    {x=0; sm=0; c=""; for(i=1;i<=NF;i++){ if($i=="1/|2-S|") x=$(i+1); if($i=="S-2") { sm=$(i+1); if ($(i+2) ~ /^E-?[0-9]+$/) sm = sm * 10^(substr($(i+2), 2) + 0) } if($i=="class") c=$(i+1) } if (c=="DEAD") next; w=(c=="(1,1)"||c=="(3,3)")?1:2; T=((NR in TT)?TT[NR]:tdef); u1=((NR in TT)?UU[NR]:u1def);
     bc=0.0094*sqrt(x); cost=w*(0.10+bc*tw(sm,T)/tw(sm,6e6)); if (x>=100000) cost*=1.11; if (T>6e6) cost*=gband; n=1; while (cost/n>0.3 && n<64) n*=2; printf "%d %.3f %d %d %d %d %d\n", NR, cost, n, 64/n, T, w, u1 }' $TD/fam.part/families.txt > $TD/w.part/bandplan.txt
  if [ -e $TD/w.part/tstar_table.new ]; then tstar_validate $TD/w.part/tstar_table.new $TD/w.part/live.txt > $TD/w.part/tstar.ok || { echo "tstar table invalid"; return 1; }
    [ "$USIEVE_T" -ge "$(awk 'substr($1,1,1) != "#" && $3+0 > m {m=$3+0} END{print m}' $TD/w.part/tstar_table.new)" ] || { echo "USIEVE_T < max U1_F"; return 1; }
    if [ -e $TD/tstar_table.txt ]; then cmp -s $TD/w.part/tstar_table.new $TD/tstar_table.txt || { echo "tstar table differs from the frozen one"; return 1; }; fi; fi
  [ -e $TD/w.part/tstar_table.new ] && cp $TD/w.part/tstar_table.new $TD/tstar_table.txt
  cp $TD/fam.part/families.txt $TD/families.txt; cp $TD/fam.part/near.txt $TD/near.txt; cp $TD/w.part/live.txt $TD/live.txt; cp $TD/w.part/bandplan.txt $TD/bandplan.txt
  rm -rf $TD/fam.part $TD/w; mv $TD/w.part $TD/w
  tnote "Tprep: families recounted (GP exact and famcount): $nf with S > 2 ($nlf live), $nn near ($nl live); stage0 truncated loops $tr agree; U1 default $U1 (S4), per-family T*/U1 table $(tstar_has && echo "frozen, $(grep -vc "^#" $TD/tstar_table.txt) rows" || echo ABSENT); binaries built"; return 0; }

chunk(){ split -l $CH -d -a 3 $1 $2/c_; for f in $2/c_*; do [ -e "$f" ] || return 1; done
  [ "$(cat $2/c_* | wc -l)" = "$(wc -l < $1)" ] || return 1; md5 -q $1 > $1.md5; wc -l < $1 > $1.n; rm -f $1; return 0; }
t_sv(){ K=$1; g=F$K; sd=$TD/s1/$g.part; rm -rf $sd; mkdir -p $sd; W=$TD/w/F$K.txt; c=$(cat $TD/w/cls_F$K); U1F=$(u1_of $K) || return 1; TF=$(tstar_of $K) || return 1
  [ "$U1F" -le "$USIEVE_T" ] || { echo "U1_F $U1F > USIEVE_T"; return 1; }
  RSS_MAX_KB=${USIEVE_RSS_KB:-4000000} nice -n $(qnice) $TSB/usieve_prod $W $c $USIEVE_T $HNEXT $U1F > $sd/u.txt 2> $sd/sv.log || return 1
  [ "$(tail -1 $sd/u.txt)" -le "$U1F" ] 2>/dev/null || [ ! -s $sd/u.txt ] || { echo "u above U1_F"; return 1; }
  grep -q "^DONE cls $c" $sd/sv.log || { echo "usieve_prod: no DONE line"; return 1; }
  TG $TD/mkcores.gp "WF=\"$W\"; UF=\"$sd/u.txt\"; OUT=\"$sd/cores.txt\";" > $sd/mk.log; grep -q '^cores' $sd/mk.log || return 1
  [ "$(wc -l < $sd/cores.txt)" = "$(wc -l < $sd/u.txt)" ] || return 1; chunk $sd/cores.txt $sd || return 1
  tstar_stamp $sd $K || return 1
  rm -rf $TD/s1/$g; mv $sd $TD/s1/$g
  tnote "Tsv_$g: step-1 (u <= U1_F = $U1F, T*_F = $TF, witnesses <= $USIEVE_T) $(cat $TD/s1/$g/sv.log)"; return 0; }
t_svnc(){ sd=$TD/s1/nc.part; rm -rf $sd; mkdir -p $sd; : > $sd/cores.txt; : > $sd/sv.log
  for W in $([ -n "$TEST_LIVE" ] || echo $TD/w/N*.txt); do [ -e "$W" ] || continue; j=$(basename $W .txt); c=$(cat $TD/w/cls_$j)
    um=$(TG /dev/null "W = eval(readstr(\"$W\")[1]); S = sum(i = 1, #W, 1/W[i]); if(S >= 2, error(S)); print(ceil(1/(2 - S)) - 1); quit;" | head -1)
    : > $sd/u_$j.txt
    if [ "$um" -ge $((CANDB+1)) ]; then RSS_MAX_KB=${USIEVE_RSS_KB:-4000000} nice -n $(qnice) $TSB/usieve_prod $W $c $USIEVE_T $((CANDB+1)) $um > $sd/u_$j.txt 2>> $sd/sv.log || return 1; fi
    TG /dev/null "W = eval(readstr(\"$W\")[1]); S = sum(i = 1, #W, 1/W[i]); U = readvec(\"$sd/u_$j.txt\"); for(i = 1, #U, if(S + 1/U[i] <= 2, error(U[i]))); print(\"ok\"); quit;" | grep -q '^ok' || { echo "nc mass $j"; return 1; }
    TG $TD/mkcores.gp "WF=\"$W\"; UF=\"$sd/u_$j.txt\"; OUT=\"$sd/cores.txt\";" >> $sd/mk.log; done
  [ -s $sd/cores.txt ] || { rm -rf $sd/cores.txt; : > $sd/c_000; echo 0 > $sd/cores.txt.n; rm -rf $TD/s1/nc; mv $sd $TD/s1/nc; tnote "Tsv_nc: 0 near-critical cores (u > $CANDB)"; return 0; }
  chunk $sd/cores.txt $sd || return 1; rm -rf $TD/s1/nc; mv $sd $TD/s1/nc; tnote "Tsv_nc: $(cat $TD/s1/nc/cores.txt.n | tr -d ' ') near-critical cores (u > $CANDB)"; return 0; }

# step 1 on tails: NO wit_deep (kills 0 on tails, MEASURED at 181); rs_run on the chunk itself
t_A(){ d=$1; n=$2; f=$d/c_$n; o=$d/$n; [ -e $f ] || return 1
  rm -f $o.cert $o.open $o.cert.part $o.open.part $o.rs.log.part
  [ -s $f ] || { : > $o.cert.part; : > $o.open.part; echo "DONE cores 0" > $o.rs.log.part; for x in cert open rs.log; do mv $o.$x.part $o.$x; done; return 0; }
  touch $o.cert.part $o.open.part
  TG rs_run.gp "FILE=\"$f\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open.part\";" > $o.rs.log.part; grep -q '^DONE' $o.rs.log.part || return 1
  grep -q 'HIT [1-9]' $o.rs.log.part && { echo "rs HIT $d $n"; return 1; }
  for x in cert open rs.log; do mv $o.$x.part $o.$x; done; return 0; }
# t_pass_flush : close the pass collected in lst (uses M TD p lst acc ns TKL LCUT TG2 of t_Cprep): files_<pn>, plan_<pn>, passes.log; the plan of the whole pass must itself stay <= 2^20 sources (the engine asserts) and <= SRC_CAP
t_pass_flush(){ pn=$(printf p%02d $p); echo "${lst//$M/$TD/mitm}" > $M/files_$pn
  pl=$(REQUIRE_ALL=1 nice -n $(qnice) $TG2 plan $lst $TKL $LCUT 0 2>&1); rc=$?; nb=$(echo "$pl" | sed -nE 's/.* blocks ([0-9]+) .*/\1/p' | tail -1); sp=$(plan_sources "$pl")
  { [ $rc = 0 ] && [ -n "$nb" ] && [ -n "$sp" ]; } || { echo "plan $pn FAILED (exit $rc, files: $lst): engine output (last 15 lines):"; echo "$pl" | tail -15; return 1; }
  [ $sp -le $SRC_CAP ] || { echo "pass $pn has $sp sources > cap $SRC_CAP although the single-file sum was $acc (sources not additive?)"; return 1; }
  echo $nb > $M/plan_$pn; echo "pass $pn files $ns single-file-sum $acc plan-sources $sp blocks $nb cap $SRC_CAP" >> $M/passes.log; p=$((p+1)); lst=""; acc=0; ns=0; return 0; }
t_Cprep(){ M=$TD/mitm.part; rm -rf $M; mkdir -p $M; : > $M/open_all
  for g in $(tgroups); do for n in $(tchunks $g); do cat $TD/s1/$g/$n.open >> $M/open_all || return 1; done; done
  no=$(wc -l < $M/open_all | tr -d ' ')
  if [ $no -eq 0 ]; then rm -f $M/open_all; rm -rf $TD/mitm; mv $M $TD/mitm; tnote "T1Cprep: 0 open step-1 cores, no synj / mitm unit"; return 0; fi
  split -l $MF -d -a 2 $M/open_all $M/mf_
  # G2: passes sized from the ACTUAL source count (cores x windows, record packing needs < 2^20): each file is planned ALONE (REQUIRE_ALL=1) to read its sources; a pass takes files while the total stays <= SRC_CAP (80% of 2^20) and at most GRP files;
  # one file above the cap stops loudly; then ONE plan per pass (one list) is the authoritative check (the engine asserts < 2^20 itself).  Pure function of the file contents: a rerun of the unit gives the same passes.
  fl=$(ls $M/mf_??); nfl=$(echo "$fl" | wc -l | tr -d ' '); p=0; lst=""; acc=0; ns=0
  for f in $fl; do one=$(REQUIRE_ALL=1 nice -n $(qnice) $TG2 plan $f $TKL $LCUT 0 2>&1); rc=$?; s=$(plan_sources "$one")
    { [ $rc = 0 ] && [ -n "$s" ]; } || { echo "single-file plan of $f FAILED (exit $rc; a file with more than 2^20 sources stops here: lower TAILS_MF): engine output (last 15 lines):"; echo "$one" | tail -15; return 1; }
    [ $s -le $SRC_CAP ] || { echo "file $f has $s sources > cap $SRC_CAP (80% of 2^20): lower TAILS_MF"; return 1; }
    if [ -n "$lst" ] && { [ $((acc + s)) -gt $SRC_CAP ] || [ $ns -ge $GRP ]; }; then t_pass_flush || return 1; fi
    lst="${lst:+$lst,}$f"; acc=$((acc + s)); ns=$((ns + 1)); done
  [ -n "$lst" ] && { t_pass_flush || return 1; }
  [ "$(cat $M/files_p?? | tr ',' '\n' | wc -l | tr -d ' ')" = "$nfl" ] || { echo "pass files != mf files"; return 1; }
  rm -rf $TD/mitm; mv $M $TD/mitm
  tnote "T1Cprep: $no open step-1 cores (all groups) in $nfl files, $p G2 pass(es) of at most $GRP files, KL $TKL, H1 $H1, LIM $LCUT, blocks $(cat $TD/mitm/plan_* | tr '\n' ' ')"; return 0; }

# one G2 range call: ONE mitm_g2h1 process over a pass (comma list of files), blocks [b, e); H1 on; per-block checkpoint lines BF / ENDBLK; strict parse of the output
mitm_range_g2(){ files=$1; nbk=$2; c=$3; bpu=$4; od=$5; lab=$6; s0=$7; b=$(( c * bpu )); e=$((b+bpu)); [ $e -gt $nbk ] && e=$nbk; NT=$(mthreads); o=$od/call_$b; mkdir -p $od; rm -f $o.out.part $o.err.part
  nf=$(echo $files | tr ',' '\n' | wc -l | tr -d ' '); AU=""; [ -n "$TAILS_AUDIT" ] && AU="AUDIT=1"
  env $AU H1=$H1 REQUIRE_ALL=1 /usr/bin/time -l nice -n $(qnice) $TG2 run $files $TKL $LCUT 0 $NT $b $e > $o.out.part 2> $o.err.part < /dev/null || { echo "mitm_g2h1 $lab blocks $b..$e failed"; return 1; }
  g2_check $o.out.part $b $e $nf "$H1" "$AU" $o.err.part || { echo "mitm_g2h1 $lab blocks $b..$e: output check failed"; return 1; }
  echo "$lab blocks $b..$e of $nbk files $nf KL$TKL H1=$H1 LIM$LCUT NT$NT $(( $(date +%s)-$s0 ))s rss $(grep -E 'maximum resident|peak memory footprint' $o.err.part | awk '{printf "%.1fGB",$1/1e9}')" >> $od/times.log
  mv $o.err.part $o.err; mv $o.out.part $o.out; return 0; }
# g2_check OUT B E NF H1 AUDIT : DONE line with FULL 0; no FULL lines; ENDBLK set = [B,E); BF lines = (E-B) x NF each with full 0; DONEF x NF each with full 0 (and n8 == exact, hash8 == hash when AUDIT); FILEINFO x NF selected == cores; MEM line says the H1 state
g2_check(){ local o=$1 b=$2 e=$3 nf=$4 h1=$5 au=$6 ex   # LOCAL: these names are the caller (mitm_range_g2) variables; the globals made the final mv rename the wrong files (bug found by verify_recount)
  grep -q "^DONE blocks \[$b, $e) .* FULL 0 " $o || return 1; grep -q '^FULL ' $o && return 1
  [ "$(grep '^ENDBLK' $o | awk '{print $2}' | sort -n | tr '\n' ' ')" = "$(seq $b $((e-1)) | tr '\n' ' ')" ] || return 1
  # BF / DONEF lines exist only for files with at least one hit (exact > 0): all must show full 0, and their exact sums must equal the DONE line's exact; FILEINFO is on stderr (file $o.err.part -> $7)
  ex=$(sed -nE 's/^DONE blocks .* exact ([0-9]+) FULL .*/\1/p' $o); [ -n "$ex" ] || return 1
  grep '^BF ' $o | awk '$6!="full" || $7!=0 {x++} END{exit x>0}' || return 1; [ "$(grep '^BF ' $o | awk '{s+=$5} END{print s+0}')" = "$ex" ] || return 1
  grep '^DONEF ' $o | awk -v n=$nf '$6!="full" || $7!=0 || $3>=n {x++} END{exit x>0}' || return 1; [ "$(grep '^DONEF ' $o | awk '{s+=$5} END{print s+0}')" = "$ex" ] || return 1
  [ "$(grep -c '^FILEINFO' $7)" = "$nf" ] && grep '^FILEINFO' $7 | awk '$5!=$7 {x++} END{exit x>0}' || return 1
  [ "$h1" = 0 ] || grep -q '^MEM model.* H1 true' $o || return 1
  [ -z "$au" ] || grep '^DONEF ' $o | awk '{for(i=1;i<=NF;i++){ if($i=="exact") ex=$(i+1); if($i=="n8") n8=$(i+1); if($i=="hash") h=$(i+1); if($i=="hash8") h8=$(i+1) } if (ex!=n8 || h!=h8) x++} END{exit x>0}' || return 1
  return 0; }

# Tgate: engine identity on the first TGATE_N open step-1 cores (a sample file; both engines, LIM = LCUT): (1) mitm_g2h1 H1=0 BLOCK lines == mitm_tail BLOCK lines on 2 blocks;
# (2) mitm_g2h1 H1=1: per-file exact and hash == n8 / hash8 of the AUDIT run of the OLD join (H1=0 AUDIT=1); (3) plants 20 of 20 with H1=1.
t_gate(){ G=$TD/gate.part; rm -rf $G; mkdir -p $G; head -${TGATE_N:-300} $TD/mitm/open_all > $G/g.txt; ng=$(wc -l < $G/g.txt | tr -d ' ')
  [ "$ng" -ge ${TGATE_MIN:-1} ] || { echo "tails gate cores $ng"; return 1; }
  nb=$(REQUIRE_ALL=1 nice -n $(qnice) $TG2 plan $G/g.txt $TKL $LCUT 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$nb" ] && [ "$nb" -ge 1 ] || { echo "gate plan"; return 1; }
  b1=$(( nb > 3 ? 3 : nb-1 )); b2=$(( nb > 12 ? 12 : nb-1 )); NT=$(mthreads)
  for b in $b1 $b2; do
    r1=$(H1=0 REQUIRE_ALL=1 nice -n $(qnice) $TG2 run $G/g.txt $TKL $LCUT 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    r2=$(nice -n $(qnice) ./bin/mitm_tail run $G/g.txt $TKL $LCUT 0 $NT $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    [ -n "$r1" ] && [ "$r1" = "$r2" ] || { echo "gate: mitm_g2h1 H1=0 != mitm_tail at block $b: [$r1] [$r2]"; return 1; }
    H1=0 AUDIT=1 REQUIRE_ALL=1 nice -n $(qnice) $TG2 run $G/g.txt $TKL $LCUT 0 $NT $b $((b+1)) > $G/a0.out 2>&1; H1=1 REQUIRE_ALL=1 nice -n $(qnice) $TG2 run $G/g.txt $TKL $LCUT 0 $NT $b $((b+1)) > $G/a1.out 2>&1
    x=$(grep '^DONEF file 0' $G/a0.out | sed -E 's/.* n8 ([0-9]+) hash8 ([0-9a-f]+).*/\1 \2/'); y=$(grep '^DONEF file 0' $G/a1.out | sed -E 's/.* exact ([0-9]+) full 0 hash ([0-9a-f]+).*/\1 \2/')
    # DONEF lines exist only for files with at least one hit (see g2_check): when a sampled block has none, both runs must say exact 0 on their DONE line and the pair is (0, 0000000000000000) (191, 2026-12-30: block 3 of the real 300-core sample has no hit, the gate failed on two empty strings)
    [ -n "$x" ] || { grep -q '^DONE .* exact 0 FULL 0 ' $G/a0.out && ! grep -q '^DONEF ' $G/a0.out && x="0 0000000000000000"; }
    [ -n "$y" ] || { grep -q '^DONE .* exact 0 FULL 0 ' $G/a1.out && ! grep -q '^DONEF ' $G/a1.out && y="0 0000000000000000"; }
    [ -n "$x" ] && [ "$x" = "$y" ] || { echo "gate: H1=1 [$y] != old join passing the mod-8 predicate [$x] at block $b"; return 1; }; done
  p=$(H1=1 REQUIRE_ALL=1 nice -n $(qnice) $TG2 run $G/g.txt $TKL $LCUT 0 $NT $b1 $((b1+1)) 20 2>&1 | grep '^PLANT'); echo "$p" | grep -q 'found 20 of 20' || { echo "gate plants: $p"; return 1; }
  rm -rf $TD/gate; mv $G $TD/gate
  tnote "Tgate passed: mitm_g2h1 H1=0 == mitm_tail (blocks $b1, $b2), H1=1 == old join + mod-8 predicate (n8/hash8), plants 20 of 20, on $ng tails open cores, KL $TKL, LIM $LCUT"; return 0; }

t_band(){ K=$1; G=$2; nb=$(nbper $K); D=$TD/band/F$K; mkdir -p $D; TSF=$(tstar_of $K) || return 1; TQ=""; tstar_has && TQ="TTAB=\"$TTAB\";"
  if [ -e $D/TSTAR ]; then tstar_check $D $K || return 1; else { ls $D/o_*.in $D/edge.* >/dev/null 2>&1 && { echo "band dir $D has outputs but no TSTAR stamp"; return 1; }; tstar_stamp $D $K || return 1; }; fi; o0=$((G*nb)); o1=$((o0+nb)); [ $o1 -gt 64 ] && o1=64; OFF=$o0
  while [ $OFF -lt $o1 ]; do f=$D/o_$OFF
    if [ -s $f.in ] && [ -s $f.res ] && grep -q '^RESULT' $f.res && grep -q '^EXACT .* hits 0 surv 0$' $f.ex 2>/dev/null; then OFF=$((OFF+1)); continue; fi
    rm -f $f.in.part $f.res.part $f.ex.part
    ( cd $TD && TG mkband.s3.gp "K=$K; TS=$TSF; $TQ STRIDE=64; OFF=$OFF; MAXP=0; PLANT=0; OUT=\"band/F$K/o_$OFF.in.part\";" > /dev/null )
    [ "$(wc -l < $f.in.part | tr -d ' ')" = 7 ] || { echo "input $K $OFF"; return 1; }
    nice -n $(qnice) $TBS < $f.in.part > $f.res.part 2> $f.err || return 1
    grep -q '^RESULT' $f.res.part || { echo "no RESULT $K $OFF"; return 1; }
    grep -q '^FILTER .* tcls' $f.res.part || return 1; grep -q '^STAGEB mode [12]' $f.err && { echo "PREDROP on"; return 1; }
    TG $TD/exact.gp "IN=\"$f.in.part\"; RES=\"$f.res.part\";" > $f.ex.part; grep -q '^EXACT .* hits 0 surv 0$' $f.ex.part || { echo "band hit/surv $K $OFF"; return 1; }
    mv $f.in.part $f.in; mv $f.res.part $f.res; mv $f.ex.part $f.ex; OFF=$((OFF+1)); done; return 0; }
t_edge(){ K=$1; D=$TD/band/F$K; mkdir -p $D; f=$D/edge; rm -f $f.*.part; TSF=$(tstar_of $K) || return 1; TQ=""; tstar_has && TQ="TTAB=\"$TTAB\";"
  if [ -e $D/TSTAR ]; then tstar_check $D $K || return 1; else { ls $D/o_*.in $D/edge.* >/dev/null 2>&1 && { echo "band dir $D has outputs but no TSTAR stamp"; return 1; }; tstar_stamp $D $K || return 1; }; fi
  ( cd $TD && TG mkband.s3.gp "K=$K; TS=$TSF; $TQ STRIDE=64; OFF=0; MAXP=0; PLANT=0; OUT=\"band/F$K/edge.in0.part\";" > /dev/null )
  OFF=0; : > $f.res.part; while [ $OFF -lt 64 ]; do
    rm -f $f.in.part; TG /dev/null "L = readstr(\"$f.in0.part\"); x = eval(strsplit(L[3], \" \")); for(i = 1, #L, write(\"$f.in.part\", if(i == 3, Str(x[2] - 60, \" \", x[2]), if(i == 5, Str(\"64 $OFF 0\"), L[i])))); quit;" > /dev/null
    NOFILTER=1 nice -n $(qnice) $TBS < $f.in.part >> $f.res.part 2>/dev/null || return 1; OFF=$((OFF+1)); done
  [ "$(grep -c '^RESULT' $f.res.part)" = 64 ] || return 1; grep -q '^SURV\|^SAMESURV' $f.res.part && { echo "edge SURV $K"; return 1; }
  TG $TD/exact.gp "IN=\"$f.in.part\"; RES=\"$f.res.part\";" > $f.ex.part; grep -q 'hits 0 surv 0$' $f.ex.part || return 1
  mv $f.res.part $f.res; mv $f.ex.part $f.ex; rm -f $f.in.part $f.in0.part; return 0; }
t_sub(){ mkdir -p $TD/sub; o=$TD/sub/wheel; rm -f $o.part
  nexp=$(sed -nE 's/.* NNEAR=([0-9]+) .*/\1/p' stage0/COUNT)
  r=$(TG /dev/null "V = readvec(\"stage0/near.txt\"); m = 0; for(i = 1, #V, my(S = sum(j = 1, #V[i], 1/V[i][j])); if(S >= 2 || S <= 2 - 1/6400, error(i)); m = max(m, 1/(2 - S))); print(#V, \" \", ceil(m) + 1); quit;" | head -1)
  set -- $r; [ "$1" = "$nexp" ] && [ "$1" -gt 0 ] || { echo "sub count $r vs $nexp"; return 1; }; LS=$2
  nice -n $(qnice) ./bin/wheel run stage0/near.txt $LS 1 > $o.part 2>&1 < /dev/null || return 1
  grep -q 'survivors 0 ' $o.part || return 1; echo "cores $1 max ymax+1 LIM $LS" >> $o.part; mv $o.part $o; return 0; }
t_fin(){ t_verify_tstar || return 1; date > $TD/DONE; tnote "tails DONE: step 1 (u <= U1, rs, synj2 <= LCUT, mitm), band, edge, near-critical, subcritical all passed"; return 0; }

# S3: at Tfin, for every live family: step-1 stamp and band stamp equal the table; every band input's window line (line 3 of o_*.in) equals a fresh mkband at T*_F
# (one GP call per family, offset 0).  Loud failure on any mismatch.
t_verify_tstar(){ for K in $(tlive); do T=$(tstar_of $K) || return 1; tstar_check $TD/s1/F$K $K || return 1; tstar_check $TD/band/F$K $K || return 1
    TQ=""; tstar_has && TQ="TTAB=\"$TTAB\";"
    ( cd $TD && TG mkband.s3.gp "K=$K; TS=$T; $TQ STRIDE=64; OFF=0; MAXP=0; PLANT=0; OUT=\"band/F$K/chk.in.part\";" > /dev/null ) || return 1
    w=$(sed -n 3p $TD/band/F$K/chk.in.part); rm -f $TD/band/F$K/chk.in.part
    for f in $TD/band/F$K/o_*.in; do [ -e "$f" ] || continue; [ "$(sed -n 3p $f)" = "$w" ] || { echo "band input $f window != T*_F=$T"; return 1; }; done
  done; return 0; }
