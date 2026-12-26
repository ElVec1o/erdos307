#!/bin/bash
# tails_units.sh : the NON-generic parts of branch H (two free tails u, y; W one of the live 59-sets with S(W) > 2; the near-critical
# sets; the subcritical cores), as restartable units for the queue of ../qworker.sh.  H, PREV, HNEXT, KL, CANDB come from ../H.conf via ../hconf.sh.
# Derived from branch179/tails/tails_units.sh (2026-12-24, run to completion 2026-12-25); parameterised 2026-12-25 for h = 181 .. 281: NO constant of h = 179 remains.
# Sourced with cwd = the branch folder (by qunits.sh).  Same discipline: a unit removes its own outputs, writes NAME.part, renames, and only then
# is q/done/ID written by the worker; a failed check returns 1 (the worker retries twice, then writes q/ALARM).
# Functions: tails_unit_list, tails_unit_ready, tails_unit_run, tails_unit_clean, tails_unit_class, tails_unit_classmax.
#
# Units (TD = tails):
#   Tprep          : builds bin/ (build.sh), recounts the families two ways (fam.gp exact, famcount fixed point), writes TD/families.txt, near.txt, live.txt
#                    (first run adopts them; later runs must reproduce them byte for byte), TD/w/F<K>.txt (live S > 2 sets), TD/w/N<J>.txt (live near-critical sets), TD/w/cls_*
#   Tsv_F<K>       : u-sieve; u <= U1 = 3000030 (= 3e6 (1 + 1e-5)) -> step-1 cores; U1 < u <= T* = 6e6 -> middle cores; chunks of CH cores
#   Tsv_nc         : near-critical: for each live set N<J>, primes CANDB < u < 1/(2 - S(W)) (exact: S(W) + 1/u > 2), u-sieve, cores, chunks
#   T1A_<g>_<NN>   : wit_deep (witnesses < 1e6) + rs_run on chunk NN of group g (F<K> step 1, or nc)            -> .open
#   T1B_<g>_<NN>   : wheel, tails y <= 2e12, on the .open cores; survivors 0 required
#   T1Cprep        : all T1A done -> TD/mitm/open_all (every group), split in files mf_N of at most MF cores, mitm_tail plan of each
#   T1C_mf_N_<BB>  : mitm_tail KL (the primes below h are in every core, KL = 41), LIM 2e12, blocks 8 BB .. 8 BB + 7, NT = 1;
#                    FULL 0 and every BLOCK line required (the L side is shared by all cores of a file: one file per 1e5 cores)
#   TM_F<K>_<NN>   : middle: wit_deep + rs_run, then wheel with LIM = ceil(u0 T*/(2 u0 - T*)) for u0 = smallest u of the chunk
#                    (1/u + 1/y >= 2/T* and u > T*/2 give y <= u T*/(2u - T*), decreasing in u); survivors 0 required
#   TB_F<K>_<G>    : band scan, offsets G*NB .. of 64 (21/23 split, |V| = 2^15, stride 64), window c(S)(1+1e-6)/T*; every dump line
#                    re-checked exactly (exact.gp): hits 0, surv 0 required.  PREDROP stays OFF (default of bandscan30; checked)
#   TE_F<K>        : the sliver below the window top: window [xhi - 60, xhi] (units 2^-100), NOFILTER=1, all 64 offsets; no SURV/hit
#   Tsub           : the subcritical cores of stage0/near.txt: exact ymax = 1/(2 - S(M)) computed in GP, wheel to ceil(max ymax) + 1 (count = stage0/COUNT NNEAR)
#   Tfin           : every unit present -> TD/DONE and a STATE note
TD=tails; TS=6000000; U1=3000030; CH=${TAILS_CH:-2000}; LIMW=2000000000000; NBPER=${TAILS_NB:-16}
TSB=bin; TBS=$TSB/bandscan30
tnote(){ echo "- $(date '+%F %H:%M') $TAG tails: $*" >> $ROOT/STATE.md; }
qnice(){ v=$(cat ${Q:-q}/NICE 2>/dev/null); echo ${v:-19}; }
TG(){ ( echo "default(nbthreads, 1);"; echo "$2"; cat "$1" ) | nice -n $(qnice) gp -q -s 600000000 2>&1; }   # one GP thread (wit_deep/rs_run used 1.7 cores without it)
tlive(){ cat $TD/live.txt 2>/dev/null; }                       # family line numbers of families.txt with class != DEAD
tgroups(){ for K in $(tlive); do echo F$K; done; echo nc; }
tchunks(){ ls $TD/s1/$1/ 2>/dev/null | sed -n 's/^c_\([0-9]*\)$/\1/p'; }   # chunk numbers of group $1 (after its Tsv unit)
tmchunks(){ ls $TD/mid/$1/ 2>/dev/null | sed -n 's/^c_\([0-9]*\)$/\1/p'; }
nbper(){ echo $NBPER; }   # offsets per band unit (config TAILS_NB; MEASURED job times at h = 179: 36 s (F1) .. 139 s (F13) user; re-measured at the target h, README)
td(){ [ -e $Q/done/$1 ]; }

tails_unit_list(){
  echo Tprep
  for K in $(tlive); do echo Tsv_F$K; done; echo Tsv_nc
  for g in $(tgroups); do for n in $(tchunks $g); do echo T1A_${g}_$n; echo T1B_${g}_$n; done; done
  echo T1Cprep; for m in $(ls $TD/mitm/plan_* 2>/dev/null | sed "s|.*/plan_||"); do nb=$(cat $TD/mitm/plan_$m); i=0; while [ $((i*8)) -lt $nb ]; do echo T1C_${m}_$(printf %03d $i); i=$((i+1)); done; done
  for K in $(tlive); do for n in $(tmchunks F$K); do echo TM_F${K}_$n; done; done
  for K in $(tlive); do nb=$(nbper $K); g=0; while [ $((g*nb)) -lt 64 ]; do echo TB_F${K}_$g; g=$((g+1)); done; echo TE_F$K; done
  echo Tsub; echo Tfin
}
tails_unit_class(){ case "$1" in T1C_*) echo mitm;; TB_*|TE_*) echo band;; *) echo light;; esac; }
tails_unit_classmax(){ v=$(cat ${Q:-q}/CLASSMAX_$1 2>/dev/null); [ -n "$v" ] && { echo $v; return; }; case "$1" in band) echo 3;; mitm) echo 5;; *) echo 64;; esac; }
tails_unit_ready(){ u=$1; case "$u" in
  Tprep) return 0;;
  Tsv_*|TB_*|TE_*|Tsub) td Tprep;;
  T1A_*) g=${u#T1A_}; g=${g%_*}; td Tsv_$g;;
  T1B_*) td T1A_${u#T1B_};; T1C_*) td T1Cprep && [ ! -e ${Q:-q}/MITM_HOLD ];;
  T1Cprep) td Tprep || return 1; for g in $(tgroups); do td Tsv_$g || return 1; for n in $(tchunks $g); do td T1A_${g}_$n || return 1; done; done; return 0;;
  TM_*) g=${u#TM_}; g=${g%_*}; td Tsv_$g;;
  Tfin) for v in $(tails_unit_list); do [ $v = Tfin ] && continue; td $v || return 1; done; return 0;;
  *) return 1;; esac; }
tails_unit_clean(){ u=$1; case "$u" in
  Tprep) rm -rf $TD/fam.part $TD/w.part;;
  Tsv_*) g=${u#Tsv_}; rm -rf $TD/s1/$g.part $TD/mid/$g.part;;
  T1A_*) r=${u#T1A_}; g=${r%_*}; n=${r##*_}; rm -f $TD/s1/$g/$n.*.part;;
  T1B_*) r=${u#T1B_}; g=${r%_*}; n=${r##*_}; rm -f $TD/s1/$g/$n.wheel.part;;
  T1C_*) rm -f $TD/mitm/*/*.part;; T1Cprep) rm -rf $TD/mitm.part;;
  TM_*) r=${u#TM_}; g=${r%_*}; n=${r##*_}; rm -f $TD/mid/$g/$n.*.part;;
  TB_*|TE_*) rm -f $TD/band/*/*.part;;
  Tsub) rm -f $TD/sub/*.part;; *) :;; esac; }
tails_unit_run(){ u=$1; case "$u" in
  Tprep) t_prep;; Tsv_nc) t_svnc;; Tsv_*) t_sv ${u#Tsv_F};;
  T1A_*) r=${u#T1A_}; t_A $TD/s1/${r%_*} ${r##*_};;
  T1B_*) r=${u#T1B_}; t_B $TD/s1/${r%_*} ${r##*_};;
  T1Cprep) t_Cprep;; T1C_*) t_C "$u";;
  TM_*) r=${u#TM_}; t_M $TD/mid/${r%_*} ${r##*_};;
  TB_*) r=${u#TB_F}; t_band ${r%_*} ${r##*_};; TE_*) t_edge ${u#TE_F};;
  Tsub) t_sub;; Tfin) t_fin;; *) return 1;; esac; }

t_prep(){ rm -rf $TD/fam.part $TD/w.part; mkdir -p $TD/fam.part $TD/w.part
  ./build.sh > /dev/null || { echo "build"; return 1; }
  ( cd $TD/fam.part && TG ../fam.gp "" > ../w.part/fam.log ) || return 1
  nf=$(grep -c . $TD/fam.part/families.txt); nn=$(grep -c . $TD/fam.part/near.txt)
  [ "$nf" -gt 0 ] && [ "$nn" -ge 0 ] || { echo "family counts"; return 1; }
  # the truncated loops of stage 0 (60th prime beyond CANDB) are exactly the 59-sets with S > 2 - 1/6400: counts must agree
  tr=$(sed -nE 's/.* TRUNC=([0-9]+) .*/\1/p' stage0/COUNT); [ "$tr" = $((nf+nn)) ] || { echo "stage0 truncated loops $tr != families $nf + near $nn"; return 1; }
  if [ -e $TD/families.txt ]; then cmp -s $TD/fam.part/families.txt $TD/families.txt && cmp -s $TD/fam.part/near.txt $TD/near.txt || { echo "families differ from the adopted list"; return 1; }; fi
  nice -n $(qnice) $TSB/famcount > $TD/w.part/famcount.out 2> $TD/w.part/famcount.err
  grep -q "sets $((nf+nn)) S>2 $nf S<2 $nn ambiguous 0" $TD/w.part/famcount.err && ! grep -q TRUNCATED $TD/w.part/famcount.err || { echo famcount; return 1; }
  a(){ sed -E 's/.*F \[//; s/[] ]//g' "$@" | sort; }
  [ "$(a $TD/fam.part/families.txt $TD/fam.part/near.txt | md5 -q)" = "$(a $TD/w.part/famcount.out | md5 -q)" ] || { echo "two counts differ"; return 1; }
  # live = class not DEAD (law mod 4, lem:l61mod4tails)
  grep -n -v 'class DEAD' $TD/fam.part/families.txt | cut -d: -f1 | tr '\n' ' ' | sed 's/ $//' > $TD/w.part/live.txt; echo >> $TD/w.part/live.txt
  for K in $(cat $TD/w.part/live.txt); do l=$(sed -n ${K}p $TD/fam.part/families.txt); TG /dev/null "print(concat(primes([2,$PREV]), eval(Str(\"[\", strsplit(\"$l\", \"F [\")[2])))); quit;" | head -1 > $TD/w.part/F$K.txt
    c=$(echo "$l" | sed -E 's/.*class \(([13]),([13])\).*/\1\2/'); case $c in 11) echo 1;; 33) echo 3;; 13) echo 0;; *) echo "class $K"; return 1;; esac > $TD/w.part/cls_F$K; done
  j=0; grep -v 'class DEAD' $TD/fam.part/near.txt | while read -r l; do j=$((j+1)); TG /dev/null "print(concat(primes([2,$PREV]), eval(Str(\"[\", strsplit(\"$l\", \"F [\")[2])))); quit;" | head -1 > $TD/w.part/N$j.txt
    c=$(echo "$l" | sed -E 's/.*class \(([13]),([13])\).*/\1\2/'); case $c in 11) echo 1;; 33) echo 3;; 13) echo 0;; esac > $TD/w.part/cls_N$j; done
  nl=$(grep -c -v 'class DEAD' $TD/fam.part/near.txt); [ "$(ls $TD/w.part/N*.txt 2>/dev/null | wc -l | tr -d ' ')" = "$nl" ] || { echo "near live sets"; return 1; }
  nlf=$(wc -w < $TD/w.part/live.txt | tr -d ' ')
  [ "$(for f in $TD/w.part/F*.txt $TD/w.part/N*.txt; do [ -e $f ] && awk -F, '{ if (NF == 59) print "ok" }' $f; done | grep -c ok)" = "$((nlf+nl))" ] || { echo "W files not 59 primes"; return 1; }
  cp $TD/fam.part/families.txt $TD/families.txt; cp $TD/fam.part/near.txt $TD/near.txt; cp $TD/w.part/live.txt $TD/live.txt
  rm -rf $TD/fam.part $TD/w; mv $TD/w.part $TD/w
  tnote "Tprep: families recounted (GP exact and famcount): $nf with S > 2 ($nlf live), $nn near ($nl live); stage0 truncated loops $tr agree; binaries built"; return 0; }

chunk(){ # $1 cores file, $2 dir.part : split into c_NN of CH lines
  split -l $CH -d -a 3 $1 $2/c_; for f in $2/c_*; do [ -e "$f" ] || return 1; done
  [ "$(cat $2/c_* | wc -l)" = "$(wc -l < $1)" ] || return 1; md5 -q $1 > $1.md5; wc -l < $1 > $1.n; rm -f $1; return 0; }   # disk: keep the chunks only
t_sv(){ K=$1; g=F$K; sd=$TD/s1/$g.part; m=$TD/mid/$g.part; rm -rf $sd $m; mkdir -p $sd $m; W=$TD/w/F$K.txt; c=$(cat $TD/w/cls_F$K)
  nice -n $(qnice) $TSB/usieve $W $c $TS $HNEXT $U1 > $sd/u.txt 2> $sd/sv.log || return 1
  nice -n $(qnice) $TSB/usieve $W $c $TS $((U1+1)) $TS > $m/u.txt 2> $m/sv.log || return 1
  for d in $sd $m; do TG $TD/mkcores.gp "WF=\"$W\"; UF=\"$d/u.txt\"; OUT=\"$d/cores.txt\";" > $d/mk.log; grep -q '^cores' $d/mk.log || return 1
    [ "$(wc -l < $d/cores.txt)" = "$(wc -l < $d/u.txt)" ] || return 1; chunk $d/cores.txt $d || return 1; done
  rm -rf $TD/s1/$g $TD/mid/$g; mv $sd $TD/s1/$g; mv $m $TD/mid/$g
  tnote "Tsv_$g: step-1 $(cat $TD/s1/$g/sv.log); middle $(cat $TD/mid/$g/sv.log)"; return 0; }
t_svnc(){ sd=$TD/s1/nc.part; rm -rf $sd; mkdir -p $sd; : > $sd/cores.txt; : > $sd/sv.log
  for W in $TD/w/N*.txt; do [ -e "$W" ] || continue; j=$(basename $W .txt); c=$(cat $TD/w/cls_$j)
    um=$(TG /dev/null "W = eval(readstr(\"$W\")[1]); S = sum(i = 1, #W, 1/W[i]); if(S >= 2, error(S)); print(ceil(1/(2 - S)) - 1); quit;" | head -1)
    nice -n $(qnice) $TSB/usieve $W $c $TS $((CANDB+1)) $um > $sd/u_$j.txt 2>> $sd/sv.log || return 1
    TG /dev/null "W = eval(readstr(\"$W\")[1]); S = sum(i = 1, #W, 1/W[i]); U = readvec(\"$sd/u_$j.txt\"); for(i = 1, #U, if(S + 1/U[i] <= 2, error(U[i]))); print(\"ok\"); quit;" | grep -q '^ok' || { echo "nc mass $j"; return 1; }
    TG $TD/mkcores.gp "WF=\"$W\"; UF=\"$sd/u_$j.txt\"; OUT=\"$sd/cores.txt\";" >> $sd/mk.log; done
  [ -s $sd/cores.txt ] || { rm -rf $sd/cores.txt; : > $sd/c_000; echo 0 > $sd/cores.txt.n; rm -rf $TD/s1/nc; mv $sd $TD/s1/nc; tnote "Tsv_nc: 0 near-critical cores (u > $CANDB)"; return 0; }
  chunk $sd/cores.txt $sd || return 1; rm -rf $TD/s1/nc; mv $sd $TD/s1/nc; tnote "Tsv_nc: $(cat $TD/s1/nc/cores.txt.n | tr -d ' ') near-critical cores (u > $CANDB)"; return 0; }

t_A(){ d=$1; n=$2; f=$d/c_$n; o=$d/$n; [ -e $f ] || return 1
  rm -f $o.s1 $o.cert $o.open $o.s1.part $o.cert.part $o.open.part; touch $o.s1.part
  [ -s $f ] || { : > $o.wd.log.part; echo "GP deep: cores in 0 survivors 0" > $o.wd.log.part; : > $o.cert.part; : > $o.open.part; echo "DONE cores 0" > $o.rs.log.part; for x in s1 cert open wd.log rs.log; do mv $o.$x.part $o.$x; done; return 0; }
  TG wit_deep.gp "FILE=\"$f\"; OUT=\"$o.s1.part\"; LIM=10^6;" | grep -v progress > $o.wd.log.part; grep -q survivors $o.wd.log.part || return 1
  touch $o.cert.part $o.open.part
  TG rs_run.gp "FILE=\"$o.s1.part\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open.part\";" > $o.rs.log.part; grep -q '^DONE' $o.rs.log.part || return 1
  grep -q 'HIT [1-9]' $o.rs.log.part && { echo "rs HIT $d $n"; return 1; }
  for x in s1 cert open wd.log rs.log; do mv $o.$x.part $o.$x; done; return 0; }
t_B(){ d=$1; n=$2; o=$d/$n.wheel; rm -f $o $o.part
  if [ ! -s $d/$n.open ]; then echo "no open cores" > $o.part; else
  nice -n $(qnice) ./bin/wheel run $d/$n.open $LIMW 1 > $o.part 2>&1 < /dev/null || return 1
  grep -q 'survivors 0 ' $o.part || { echo "wheel survivors $d $n"; return 1; }; fi; mv $o.part $o; return 0; }
MF=${TAILS_MF:-100000}
t_Cprep(){ M=$TD/mitm.part; rm -rf $M; mkdir -p $M; : > $M/open_all
  for g in $(tgroups); do for n in $(tchunks $g); do cat $TD/s1/$g/$n.open >> $M/open_all || return 1; done; done
  no=$(wc -l < $M/open_all | tr -d ' ')
  if [ $no -eq 0 ]; then rm -rf $TD/mitm; mv $M $TD/mitm; tnote "T1Cprep: 0 open step-1 cores, no mitm unit"; return 0; fi
  split -l $MF -d -a 1 $M/open_all $M/mf_
  for f in $M/mf_?; do m=$(basename $f); nb=$(nice -n $(qnice) ./bin/mitm_tail plan $f $KL $LIMW 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$nb" ] || return 1; echo $nb > $M/plan_$m; done
  rm -rf $TD/mitm; mv $M $TD/mitm
  tnote "T1Cprep: $no open step-1 cores (all groups) in $(ls $TD/mitm/mf_? | wc -l | tr -d ' ') files, blocks $(cat $TD/mitm/plan_* | tr '\n' ' ')"; return 0; }
t_C(){ r=${1#T1C_}; m=${r%_*}; c=$((10#${r##*_})); f=$TD/mitm/$m; nb=$(cat $TD/mitm/plan_$m); b=$((c*8)); e=$((b+8)); [ $e -gt $nb ] && e=$nb
  D=$TD/mitm/out_$m; mkdir -p $D; o=$D/call_$b.out
  # checkpoint per block (2026-12-24): one mitm_tail call per block, k<k>.out kept only after FULL 0 and one BLOCK line; finished blocks are skipped
  k=$b; while [ $k -lt $e ]; do kk=$(printf %03d $k)
    if ! { [ -s $D/k$kk.out ] && grep -q 'FULL 0' $D/k$kk.out && [ "$(grep -c '^BLOCK' $D/k$kk.out)" = 1 ]; }; then rm -f $D/k$kk.out.part
      /usr/bin/time -l nice -n $(qnice) ./bin/mitm_tail run $f $KL $LIMW 0 1 $k $((k+1)) > $D/k$kk.out.part 2> $D/k$kk.err < /dev/null || return 1
      grep -q 'FULL 0' $D/k$kk.out.part || { echo "mitm FULL $m $k"; return 1; }
      [ "$(grep -c '^BLOCK' $D/k$kk.out.part)" = 1 ] || { echo "mitm blocks $m $k"; return 1; }; mv $D/k$kk.out.part $D/k$kk.out; fi
    k=$((k+1)); done
  rm -f $o.part; k=$b; while [ $k -lt $e ]; do cat $D/k$(printf %03d $k).out >> $o.part; k=$((k+1)); done
  [ "$(grep -c '^BLOCK' $o.part)" = $((e-b)) ] || { echo "mitm blocks $m $b"; return 1; }; mv $o.part $o; return 0; }
t_M(){ d=$1; n=$2; t_A $d $n || return 1; o=$d/$n.wheel; rm -f $o $o.part
  u0=$(head -1 $d/c_$n | tr -d '[] ' | awk -F, '{print $NF}')   # u = the largest prime of the core (u > 3e6 > max W); u ascending in the file
  L=$(TG /dev/null "u = $u0; if(u <= $TS/2, error(u)); print(ceil(u * $TS / (2*u - $TS)) + 1); quit;" | head -1); [ -n "$L" ] || return 1
  if [ ! -s $d/$n.open ]; then echo "no open cores L $L" > $o.part; else
  nice -n $(qnice) ./bin/wheel run $d/$n.open $L 1 > $o.part 2>&1 < /dev/null || return 1
  grep -q 'survivors 0 ' $o.part || { echo "middle wheel survivors $d $n"; return 1; }; echo "LIM $L u0 $u0" >> $o.part; fi; mv $o.part $o; return 0; }

t_band(){ K=$1; G=$2; nb=$(nbper $K); D=$TD/band/F$K; mkdir -p $D; o0=$((G*nb)); o1=$((o0+nb)); [ $o1 -gt 64 ] && o1=64; OFF=$o0
  while [ $OFF -lt $o1 ]; do f=$D/o_$OFF
    if [ -s $f.in ] && [ -s $f.res ] && grep -q '^RESULT' $f.res && grep -q '^EXACT .* hits 0 surv 0$' $f.ex 2>/dev/null; then OFF=$((OFF+1)); continue; fi   # offset already checked (checkpoint)
    rm -f $f.in.part $f.res.part $f.ex.part
    ( cd $TD && TG mkband.gp "K=$K; TS=6*10^6; STRIDE=64; OFF=$OFF; MAXP=0; PLANT=0; OUT=\"band/F$K/o_$OFF.in.part\";" > /dev/null )
    [ "$(wc -l < $f.in.part | tr -d ' ')" = 7 ] || { echo "input $K $OFF"; return 1; }
    nice -n $(qnice) $TBS < $f.in.part > $f.res.part 2> $f.err || return 1
    grep -q '^RESULT' $f.res.part || { echo "no RESULT $K $OFF"; return 1; }
    grep -q '^FILTER .* tcls' $f.res.part || return 1; grep -q '^STAGEB mode [12]' $f.err && { echo "PREDROP on"; return 1; }
    TG $TD/exact.gp "IN=\"$f.in.part\"; RES=\"$f.res.part\";" > $f.ex.part; grep -q '^EXACT .* hits 0 surv 0$' $f.ex.part || { echo "band hit/surv $K $OFF"; return 1; }
    mv $f.in.part $f.in; mv $f.res.part $f.res; mv $f.ex.part $f.ex; OFF=$((OFF+1)); done; return 0; }
t_edge(){ K=$1; D=$TD/band/F$K; mkdir -p $D; f=$D/edge; rm -f $f.*.part
  ( cd $TD && TG mkband.gp "K=$K; TS=6*10^6; STRIDE=64; OFF=0; MAXP=0; PLANT=0; OUT=\"band/F$K/edge.in0.part\";" > /dev/null )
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
t_fin(){ date > $TD/DONE; tnote "tails DONE: step 1, middle, band, edge, near-critical, subcritical all passed"; return 0; }

if ! declare -F unit_list > /dev/null; then
  unit_list(){ tails_unit_list; }; unit_ready(){ tails_unit_ready "$@"; }; unit_run(){ tails_unit_run "$@"; }
  unit_clean(){ tails_unit_clean "$@"; }; unit_class(){ tails_unit_class "$@"; }; unit_classmax(){ tails_unit_classmax "$@"; }
  all_done(){ for u in $(unit_list); do [ -e $Q/done/$u ] || return 1; done; return 0; }
fi
