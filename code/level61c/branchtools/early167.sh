#!/bin/bash
# early.sh : stages 1-6 of the branch "every prime < H in U, H not in U", |U| = 61 (H, PH in branch.conf).
# (h = 167: the early.sh of ../branch163 with: stage 4 in parts of at most 60,000 cores instead of two halves, two at a
# time; a 3.2 GB PARI stack for bg_chk.gp and 2 GB for chkh.gp; the list of the survivors of wit is gzipped once stage 3
# has used it.  Two threads in stages 3-4, one elsewhere.)
# One thread, nice 19.  Each stage is skipped when its output exists; rerun to resume.  Stops at the first problem.
#  1 nearh (cores with S > 2 -> near_cores.txt.sup; subcritical cores with 2 - 1e-8 < S < 2 -> near_cores.txt)
#    and wit (second enumeration; Jacobi and witnesses <= 10^4): the two counts must agree
#  2 wheel on the near cores up to their tail bound (wheel_fast and wheel.rs: same lines, no survivor)
#  3 wit_deep.gp (witnesses < 10^6) on all cores and, separately, on the survivors of wit: same list
#  4 bgh.gp (batch-gcd witnesses in (10^6, 10^9]), certificates re-checked by bg_chk.gp
#  5 rs_run.gp (root search, SECS = 0), certificates re-checked by rs_verify.gp;  open cores -> cores.txt
#  6 mitm plan -> mitm.conf;  mitm test (both binaries), vt / win / chkh.gp
cd "$(dirname "$0")"; . ./branch.conf; export BRANCH_H=$H
die(){ echo "PROBLEM: $*"; exit 1; }
G(){ ( echo "$2"; cat "$1" ) | nice -n 19 gp -q -s ${GS:-400000000} 2>&1; }
mkdir -p validation logs rs bg
if [ ! -e validation/near.log ]; then
  nice -n 19 ./nearh $H near_cores.txt > validation/near.part 2>&1 || die nearh
  mv validation/near.part validation/near.log
fi
NSUP=$(($(wc -l < near_cores.txt.sup))); NNEAR=$(($(wc -l < near_cores.txt)))
grep -q "cores with S > 2 (certified): $NSUP   ambiguous: 0 " validation/near.log || die "near.log count / ambiguous"
grep -q 'no 59-set within 1e-7 of 2: true' validation/near.log || die "59-set"
if [ ! -e validation/wit.log ]; then
  nice -n 19 ./wit $H $H 10000 10000000 $H validation/wit$H > validation/wit.part 2>&1 || die wit
  mv validation/wit.part validation/wit.log
  G wit_check.gp "FILE=\"validation/wit${H}_sample.txt\"; BB=10000;" > validation/wit_check.log
fi
if [ $NSUP -gt 0 ]; then
  set -- $(awk -v h=$H '$1=="h="&&$2==h{print $3,$7,$8}' validation/wit.log)
  [ "$1" = "$NSUP" ] || die "wit count $1 != nearh count $NSUP"; [ "$3" = 0 ] || die "two-tail 59-sets $3"
  NWS=$2
  grep -q 'mismatches: 0' validation/wit_check.log || die wit_check
else
  grep -q "^  total  *0  *0 " validation/wit.log || die "wit count != 0"; NWS=0
fi
grep -q 'ambiguous=0 ' validation/wit.log || die "wit ambiguous"
echo "stage 1: cores with S > 2: $NSUP (two programs); near cores: $NNEAR; survivors of wit (B = 10^4): $NWS"
if [ $NNEAR -gt 0 ] && [ ! -e validation/wheel_near.log ]; then
  ym=$(sed -n 's/^largest tail bound over these cores: //p' validation/near.log); L=$((ym + ym/50 + 1000))
  nice -n 19 ./wheel_fast run near_cores.txt $L 1 > validation/wheel_near_fast.log 2>&1 || die "wheel_fast near"
  nice -n 19 ./wheel run near_cores.txt $L 1 > validation/wheel_near_old.log 2>&1 || die "wheel near"
  a=$(grep -E '^(GROUP|DONE|SURV)' validation/wheel_near_fast.log | sed 's/ elapsed.*//'); b=$(grep -E '^(GROUP|DONE|SURV)' validation/wheel_near_old.log | sed 's/ elapsed.*//')
  [ "$a" = "$b" ] || die "near wheel: wheel_fast and wheel differ"
  grep -q "^DONE L $L cores $NNEAR .* survivors 0 " validation/wheel_near_fast.log || die "near wheel DONE line"
  { echo "tail bound $ym, wheel to $L, wheel_fast = wheel.rs on every GROUP / DONE line:"; grep '^DONE' validation/wheel_near_fast.log; } > validation/wheel_near.log
fi
[ $NNEAR -gt 0 ] && echo "stage 2: $(tail -1 validation/wheel_near.log)"
# --- stages 3 and 4 as changed for h = 163 and again for h = 167 (163: 892,890 cores, one readvec of the whole file overflows the 400 MB PARI
# stack).  Stage 3: wit_deep.gp is run on chunks of 50,000 lines (same script, survivors appended in the same order);
# the two routes run side by side (two threads); the per-chunk lines are kept in validation/wit_deep_chunks_?.log and
# the line "GP deep: ..." of wit_deep.log is their SUM (written by awk, not by GP).  Stage 4: bgh.gp on the two halves
# of the list (cut at a multiple of 3000, so the batches are those of a single run), side by side; logs/bg.log holds
# both logs and a summed DONE line; bg_chk.gp (stack 1.5 GB) checks the certificates and the partition as before.
# h = 167: stage 4 on consecutive parts of 60,000 lines (a multiple of 3000: same batches as a single run), parts of
# even / odd index in two threads; outputs concatenated in the order of the list; bg_chk.gp with a 3.2 GB stack.
deep(){ # deep FILE OUT TAG
  local c; rm -rf wd_$3; mkdir wd_$3; split -a 3 -d -l 50000 "$1" wd_$3/c_ || return 1
  : > validation/wit_deep_chunks_$3.part
  for c in wd_$3/c_???; do G wit_deep.gp "FILE=\"$c\"; OUT=\"$2\"; LIM=10^6;" | grep -v progress >> validation/wit_deep_chunks_$3.part; done
  [ $(grep -c '^GP deep' validation/wit_deep_chunks_$3.part) = $(ls wd_$3 | wc -l) ] && ! grep -qv '^GP deep' validation/wit_deep_chunks_$3.part || return 1
  rm -rf wd_$3; mv validation/wit_deep_chunks_$3.part validation/wit_deep_chunks_$3.log
}
dsum(){ awk '{n+=$5; j+=$8+0; f+=$14+0; c+=$17; s+=$19; if($23+0>m)m=$23+0} END{printf "GP deep: cores in %d  killed: Jacobi %d, prime factor < 1000000 : %d, cofactor Jacobi %d  survivors %d  largest witness used %d\n",n,j,f,c,s,m}' "$1"; }
if [ ! -e wit_deep_survivors.txt ]; then
  rm -f wds.part wdsB.part validation/wit_deep_chunks_?.log; touch wds.part wdsB.part
  deep near_cores.txt.sup wds.part A & pa=$!
  deep "validation/wit${H}_survivors.txt" wdsB.part B & pb=$!
  wait $pa || die "wit_deep route A"; wait $pb || die "wit_deep route B"
  { dsum validation/wit_deep_chunks_A.log; dsum validation/wit_deep_chunks_B.log; } > validation/wit_deep.part
  [ "$(awk 'NR==1{print $5}' validation/wit_deep.part)" = "$NSUP" ] && [ "$(awk 'NR==2{print $5}' validation/wit_deep.part)" = "$NWS" ] || die "wit_deep: chunk sums"
  [ "$(awk 'NR==1{print $19}' validation/wit_deep.part)" = "$(($(wc -l < wds.part)))" ] || die "wit_deep: survivors count"
  a=$(sort wds.part | shasum -a 256); b=$(sort wdsB.part | shasum -a 256)
  [ "$a" = "$b" ] || die "deep survivors: the two routes differ"
  echo "sorted survivor list, both routes: $a" >> validation/wit_deep.part
  echo "(the two lines above are sums over the chunks of 50,000 cores: validation/wit_deep_chunks_A.log, _B.log)" >> validation/wit_deep.part
  rm wdsB.part; mv validation/wit_deep.part validation/wit_deep.log; mv wds.part wit_deep_survivors.txt
  gzip -f "validation/wit${H}_survivors.txt"
fi
ND=$(($(wc -l < wit_deep_survivors.txt)))
echo "stage 3: $(head -1 validation/wit_deep.log)"
if [ ! -e bg_survivors.txt ]; then
  rm -f bg/cert_??.part bg/open_??.part bg/in_??; rm -f logs/bg_??.part
  split -a 2 -d -l 60000 wit_deep_survivors.txt bg/in_ || die "split bg"
  bgl(){ local f k; for f in bg/in_??; do k=${f#bg/in_}; [ $((10#$k % 2)) = $1 ] || continue
      G bgh.gp "FILE=\"$f\"; CERT=\"bg/cert_$k.part\"; OPEN=\"bg/open_$k.part\"; LIMMAX=10^9;" > logs/bg_$k.part; done; }
  bgl 0 & pb0=$!; bgl 1 & pb1=$!; wait $pb0; wait $pb1
  : > bg/cert.part; : > bg/open.part; echo "parts of 60000 lines (bg/in_00, in_01, ...; the last one shorter):" > logs/bg.part
  for f in bg/in_??; do k=${f#bg/in_}; touch bg/cert_$k.part bg/open_$k.part
    grep -q "^DONE cores $(($(wc -l < $f))) " logs/bg_$k.part || die "bgh.gp part $k"
    cat bg/cert_$k.part >> bg/cert.part; cat bg/open_$k.part >> bg/open.part; cat logs/bg_$k.part >> logs/bg.part; done
  awk '/^DONE/{n+=$3; k+=$5; o+=$7; t+=$(NF)+0} END{printf "DONE cores %d killed %d open %d LIMMAX 1000000000 time %ds (sum of the parts)\n",n,k,o,t}' logs/bg.part > logs/bg.sum; cat logs/bg.sum >> logs/bg.part; rm logs/bg.sum
  grep -q "^DONE cores $ND " logs/bg.part || die "bgh.gp"
  rm -f bg/cert_??.part bg/open_??.part bg/in_?? logs/bg_??.part
  mv bg/cert.part bg/cert.txt; mv logs/bg.part logs/bg.log; mv bg/open.part bg_survivors.txt
fi
if [ ! -e validation/bg_chk.log ]; then
  ( echo 'FILE="wit_deep_survivors.txt"; CERT="bg/cert.txt"; OPEN="bg_survivors.txt";'; cat bg_chk.gp ) | nice -n 19 gp -q -s 3200000000 > validation/bg_chk.log 2>&1
fi
grep -q 'BG VERIFIED' validation/bg_chk.log || die "bg_chk"
NB=$(($(wc -l < bg_survivors.txt))); [ $((NB + $(wc -l < bg/cert.txt))) = $ND ] || die "bg counts"
echo "stage 4: $(grep '^DONE' logs/bg.log) | $(tail -1 validation/bg_chk.log)"
if [ ! -e cores.txt ]; then
  . ./rs.conf
  if [ $NB -gt 0 ]; then
    [ -e rs/chunk_000.txt ] || { split -a 3 -d -l 2000 bg_survivors.txt rs/chunk_ || die split; for c in rs/chunk_???; do mv "$c" "$c.txt"; done; }
    for c in rs/chunk_???.txt; do
      k=${c#rs/chunk_}; k=${k%.txt}; f=logs/rs_$k.log
      grep -q '^DONE' $f 2>/dev/null && continue
      rm -f rs/cert_$k.part rs/open_$k.part; : > rs/cert_$k.part; : > rs/open_$k.part
      G rs_run.gp "FILE=\"$c\"; SECS=$SECS; CERT=\"rs/cert_$k.part\"; OPEN=\"rs/open_$k.part\";" > $f.part
      grep -q '^DONE' $f.part || die "root search $f.part"
      mv rs/cert_$k.part rs/cert_$k.txt; mv rs/open_$k.part rs/open_$k.txt; mv $f.part $f
    done
    cat rs/open_???.txt > cores.part
    n1=$(($(cat rs/cert_???.txt | wc -l))); n2=$(($(wc -l < cores.part)))
    [ $((n1+n2)) = $NB ] || die "ROOT SEARCH COUNT MISMATCH $n1 + $n2 != $NB"
  else : > cores.part; fi
  mv cores.part cores.txt
fi
cat logs/rs_???.log 2>/dev/null | grep -q '^HIT' && echo "ROOT SEARCH HIT LINES PRESENT (cores kept open; examine logs/rs_*.log)"
NC=$(($(wc -l < cores.txt)))
if [ $NB -gt 0 ] && [ ! -e validation/verify_rs.log ]; then ./verify_rs.sh > validation/verify_rs.part 2>&1; mv validation/verify_rs.part validation/verify_rs.log; fi
[ $NB -gt 0 ] && { tail -1 validation/verify_rs.log | grep -q '^RS VERIFIED' || die "verify_rs"; }
echo "stage 5: root search on $NB: closed $((NB-NC)) open $NC $([ $NB -gt 0 ] && tail -1 validation/verify_rs.log)"
if [ ! -e mitm.conf ]; then
  echo "# TAG KL EXCL NBLOCKS   (from mitm_fast plan cores.txt KL 2000000000000 EXCL, validation/mitm_plan.log)" > mitm.part
  : > validation/mitm_plan.log; kl=39; excl=0; cov=0
  while [ $cov -lt $NC ]; do
    [ $kl -ge 30 ] || die "mitm plan: passes down to KL 30 cover $cov of $NC cores"
    out=$(nice -n 19 ./mitm_fast plan cores.txt $kl 2000000000000 $excl 2>&1 | grep '^cores in file'); echo "$out" >> validation/mitm_plan.log
    sel=$(echo "$out" | sed -n 's/.* excl [0-9]*) \([0-9]*\)  sources.*/\1/p'); nb=$(echo "$out" | sed -n 's/.*  blocks \([0-9]*\)  band_lo.*/\1/p')
    if [ -n "$sel" ] && [ "$sel" -gt 0 ]; then
      [ -n "$nb" ] || die "mitm plan output"
      [ $excl = 0 ] && tag=main || tag=exc$kl
      echo "$tag $kl $excl $nb" >> mitm.part; cov=$((cov+sel)); excl=$kl
    fi
    kl=$((kl-1))
  done
  [ $cov = $NC ] || die "mitm plan covers $cov != $NC"
  mv mitm.part mitm.conf
fi
if [ ! -e validation/chk.log ]; then
  nice -n 19 ./mitm test > validation/mitm_test_old.log 2>&1 || die "mitm test"
  nice -n 19 ./mitm_fast test > validation/mitm_test.log 2>&1 || die "mitm_fast test"
  grep -q 'PASS' validation/mitm_test.log || die "mitm_fast test: no PASS"; grep -q 'FAIL' validation/mitm_test.log validation/mitm_test_old.log && die "mitm test FAIL"
  a=$(grep '^BLOCK' validation/mitm_test.log | sed 's/ tq.*//' | shasum -a 256); b=$(grep '^BLOCK' validation/mitm_test_old.log | sed 's/ tq.*//' | shasum -a 256)
  [ "$a" = "$b" ] || die "mitm test: BLOCK lines of mitm and mitm_fast differ"
  if [ $NC -gt 0 ]; then
    kl1=$(awk '$1!~/^#/&&NF==4{print $2; exit}' mitm.conf)
    nice -n 19 ./mitm_fast vt cores.txt $kl1 > validation/vt.out 2> validation/vt.err || die "mitm_fast vt"
    grep '^\[\[' validation/vt.out > vt_lines.txt
    nice -n 19 ./mitm_fast win cores.txt 39 2000000000000 > win.txt 2>/dev/null || die "mitm_fast win"
    nice -n 19 ./mitm win cores.txt 39 2000000000000 2>/dev/null | cmp -s - win.txt || die "win: mitm and mitm_fast differ"
    GS=2000000000 G chkh.gp "FILE=\"cores.txt\"; H=$H; PH=$PH;" > validation/chk.part
    nice -n 19 ./wheel_fast check cores.txt 0 200000000 > validation/wheel_check_core0.log 2>/dev/null || die "wheel_fast check"
    nice -n 19 ./wheel check cores.txt 0 200000000 2>/dev/null | head -1 > validation/wheel_check_core0_old.log
    grep -q 'VT lines [1-9][0-9]* .* mismatches 0$' validation/chk.part || die "chk VT"
    grep -q "WIN cores $NC of $NC not-covering 0 " validation/chk.part || die "chk WIN"
    g=$(sed -n 's/^GPWHEEL y8 \([0-9]*\) cand \([0-9]*\) sum \([0-9]*\) p1 \([0-9]*\) p2 \([0-9]*\)$/\1 \2 \3 \4 \5/p' validation/chk.part)
    r=$(sed -n 's/^check core 0 y8 \([0-9]*\) lim 200000000 : sieve \([0-9]*\) (sum \([0-9]*\)).* equal true  | chain: p1 \([0-9]*\) p2 \([0-9]*\) surv.* counters equal true$/\1 \2 \3 \4 \5/p' validation/wheel_check_core0.log)
    o=$(sed -n 's/^check core 0 y8 \([0-9]*\) lim 200000000 : join \([0-9]*\) (sum \([0-9]*\)).* equal true  | chain: p1 \([0-9]*\) p2 \([0-9]*\) surv.*$/\1 \2 \3 \4 \5/p' validation/wheel_check_core0_old.log)
    [ -n "$g" ] && [ "$g" = "$r" ] && [ "$g" = "$o" ] || die "wheel core 0: GP [$g] wheel_fast [$r] wheel [$o]"
    echo "wheel core 0 to 2e8: GP = wheel_fast = wheel.rs (y8 cand sum p1 p2): $g" >> validation/chk.part
  else echo "no open core: nothing to check" > validation/chk.part; fi
  mv validation/chk.part validation/chk.log
fi
echo "stage 6: mitm passes: $(grep -v '^#' mitm.conf | tr '\n' ';')  mitm test PASS (both binaries, same BLOCK lines); $(cat validation/chk.log | tr '\n' ';' | cut -c1-400)"
echo "EARLY DONE H=$H: S>2 $NSUP, near $NNEAR, after witnesses<1e6 $ND, after batch gcd $NB, open after root search $NC"
