#!/bin/bash
# Read-only completeness check of the branch h = 173 (Proposition prop:l61n173): re-reads the logs and result files and
# recounts the numbers quoted in COVERAGE.md and in the paper.  Prints COMPLETE, or the list of problems.
# It does NOT re-run the wheel, the meet-in-the-middle, the band scan or the sieves; it checks that each finished and
# that the counts agree.  The large data files must be present (see README.md, section "Data").
# Bash and standard tools only (no PARI needed): gzip, awk, grep, md5.
cd "$(dirname "$0")"; bad=0; p(){ echo "PROBLEM: $*"; bad=1; }
n(){ echo $(($(cat "$@" 2>/dev/null | wc -l))); }
need(){ [ -e "$1" ] || { p "missing file $1"; return 1; }; return 0; }

# 1. The generic list: the cores with S(M) > 2 and all primes <= 6400 (paper step (i); three enumerations agree).
if need generic/generic_cores_sorted.txt.gz; then
  m=$(gzip -dc generic/generic_cores_sorted.txt.gz | md5 -q 2>/dev/null || gzip -dc generic/generic_cores_sorted.txt.gz | md5sum | cut -d' ' -f1)
  [ "$m" = 3ddb7e5e6d8d4e8a689abdfa2742443b ] || p "generic sorted list md5 $m"
  c=$(gzip -dc generic/generic_cores_sorted.txt.gz | wc -l | tr -d ' ')
  [ "$c" = 2327599 ] || p "generic sorted list has $c lines, not 2327599"
fi
# the cores run through the wheel (y <= 2e12) and the meet-in-the-middle (y > 2e12)
grep -q 'stage B done: 32 wheel groups, survivors 0' generic/log.txt || p "generic/log.txt: stage B"
grep -q 'stage C files: .*318357 total' generic/log.txt || p "generic/log.txt: stage C files (318357 open cores)"
grep -q 'stage C done: all generic mitm blocks, FULL 0' generic/log.txt || p "generic/log.txt: stage C done"

# 2. The cores W u {u}, W in {W2, W3}, u <= 3e7: the survivors of the u-sieve and their run.
[ "$(n full/all_cores.txt)" = 574824 ] || p "full/all_cores.txt has $(n full/all_cores.txt) lines, not 574824"
grep -q 'stage B done: all wheel groups, survivors 0' full/log.txt || p "full/log.txt: stage B"
grep -q 'stage C files: .*459916 total' full/log.txt || p "full/log.txt: stage C files (459916 open cores)"
grep -q 'stage C done: all mitm blocks, FULL 0 everywhere' full/log.txt || p "full/log.txt: stage C done"
[ "$(n sieve/surv_W2_T1e8.txt)" = 891884 ] || p "sieve W2 survivors $(n sieve/surv_W2_T1e8.txt) != 891884"
[ "$(n sieve/surv_W3_T1e8.txt)" = 891421 ] || p "sieve W3 survivors $(n sieve/surv_W3_T1e8.txt) != 891421"

# 3. Second routes (final/): witness kills, u-sieve, subcritical and generic counts.
if need final/wit2/SUMMARY; then
  head -1 final/wit2/SUMMARY | grep -q 'chunks 39 cores 2327599 first killed 1939154 first surv 388445 .* alive 388445 notconfirmed 0 extra 0 subseq-fail 0 log-mismatch 0' \
    || p "final/wit2/SUMMARY: second witness route does not confirm the first"
fi
if need final/usieve2.out; then
  grep -q '^W2 .*survivors 891884 file lines 891884 file consumed true differences 0 .*survivors 287493 killed 641554 directly verified 641554 bad 0' final/usieve2.out || p "usieve2.out W2"
  grep -q '^W3 .*survivors 891421 file lines 891421 file consumed true differences 0 .*survivors 287331 killed 641716 directly verified 641716 bad 0' final/usieve2.out || p "usieve2.out W3"
fi
if need final/subcrit.out; then
  grep -q '\[949989, 2239906, 2308265, 2321391, 2327599\]' final/subcrit.out || p "subcrit.out: generic counts"
  grep -q 'ambiguous 0 ; subcritical (2 - 1e-8 < S < 2) : 77' final/subcrit.out || p "subcrit.out: 77 subcritical cores"
  [ "$(grep -c '^BIGW' final/subcrit.out)" = 10 ] || p "subcrit.out: BIGW lines != 10"
fi

# 4. The nearly critical and gap sets, and the subcritical cores.
[ "$(n nc/cores_nc.txt)" = 1641 ] || p "nc cores $(n nc/cores_nc.txt) != 1641"
[ "$(n gap/gap2_cores.txt)" = 398 ] || p "gap cores $(n gap/gap2_cores.txt) != 398"
[ "$(n gap/gap1_core.txt)" = 1 ] || p "gap1 core count"
[ "$(n sub/subcritical_71.txt)" = 71 ] || p "subcritical cores $(n sub/subcritical_71.txt) != 71"
grep -q '^NC DONE' nc/log.txt || p "nc/log.txt: NC DONE"
grep -q '^GAP DONE' gap/log.txt || p "gap/log.txt: GAP DONE"
grep -q 'DONE L 2000000000000 cores 1641 .* survivors 0 ' nc/wheel.log || p "nc/wheel.log DONE line"

# 5. The band scan (both tails above 3e7) and its exact recheck.
grep -q 'band scan done: *128 of 128 jobs; 479159 NOFLOAT' band/log.txt || p "band/log.txt: 128 jobs, 479159 dumps"
if need band/exact_check.txt; then
  grep -q '^ALLDONE' band/exact_check.txt || p "band/exact_check.txt: ALLDONE"
  t=$(awk '$1=="DONE"{f++; o+=$4; a+=$6; b+=$8; h+=$10; s+=$12} END{print f","o","a","b","h","s}' band/exact_check.txt)
  [ "$t" = "128,449375,15560,14224,0,0" ] || p "band/exact_check.txt totals (files,opp,sameA,sameB,hits,surv) = $t"
fi
nres=$(ls band/out2/*.res 2>/dev/null | wc -l | tr -d ' '); [ "$nres" = 128 ] || p "band/out2 has $nres result files, not 128"

# 6. Certificates of the root search: the 45 chunks (963,269 cores) re-read by rs_verify.gp.
if need gates/vres_rest.txt; then
  v=$(grep -c VERIFIED gates/vres_rest.txt); [ "$v" = 40 ] || p "gates/vres_rest.txt: $v chunks VERIFIED, not 40"
  grep -q '^ALLDONE' gates/vres_rest.txt || p "gates/vres_rest.txt: ALLDONE"
fi
grep -q 'full/05, full/02, generic/00, 19, 38 (0 problems)' STATE.md || p "STATE.md: the five earlier rs_verify chunks"

[ $bad = 0 ] && echo COMPLETE || echo "INCOMPLETE ($bad)"
exit $bad
