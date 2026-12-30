#!/bin/bash
# gates_srccap.sh SCRATCH MINIDIR : source-count sizing of the G2 passes (tails T1Cprep) and of generic Cprep, on a COPY of a finished mini folder (MINIDIR = .../branch191t of a gates.sh run; needs tails/s1/F1/*.open and generic/open_all.txt).  nice 10, 1 core.
S=$1; M0=$2; R=$(cd "$(dirname "$0")" && pwd); [ -z "$(ls -A $S 2>/dev/null)" ] || { echo "scratch must be fresh"; exit 2; }; mkdir -p $S; P=0; F=0
ok(){ if [ "$1" = 0 ]; then echo "PASS $2"; P=$((P+1)); else echo "FAIL $2"; F=$((F+1)); fi; }
M=$S/branch191t; cp -R $M0 $M; cp $R/qunits.sh $R/tails/tails_units.sh $R/build.sh $M/ 2>/dev/null; cp $R/tails/tails_units.sh $M/tails/; cd $M; rm -rf tails/mitm q/done/T1Cprep
export H_OVERRIDE=191 CHK=5000 NB_SYNJ=4 LCUT=1000000000 GEN_MF=1000 TEST_LIVE=1 TAILS_GRP=5 TAILS_BPU=4 TEST_SMALL=1 TAILS_CH=2000 NICE=10
setup(){ export Q=$M/q ROOT=$M; . ./hconf.sh >/dev/null 2>&1; export BRANCH_H CORE_N; . ./qunits.sh >/dev/null 2>&1; }
cprep(){ ( export TAILS_MF=$1 SRC_CAP=${2:-838860}; setup; tails_unit_run T1Cprep ) ; }
tn=$(cat tails/s1/F1/*.open | wc -l | tr -d ' ')
echo "== tails: $tn open cores, LIM 1e9 (about 155 sources/core: a pass is limited by SOURCES, not by GRP=5 files) =="
cprep 3000 > $S/a.out 2>&1; rc=$?; ok $rc "T1Cprep with TAILS_MF=3000 GRP=5 ok (exit $rc): $(grep -c . tails/mitm/passes.log) pass(es)"
awk '{ if ($8+0 > 838860) x++ } END{exit x>0}' tails/mitm/passes.log; ok $? "every pass plan-sources <= cap 838860 (80% of 2^20): $(awk '{print $8}' tails/mitm/passes.log | tr '\n' ' ')"
awk '{ if ($6+0 != $8+0) x++ } END{exit x>0}' tails/mitm/passes.log; ok $? "single-file source sums == plan sources of the pass (additive)"
np=$(ls tails/mitm/plan_p* | wc -l | tr -d ' '); [ "$np" -gt 1 ] && [ "$(cat tails/mitm/files_p?? | tr ',' '\n' | wc -l | tr -d ' ')" = "$(ls tails/mitm/mf_* | wc -l | tr -d ' ')" ]; ok $? "$np passes (more than 1: the cap, not GRP, split them), every file in exactly one pass"
cp -R tails/mitm $S/mitm1; cprep 3000 > $S/a2.out 2>&1; diff -r $S/mitm1 tails/mitm > /dev/null; ok $? "idempotent: second T1Cprep gives identical files_*, plan_*, passes.log"
cprep 6000 > $S/b.out 2>&1; rc=$?; ok $([ $rc != 0 ] && grep -q "sources > cap\|FAILED" $S/b.out && echo 0 || echo 1) "TAILS_MF=6000: one file above the cap -> loud failure: $(grep -m1 -o 'file [^ ]* has [0-9]* sources > cap [0-9]*\|MAXSRC[^.]*' $S/b.out | head -1)"
echo "== generic Cprep =="
cp -R generic $S/generic.bak; ( setup; GEN_MF=1000 run_Cprep ) > $S/g1.out 2>&1; ok $? "generic Cprep ok at the default cap: $(tail -1 $S/g1.out | cut -c1-90)"
( setup; GEN_MF=1000 SRC_CAP=50000 run_Cprep ) > $S/g2.out 2>&1; rc=$?; ok $([ $rc != 0 ] && grep -q "sources > cap" $S/g2.out && echo 0 || echo 1) "generic Cprep with SRC_CAP=50000: file above the cap -> loud failure: $(grep -m1 'sources > cap' $S/g2.out | cut -c1-110)"
echo "SUMMARY PASS $P FAIL $F"
