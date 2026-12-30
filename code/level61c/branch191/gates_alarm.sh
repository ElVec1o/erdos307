#!/bin/bash
# gates_alarm.sh SCRATCH : ALARM / worker-exit / pause test of the queue on a generic-only mini (TAILS_OFF=1: no band units that run for 20 min).  After ALARM a worker finishes its CURRENT unit, then exits; this waits for that (<= 40 min) and reports the time.
R=$(cd "$(dirname "$0")" && pwd); S=$1; [ -z "$(ls -A $S 2>/dev/null)" ] || { echo "scratch $S must be fresh and empty (GP programs append: a reused scratch doubled the counts of the first run)"; exit 2; }; mkdir -p $S; cd $R; export BRANCH_H=191 CORE_N=60; NI="nice -n 10"; P=0; F=0
ok(){ if [ "$1" = 0 ]; then echo "PASS $2"; P=$((P+1)); else echo "FAIL $2"; F=$((F+1)); fi; }
P=0; F=0; NI="nice -n 10"; export BRANCH_H=191 CORE_N=60
head -3000 stage0/near.txt.sup > $S/s3k.txt; head -300 stage0/near.txt.sup > $S/s300.txt; zstd -dc ../branch181/stage0/near.txt.sup.zst 2>/dev/null | head -300 > $S/c181.txt
M=$S/mini/branch191t; rm -rf $S/mini; mkdir -p $M/tails $M/bin $M/stage0 $M/q; ln -s $R/../branch167 $S/mini/branch167
cp H.conf hconf.sh derive.gp qctl.sh qunits.sh qworker.sh guard_rss.sh build.sh rs.gp rs_run.gp wit_deep.gp g1.gp g1_verify.gp $M/; (cd tails && tar cf - --exclude w --exclude live.txt --exclude bandplan.txt --exclude tstar_table.txt .) | (cd $M/tails && tar xf -); cp mitm_g2h1.rs common.rs gates_g2h1.sh $M/; for b in $(ls bin); do ln -s $R/bin/$b $M/bin/$b; done
rm $M/bin/mitm_g2h1; printf '#!/bin/bash\n[ -e %s/q/done/Tgate ] && [ -e %s/FAULT_ONCE ] && { rm -f %s/FAULT_ONCE; echo injected one-shot fault >&2; exit 1; }\nexec %s/bin/mitm_g2h1 "$@"\n' $M $S/mini $S/mini $R > $M/bin/mitm_g2h1; chmod +x $M/bin/mitm_g2h1
rm $M/bin/synj2; printf '#!/bin/bash\n[ -e %s/FAULT ] && { echo injected fault >&2; exit 1; }\nexec %s/bin/synj2 "$@"\n' $S/mini $R > $M/bin/synj2; chmod +x $M/bin/synj2
head -20000 stage0/near.txt.sup > $M/stage0/near.txt.sup; cp stage0/near.txt $M/stage0/; echo "H=191 CORE_N=60 CANDB=6400 NSUP=20000 NNEAR=244 TRUNC=217 SUPMD5=$(md5 -q $M/stage0/near.txt.sup)" > $M/stage0/COUNT
cd $M; export H_OVERRIDE=191 CHK=5000 NB_SYNJ=4 LCUT=1000000000 GEN_MF=1000 CGATE_MIN=20 TEST_MAXBLK=3 BPU=2 TEST_LIVE=1 TAILS_OFF=1 TAILS_GRP=3 TAILS_MF=5000 TAILS_BPU=2 TAILS_CH=2000 TGATE_N=300 G1X=3000000 TEST_SMALL=1
echo 10 > q/NICE; echo 1 > q/CLASSMAX_band; echo 2 > q/CLASSMAX_mitm; echo 2 > q/THREADS_mitm; touch $S/mini/FAULT
./qctl.sh start 2 > $S/q1.out 2>&1; for i in $(seq 1 1500); do [ -e q/ALARM ] && break; sleep 5; done
grep -q "unit Bs_" q/ALARM 2>/dev/null && [ "$(cat q/retry/Bs_* 2>/dev/null | sort -n | tail -1)" = 3 ]; ok $? "injected failure: unit retried (try 1,2) then ALARM after 3 failures: $(head -c 100 q/ALARM 2>/dev/null) retry-count $(cat q/retry/Bs_00 2>/dev/null)"
t0=$(date +%s); nw=1; for i in $(seq 1 1200); do nw=0; for w in q/workers/[0-9]*; do [ -f "$w" ] && kill -0 $(basename $w) 2>/dev/null && nw=$((nw+1)); done; [ $nw = 0 ] && break; sleep 2; done   # a worker finishes the unit it runs, then exits at the top of its loop (ALARM): wait for the live pids (up to 10 min), not a fixed 20 s
[ $nw = 0 ]; ok $? "after ALARM every worker exited (live workers $nw after $(( $(date +%s)-t0 )) s; supervisor alive: $(kill -0 $(cat q/sup.pid 2>/dev/null) 2>/dev/null && echo yes || echo no))"
echo "claims at ALARM time: $(ls q/claim | tr "\n" " ")"
rm -f $S/mini/FAULT; ./qctl.sh clear-alarm > /dev/null; ./qctl.sh start 2 > $S/q2.out 2>&1
for i in $(seq 1 240); do ls q/claim 2>/dev/null | grep -q '^C_' && break; [ -e q/done/Cprep ] && ls q/claim | grep -q . && break; sleep 3; done
./qctl.sh pause > /dev/null; for i in $(seq 1 360); do [ "$(ls q/claim 2>/dev/null | wc -l | tr -d " ")" = 0 ] && break; sleep 5; done; n1=$(ls q/done | wc -l); sleep 45; n2=$(ls q/done | wc -l); c=$(ls q/claim | wc -l | tr -d " "); [ "$n1" = "$n2" ] && [ "$c" = 0 ] && [ ! -e q/done/Tfin ]; ok $? "pause: running units drained, none new start (done $n1 -> $n2 over 45 s, claims $c, queue not finished)"
./qctl.sh kill > /dev/null; echo "SUMMARY PASS $P FAIL $F"
