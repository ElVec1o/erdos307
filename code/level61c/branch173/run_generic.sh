#!/bin/bash
# run_generic.sh: the generic finite remainder of h=173: generic/generic_cores.txt = 2,327,599 cores with S>2, candidate primes <= 6400 (nearh h=173, see STATE.md).
#  A (starts at once, 1 process): wit_deep (<1e6) then rs_run per 60k chunk -> generic/rs/NN.open        [no bgh: costs what it saves]
#  B, C wait for the W2/W3 run (full/mitm/times.log ALL DONE): wheel173 (y<=2e12, 32 groups) on the merged open cores, then ../branch167/mitm_fast (tables to 16000, BRANCH_H=173) at KL=39,
#  in 2 files, NT threads, 8 blocks per call; preflight gate: mitm173 vs the 167 binary on open cores with all primes < 3000.
# Alarms (HIT, wheel survivor, FULL>0, gate difference) stop everything: generic/ALARM.txt.  Stop: touch STOP.  Notes in STATE.md.
cd "$(dirname "$0")"; ROOT=$(pwd); export BRANCH_H=173; NT=${NT:-4}; P=${P:-4}; F=generic
note(){ echo "- $(date '+%F %H:%M') generic: $*" >> $ROOT/STATE.md; echo "$(date '+%F %H:%M') $*" >> $F/log.txt; }
alarm(){ echo "$(date) $*" >> $F/ALARM.txt; note "ALARM: $*"; exit 1; }
G(){ ( echo "$2"; cat "$1" ) | nice -n 19 gp -q -s 600000000 2>&1; }
if [ ! -e $F/A.done ]; then note "stage A start (wit_deep + rs_run, 39 chunks)"
  for f in $F/chunks/g_??; do c=${f##*_}; o=$F/rs/$c; [ -e $o.open ] && continue; [ -e STOP ] && exit 0
    rm -f $o.s1.part $o.cert.part $o.open.part; touch $o.s1.part
    G wit_deep.gp "FILE=\"$f\"; OUT=\"$o.s1.part\"; LIM=10^6;" | grep -v progress > $o.wd.log; grep -q 'survivors' $o.wd.log || alarm "wit_deep $c"
    touch $o.cert.part $o.open.part
    G rs_run.gp "FILE=\"$o.s1.part\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open.part\";" > $o.rs.log; grep -q '^DONE' $o.rs.log || alarm "rs_run $c"
    grep -q 'HIT [1-9]' $o.rs.log && alarm "rs HIT chunk $c"
    mv $o.s1.part $o.s1; mv $o.cert.part $o.cert; mv $o.open.part $o.open; done
  cat $F/rs/??.open > $F/open_all.txt; touch $F/A.done
  note "stage A done: open $(wc -l < $F/open_all.txt) of $(wc -l < $F/generic_cores.txt); $(cat $F/rs/??.wd.log | sed -E 's/.*survivors ([0-9]+).*/\1/' | awk '{s+=$1} END{print "after wit_deep " s}')"; fi
until grep -q "ALL DONE" full/mitm/times.log 2>/dev/null; do [ -e STOP ] && exit 0; [ -e full/ALARM.txt ] && exit 1; sleep 60; done
note "W2/W3 run finished; stage B/C start"
if [ ! -e $F/B.done ]; then
  wjob(){ g=$1; f=$F/wheel/w_$g.log; grep -q '^DONE' $f 2>/dev/null && return 0
    nice -n 19 ./wheel173 run $F/open_all.txt 2000000000000 1 $g 99999999 $((g+1)) > $f.part 2>&1 < /dev/null || { echo "wheel $g failed" >> $F/ALARM.txt; return 1; }
    grep -q 'survivors 0 ' $f.part || { echo "wheel $g survivors?" >> $F/ALARM.txt; return 1; }; mv $f.part $f; }
  export -f wjob; export F
  seq 0 31 | xargs -P $P -I{} bash -c 'wjob {}'; [ -e $F/ALARM.txt ] && alarm "stage B"
  touch $F/B.done; note "stage B done: 32 wheel groups, survivors 0"; fi
M=../branch167/mitm_fast
if [ ! -e $F/C.gate ]; then
  awk '{ok=1; n=split($0,a,/[^0-9]+/); for(i=1;i<=n;i++) if (a[i]+0>=3000) ok=0; if(ok) print}' $F/open_all.txt | head -3000 > $F/gate_cores.txt
  [ $(wc -l < $F/gate_cores.txt) -gt 500 ] || alarm "gate cores too few"
  for b in 3 12; do r1=$(nice -n 19 ./mitm173 run $F/gate_cores.txt 39 2000000000000 0 1 $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//'); r2=$(nice -n 19 $M run $F/gate_cores.txt 39 2000000000000 0 1 $b $((b+1)) 2>&1 | grep '^BLOCK' | sed 's/ tq.*//')
    [ -n "$r1" ] && [ "$r1" = "$r2" ] || alarm "gate differs at block $b: $r1 / $r2"; done
  touch $F/C.gate; note "mitm gate passed (mitm173 = 167 binary on $(wc -l < $F/gate_cores.txt) generic cores, blocks 3 and 12)"; fi
if [ ! -e $F/C.prep ]; then rm -f $F/mc_*; split -l 160000 -d -a 1 $F/open_all.txt $F/mc_; touch $F/C.prep; note "stage C files: $(wc -l $F/mc_* | tr '\n' ' ')"; fi
for mc in $F/mc_?; do m=$(basename $mc); NB=$(nice -n 19 $M plan $mc 39 2000000000000 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$NB" ] || alarm "plan $m"
  for ((b=0; b<NB; b+=8)); do e=$((b+8)); [ $e -gt $NB ] && e=$NB; mkdir -p $F/mitm/$m; ok=1
    for ((k=b; k<e; k++)); do grep -q '^BLOCK' $F/mitm/$m/b$(printf %03d $k).line 2>/dev/null || ok=0; done; [ $ok = 1 ] && continue
    [ -e STOP ] && exit 0
    s=$(date +%s); /usr/bin/time -l nice -n 19 $M run $mc 39 2000000000000 0 $NT $b $e > $F/mitm/$m/call_$b.out 2> $F/mitm/$m/call_$b.err < /dev/null || alarm "mitm $m $b"
    grep '^BLOCK' $F/mitm/$m/call_$b.out | while read -r l; do k=$(echo "$l" | awk '{print $2}'); echo "$l" > $F/mitm/$m/b$(printf %03d $k).line; done
    grep -q 'FULL 0' $F/mitm/$m/call_$b.out || alarm "mitm $m blocks $b..$e: FULL nonzero or missing"
    for ((k=b; k<e; k++)); do [ -e $F/mitm/$m/b$(printf %03d $k).line ] || alarm "block $k line missing"; done
    echo "$m blocks $b..$e of $NB $(( $(date +%s)-s ))s rss $(grep 'maximum resident' $F/mitm/$m/call_$b.err | awk '{printf "%.1fGB",$1/1e9}')" >> $F/mitm/times.log
  done; done
note "stage C done: all generic mitm blocks, FULL 0"; echo "ALL DONE $(date)" >> $F/mitm/times.log
