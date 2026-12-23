#!/bin/bash
# run_full.sh: FULL step 1 for h=173 (574,824 cores W u {u}, u<=3e7, full/chunks/c_00..c_05).  Resumable; nice 19; P workers.
#  A: rs_run per chunk (no wit_deep / bgh: both are only filters; open is the default, and bgh costs more than it saves)
#  B: wheel173 (y<=2e12) per chunk, 32 groups each          C: mitm173 KL=41 (y>2e12) on the merged open cores, 2 files, NT threads, 8 blocks per call
# Any failure, HIT, wheel survivor or FULL>0 stops everything and writes full/ALARM.txt.  Stop: touch STOP.  Log: full/log.txt, notes in STATE.md.
cd "$(dirname "$0")"; ROOT=$(pwd); export BRANCH_H=173; P=${P:-4}; NT=${NT:-4}; F=full; mkdir -p $F/rs $F/wheel $F/mitm
note(){ echo "- $(date '+%F %H:%M') $*" >> $ROOT/STATE.md; echo "$(date '+%F %H:%M') $*" >> $F/log.txt; }
alarm(){ echo "$(date) $*" >> $F/ALARM.txt; note "ALARM: $*"; exit 1; }
[ -e STOP ] && exit 0
rsjob(){ c=$1; o=$F/rs/$c; [ -e $o.open ] && return 0; rm -f $o.cert.part $o.open.part; touch $o.cert.part $o.open.part
  ( echo "FILE=\"$F/chunks/c_$c\"; SECS=0; CERT=\"$o.cert.part\"; OPEN=\"$o.open.part\";"; cat rs_run.gp ) | nice -n 19 gp -q -s 600000000 > $o.log 2>&1
  grep -q '^DONE' $o.log || { echo "rs $c failed" >> $F/ALARM.txt; return 1; }
  grep -q 'HIT [1-9]' $o.log && { echo "rs $c HIT" >> $F/ALARM.txt; return 1; }
  mv $o.cert.part $o.cert; mv $o.open.part $o.open; }
export -f rsjob; export F ROOT
if [ ! -e $F/A.done ]; then note "stage A (rs_run) start"; printf '%s\n' 00 01 02 03 04 05 | xargs -P $P -I{} bash -c 'rsjob {}' ; [ -e $F/ALARM.txt ] && alarm "stage A"
  for c in 00 01 02 03 04 05; do [ -e $F/rs/$c.open ] || alarm "A missing $c"; done
  cat $F/rs/0?.open > $F/open_all.txt; touch $F/A.done; note "stage A done: open $(wc -l < $F/open_all.txt) of $(wc -l < $F/all_cores.txt)  $(cat $F/rs/0?.log | grep ^DONE | sed -E 's/.*wit ([0-9]+) A ([0-9]+) B ([0-9]+) open ([0-9]+).*/wit \1 A \2 B \3 open \4/' | awk '{w+=$2;a+=$4;b+=$6;o+=$8} END{printf "wit %d A %d B %d open %d",w,a,b,o}')"; fi
wjob(){ c=$1; g=$2; f=$F/wheel/w_${c}_$g.log; grep -q '^DONE' $f 2>/dev/null && return 0
  nice -n 19 ./wheel173 run $F/rs/$c.open 2000000000000 1 $g 99999999 $((g+1)) > $f.part 2>&1 < /dev/null || { echo "wheel $c $g failed" >> $F/ALARM.txt; return 1; }
  grep -q 'survivors 0 ' $f.part || { echo "wheel $c $g survivors?" >> $F/ALARM.txt; return 1; }; mv $f.part $f; }
export -f wjob
if [ ! -e $F/B.done ]; then note "stage B (wheel173) start"
  for c in 00 01 02 03 04 05; do for g in $(seq 0 31); do echo "$c $g"; done; done | xargs -P $P -L1 bash -c 'wjob $0 $1'; [ -e $F/ALARM.txt ] && alarm "stage B"
  touch $F/B.done; note "stage B done: all wheel groups, survivors 0"; fi
[ -e STOP ] && exit 0
if [ ! -e $F/C.prep ]; then rm -f $F/mc_*; split -l 200000 -d -a 1 $F/open_all.txt $F/mc_; touch $F/C.prep; note "stage C files: $(wc -l $F/mc_* | tr '\n' ' ')"; fi
for mc in $F/mc_?; do m=$(basename $mc); NB=$(nice -n 19 ./mitm173 plan $mc 41 2000000000000 0 2>&1 | sed -nE 's/.* blocks ([0-9]+) .*/\1/p'); [ -n "$NB" ] || alarm "plan $m"
  for ((b=0; b<NB; b+=8)); do e=$((b+8)); [ $e -gt $NB ] && e=$NB; mkdir -p $F/mitm/$m; ok=1
    for ((k=b; k<e; k++)); do grep -q '^BLOCK' $F/mitm/$m/b$(printf %03d $k).line 2>/dev/null || ok=0; done; [ $ok = 1 ] && continue
    [ -e STOP ] && { echo stopped; exit 0; }
    s=$(date +%s); /usr/bin/time -l nice -n 19 ./mitm173 run $mc 41 2000000000000 0 $NT $b $e > $F/mitm/$m/call_$b.out 2> $F/mitm/$m/call_$b.err < /dev/null || alarm "mitm $m $b"
    grep '^BLOCK' $F/mitm/$m/call_$b.out | while read -r l; do k=$(echo "$l" | awk '{print $2}'); echo "$l" > $F/mitm/$m/b$(printf %03d $k).line; done
    grep -q 'FULL 0' $F/mitm/$m/call_$b.out || alarm "mitm $m blocks $b..$e: FULL nonzero or missing"
    for ((k=b; k<e; k++)); do [ -e $F/mitm/$m/b$(printf %03d $k).line ] || alarm "block $k line missing"; done
    echo "$m blocks $b..$e of $NB $(( $(date +%s)-s ))s rss $(grep 'maximum resident' $F/mitm/$m/call_$b.err | awk '{printf "%.1fGB",$1/1e9}')" >> $F/mitm/times.log
  done; done
note "stage C done: all mitm blocks, FULL 0 everywhere (see full/mitm/times.log)"
echo "ALL DONE $(date)" >> $F/mitm/times.log
