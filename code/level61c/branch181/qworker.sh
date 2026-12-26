#!/bin/bash
# qworker.sh : one worker of the checkpointed queue of branch H (H.conf).  Started and counted by qctl.sh.
#   Takes the next unit (see qunits.sh) whose dependencies are done and which nobody holds, runs it, marks it done.
#   Unit rules (what makes pause / kill / restart safe):
#     * a unit writes only NAME.part files and renames them to NAME at the end; a unit is DONE only when q/done/ID exists,
#       which is written after all its outputs are renamed and its checks passed;
#     * a unit killed in the middle leaves a claim directory with a dead pid: qctl.sh / the next worker removes the claim and
#       the .part files of that unit and the unit is simply run again from its start;
#     * a failed check writes q/ALARM and stops every worker (nothing is marked done).
#   Graceful: touch q/PAUSE (workers finish the unit they run, then wait); q/workers/stop.PID (that worker finishes and exits).
cd "$(dirname "$0")"; ROOT=$(pwd); Q=$ROOT/q
. ./hconf.sh || exit 1      # H, CORE_N, BRANCH_H, KL ... from H.conf (no default: a missing H stops the worker)
. ./qunits.sh || exit 1
ME=$$; mkdir -p $Q/claim $Q/done $Q/workers $Q/slot; echo $ME > $Q/workers/$ME
cleanup(){ rm -f $Q/workers/$ME $Q/workers/stop.$ME; }
trap cleanup EXIT
alive(){ kill -0 "$1" 2>/dev/null; }
reap(){ # remove the claims of dead workers (and the partial files of their units)
  for c in $Q/claim/*; do [ -d "$c" ] || continue; p=$(cat $c/pid 2>/dev/null); [ -z "$p" ] && [ -z "$(find $c -maxdepth 0 -mmin +1 2>/dev/null)" ] && continue; if [ -z "$p" ] || ! alive "$p"; then u=$(basename $c); unit_clean "$u"; rmdir_slot "$u"; rm -rf "$c"; fi; done; }
rmdir_slot(){ for s in $Q/slot/*; do [ -f "$s/unit" ] && [ "$(cat $s/unit)" = "$1" ] && rm -rf "$s"; done; }
take_slot(){ # $1 class $2 max $3 unit : at most $2 units of this class run at once
  k=1; while [ $k -le $2 ]; do if mkdir $Q/slot/$1.$k 2>/dev/null; then echo $3 > $Q/slot/$1.$k/unit; return 0; fi; k=$((k+1)); done; return 1; }
while true; do
  [ -e $Q/STOP ] && exit 0; [ -e $Q/ALARM ] && exit 1; [ -e $Q/workers/stop.$ME ] && exit 0
  if [ -e $Q/PAUSE ]; then sleep 5; continue; fi
  reap; got=""
  for u in $(unit_list); do
    [ -e $Q/done/$u ] && continue; [ -d $Q/claim/$u ] && continue
    unit_ready "$u" || continue
    cl=$(unit_class "$u"); mx=$(unit_classmax "$cl")
    mkdir $Q/claim/$u 2>/dev/null || continue
    if [ "$cl" != "light" ]; then take_slot $cl $mx $u || { rm -rf $Q/claim/$u; continue; }; fi
    echo $ME > $Q/claim/$u/pid; date '+%F %T' > $Q/claim/$u/start; got=$u; break
  done
  if [ -z "$got" ]; then
    if all_done; then exit 0; fi
    sleep 10; continue; fi
  qnote "start $got (worker $ME)"
  s=$(date +%s)
  if unit_run "$got" > $Q/log.$got.out 2>&1; then touch $Q/done/$got; qnote "done $got in $(( $(date +%s)-s ))s"; rm -f $Q/log.$got.out
  else mkdir -p $Q/retry; rc=$(cat $Q/retry/$got 2>/dev/null || echo 0); rc=$((rc+1)); echo $rc > $Q/retry/$got; cp $Q/log.$got.out $Q/retry/$got.log.$rc 2>/dev/null
    if [ $rc -le 2 ]; then qnote "unit $got failed (try $rc of 3), will retry"; unit_clean "$got"; else echo "$(date) unit $got failed $rc times (see q/retry/$got.log.*)" >> $Q/ALARM; qnote "ALARM: unit $got failed $rc times"; fi; fi
  rmdir_slot "$got"; rm -rf $Q/claim/$got
done
