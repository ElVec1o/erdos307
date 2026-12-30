#!/bin/bash
# qctl.sh : control of the queue of branch H (H.conf).   ./qctl.sh start [N] | workers N | pause | resume | stop | kill | status | clear-alarm
#   start [N]   : N workers (default 2) kept alive by a supervisor; also starts the RSS guard.  Safe to run again (it does nothing twice).
#   workers N   : change the number of workers at any time (the supervisor adds workers within 15 s, or asks surplus workers to stop after their unit).
#   pause       : workers finish the unit they run, then wait.   resume : continue.
#   stop        : same as pause but the workers exit.            kill : stop NOW (SIGTERM to workers and their programs); the units cut off are simply redone.
#   status      : progress per stage, running units, workers, alarms.   clear-alarm : remove q/ALARM after you looked at q/log.UNIT.out and fixed the cause.
cd "$(dirname "$0")"; ROOT=$(pwd); Q=$ROOT/q; mkdir -p $Q/claim $Q/done $Q/workers $Q/slot
. ./hconf.sh || exit 1      # H from H.conf; a q/ directory belongs to ONE h: refuse to mix
[ -e $Q/H ] && [ "$(cat $Q/H)" != "$H" ] && { echo "q/ was started for H=$(cat $Q/H), H.conf says $H: use a fresh folder per h"; exit 1; }; echo $H > $Q/H
alive(){ kill -0 "$1" 2>/dev/null; }
killtree(){ for c in $(ps -axo pid=,ppid= | awk -v p="$1" '$2==p{print $1}'); do killtree $c; done; kill -TERM "$1" 2>/dev/null; }
liveworkers(){ n=0; for w in $Q/workers/[0-9]*; do [ -f "$w" ] || continue; p=$(basename $w); if alive $p; then n=$((n+1)); else rm -f $w; fi; done; echo $n; }
case "$1" in
  start)
    [ -n "$2" ] && echo "$2" > $Q/TARGET_WORKERS; [ -e $Q/TARGET_WORKERS ] || echo 2 > $Q/TARGET_WORKERS
    ./build.sh > /dev/null || { echo "build failed"; exit 1; }       # bin/mitm_tail bin/wheel ... from the sources of this folder
    [ -s stage0/COUNT ] || { echo "stage0/COUNT missing: run ./stage0.sh first (or ./launch.sh)"; exit 1; }
    [ -x ../branch167/mitm_fast ] || { echo "../branch167/mitm_fast missing (needed by the Cgate)"; exit 1; }
    rm -f $Q/STOP; [ -e $Q/ALARM ] && { echo "ALARM present: $(cat $Q/ALARM)"; exit 1; }
    if [ -f $Q/sup.pid ] && alive $(cat $Q/sup.pid); then echo "supervisor already running ($(cat $Q/sup.pid)); workers target $(cat $Q/TARGET_WORKERS)"; exit 0; fi
    nohup ./qctl.sh sup > $Q/sup.out 2>&1 < /dev/null & echo $! > $Q/sup.pid
    [ -f $Q/guard.pid ] && alive $(cat $Q/guard.pid) || { nohup ./guard_rss.sh > /dev/null 2>&1 < /dev/null & echo $! > $Q/guard.pid; }
    echo "started: supervisor $(cat $Q/sup.pid), target workers $(cat $Q/TARGET_WORKERS)";;
  sup)
    while true; do
      [ -e $Q/STOP ] && exit 0; [ -e $Q/ALARM ] && exit 1
      t=$(cat $Q/TARGET_WORKERS 2>/dev/null || echo 2); n=$(liveworkers)
      while [ $n -lt $t ]; do nohup ./qworker.sh >> $Q/worker.out 2>&1 < /dev/null & sleep 1; n=$((n+1)); done
      if [ $n -gt $t ]; then k=$((n-t)); for w in $Q/workers/[0-9]*; do [ $k -le 0 ] && break; p=$(basename $w); [ -e $Q/workers/stop.$p ] && continue; touch $Q/workers/stop.$p; k=$((k-1)); done; fi
      [ $n -eq 0 ] && [ -e $Q/done/Cfin ] && exit 0
      sleep 15; done;;
  workers) [ -n "$2" ] || { echo "workers N"; exit 1; }; echo "$2" > $Q/TARGET_WORKERS; echo "target workers $2 (applied within 15 s)";;
  pause) touch $Q/PAUSE; echo paused;;  resume) rm -f $Q/PAUSE; echo resumed;;
  stop) touch $Q/STOP; echo "stop requested: workers exit after their unit";;
  kill) touch $Q/STOP; for w in $Q/workers/[0-9]*; do [ -f "$w" ] || continue; p=$(basename $w); killtree $p; done
    [ -f $Q/sup.pid ] && kill $(cat $Q/sup.pid) 2>/dev/null; echo killed; rm -f $Q/workers/*; rm -rf $Q/claim/* $Q/slot/*;;
  clear-alarm) rm -f $Q/ALARM; echo cleared;;
  status)
    . ./qunits.sh >/dev/null 2>&1 || true
    tot=0; dn=0; for u in $(unit_list); do tot=$((tot+1)); [ -e $Q/done/$u ] && dn=$((dn+1)); done
    echo "branch H=$H: units done $dn of $tot (units of stage C appear after Cprep, tails units after Tprep)"
    for s in prep Tprep Tsv_ TB_ TE_ A_ Afin Bs_ Bfin Cgate Cprep C_ T1A_ T1Cprep T1S_ T1C_ Tsub Tfin Cfin; do t=0; d1=0; for u in $(unit_list); do case "$u" in $s*) t=$((t+1)); [ -e $Q/done/$u ] && d1=$((d1+1));; esac; done; [ $t -gt 0 ] && echo "  $s: $d1/$t"; done
    echo "workers alive $(liveworkers), target $(cat $Q/TARGET_WORKERS 2>/dev/null), PAUSE: $([ -e $Q/PAUSE ] && echo yes || echo no), STOP: $([ -e $Q/STOP ] && echo yes || echo no)"
    for c in $Q/claim/*; do [ -d $c ] && echo "  running $(basename $c) since $(cat $c/start 2>/dev/null) pid $(cat $c/pid 2>/dev/null)"; done
    [ -e $Q/ALARM ] && { echo "ALARM:"; cat $Q/ALARM; }
    tail -4 $Q/log.txt 2>/dev/null;;
  *) sed -n 2,8p "$0";;
esac
