#!/bin/bash
# extra_workers.sh: two more workers for the running split1150full production (same jobs, same claims dir; started 2026-12-12 03:45
# at the user's request to use more cores).  Does NOT rerun run_all.sh steps (no rm of claims, no cand30).  nice 19.
cd "$(dirname "$0")" || exit 1
HERE=$(pwd); P=$HERE/prod; cd "$P" || exit 1
NSH=6
tailjob() { local sh=$1 pass=0 start=0 out
  while :; do
    out=run_s${sh}_p${pass}.out
    if [ ! -f "$out" ] || ! grep -q "^DONE\|^INCOMPLETE" "$out"; then
      HP=30 FORCEN=0 nice -n 19 "$HERE/tail7" P 22 $NSH $sh $start 1e9 30 0.1 0 > "$out" 2> run_s${sh}_p${pass}.err
    fi
    grep -q "^DONE" "$out" && return 0
    [ -e STOP ] && return 1
    start=$(grep "^RESUME" "$out" | awk '{print $5}')
    [ -z "$start" ] && { echo "shard $sh pass $pass: no resume point" >&2; return 1; }
    pass=$((pass+1))
  done; }
worker() { for j in tail2 tail3 tail4 tail5; do
    [ -e STOP ] && return
    mkdir claims/$j 2>/dev/null || continue
    echo "extra worker $1 job $j start $(date)"
    tailjob ${j#tail}
    echo "extra worker $1 job $j end rc=$? $(date)"
  done; }
worker X & sleep 2; worker Y & wait
echo "extras done $(date)"
