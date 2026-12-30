#!/bin/bash
# wd.sh OUT ERR cmd... : run cmd under nice 10, kill when RSS > 8 GB; writes PEAK_RSS_MB and WALL to ERR.wd
out=$1; err=$2; shift 2
export BRANCH_H=${BRANCH_H:?} CORE_N=60
t0=$(date +%s)
nice -n 10 "$@" > "$out" 2> "$err" &
pid=$!; peak=0
while kill -0 $pid 2>/dev/null; do
  r=$(ps -o rss= -p $pid 2>/dev/null | tr -d ' '); r=${r:-0}
  [ "$r" -gt "$peak" ] && peak=$r
  if [ "$r" -gt 8388608 ]; then kill -9 $pid; echo "WATCHDOG KILL rss_kb=$r" >> "$err.wd"; fi
  sleep 1
done
wait $pid; rc=$?; times | tail -1 >> "$err.wd"
echo "rc=$rc peak_rss_mb=$((peak/1024)) wall_s=$(( $(date +%s)-t0 ))" >> "$err.wd"
