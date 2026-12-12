#!/bin/bash
# memguard.sh LIMIT_KB cmd... : runs cmd (nice 19) and kills it if its RSS exceeds LIMIT_KB (macOS has no ulimit -v).
# Polls every 0.5 s; prints the peak RSS seen to stderr at the end ("MEMGUARD peak_kb=... killed=0|1").
lim=$1; shift
nice -n 19 "$@" & pid=$!
peak=0; killed=0
while kill -0 $pid 2>/dev/null; do
  r=$(ps -A -o pid=,ppid=,rss= | awk -v p=$pid '$1==p||$2==p{s+=$3} END{print s+0}')
  [ -n "$r" ] && [ "$r" -gt "$peak" ] && peak=$r
  if [ -n "$r" ] && [ "$r" -gt "$lim" ]; then kill -9 $pid; killed=1; fi
  sleep 0.5
done
wait $pid; rc=$?
echo "MEMGUARD peak_kb=$peak killed=$killed rc=$rc cmd=$*" >&2
exit $rc
