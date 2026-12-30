#!/bin/bash
# run.sh : bandscan30 on F104 offset 31/64 at T* = 2e7 then 1.2e7 (same method as ../../branch191probe/run.sh); CPU time from /usr/bin/time -l; RSS guard 10 GB; nice 10, 1 core.
cd "$(dirname "$0")"
for T in 20000000 12000000; do
  ( /usr/bin/time -l nice -n 10 ./bandscan30 < o_31_T$T.in > o_31_T$T.res 2> o_31_T$T.err ) 2> o_31_T$T.time &
  sleep 2; P=$(pgrep -n bandscan30)
  while kill -0 $P 2>/dev/null; do r=$(ps -o rss= -p $P | tr -d ' '); echo "$(date +%T) T=$T rss_kb $r" >> rss.log
    [ "${r:-0}" -gt 10000000 ] && { kill -9 $P; echo KILLED_RSS >> rss.log; }; sleep 30; done
  echo "FINISHED T=$T" >> rss.log; done
