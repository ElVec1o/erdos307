#!/bin/bash
# guard_rss.sh: kill any mitm_fast/mitm173/bandscan4 whose RSS exceeds LIMIT_KB (default 10 GB); the run scripts are resumable per block/job.
LIMIT_KB=${LIMIT_KB:-10000000}
while true; do
  ps -axo pid=,rss=,comm= | awk -v L=$LIMIT_KB '$2>L && ($3 ~ /mitm_fast$|mitm_opt$|mitm_tail$|bandscan30$|mitm173$|bandscan4$|wheel173$|wheel179$/){print $1}' | while read p; do
    echo "$(date) guard: killing pid $p (rss over $LIMIT_KB KB)" >> guard.log; kill -TERM $p; done
  [ -e STOP_GUARD ] && exit 0; sleep 20; done
