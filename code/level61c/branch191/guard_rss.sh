#!/bin/bash
# guard_rss.sh: kill any engine of this pipeline whose RSS exceeds LIMIT_KB (default 8 GB); the units are resumable per block/job (the unit is retried by qworker.sh).
LIMIT_KB=${LIMIT_KB:-8000000}
cd "$(dirname "$0")"
while true; do
  ps -axo pid=,rss=,comm= | awk -v L=$LIMIT_KB '$2>L && ($3 ~ /mitm_tail$|mitm_g2h1$|mitm_fast$|bandscan30$|wheel$|usieve$|usieve_prod$|synj2$|famcount$|nearh_count$/){print $1}' | while read p; do
    echo "$(date) guard: killing pid $p (rss over $LIMIT_KB KB)" >> guard.log; kill -TERM $p; done
  [ -e STOP_GUARD ] && exit 0; sleep 20; done
