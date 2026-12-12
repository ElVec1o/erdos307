#!/bin/bash
# run_k9.sh NW: the k = 9 production (Part III shards, then Part I+II shards), NW workers, each under memguard (3 GB,
# nice 19).  Resumable: a worker skips the shards that already have a DONE line; touch prod/STOP9 to stop between shards.
cd "$(dirname "$0")" || exit 1
NW=${1:-3}
for w in $(seq 0 $((NW-1))); do
  ( ./memguard.sh 3000000 ./target/release/sides k9 work p3 $NW $w prod 2>>prod/k9_mem.log
    ./memguard.sh 3000000 ./target/release/sides k9 work p12 $NW $w prod 2>>prod/k9_mem.log ) &
done
wait
