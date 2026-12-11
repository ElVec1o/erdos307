#!/bin/bash
# Stop both lanes between units (finished logs untouched), gate mitm_fast on finished block main 46 (exact BLOCK line),
# then resume the remaining units with mitm_fast; on any gate failure resume with the old binary.
cd "$(dirname "$0")"; touch STOP
while kill -0 $(cat lane0.pid) 2>/dev/null || kill -0 $(cat lane1.pid) 2>/dev/null; do sleep 20; done
rm -f STOP
mkdir -p gate; ref=$(grep "^BLOCK" logs/main_046.log | sed 's/ tq.*//')
BRANCH_H=157 nice -n 19 ./mitm_fast run cores.txt 39 2000000000000 0 1 46 47 > gate/main_046_fast.log 2>&1
new=$(grep "^BLOCK" gate/main_046_fast.log | sed 's/ tq.*//')
if [ -n "$ref" ] && [ "$ref" = "$new" ]; then
  echo "GATE OK main 46 identical: $new $(date)" >> drive.log; L=./lane_fast.sh
else
  echo "GATE FAIL main 46: ref [$ref] new [$new] -> old binary $(date)" >> drive.log; L=./lane.sh
fi
export BRANCH_H=157
nohup $L 0 >> lane0.log 2>&1 & echo $! > lane0.pid
nohup $L 1 >> lane1.log 2>&1 & echo $! > lane1.pid
echo "resumed with $L $(date)" >> drive.log
