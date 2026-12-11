#!/bin/bash
# stop drive.sh at its next unit boundary, then start two lanes
cd "$(dirname "$0")"; P=$(cat drive.pid); touch STOP
while kill -0 $P 2>/dev/null; do sleep 20; done
rm -f STOP
nohup ./lane.sh 0 >> lane0.log 2>&1 & echo $! > lane0.pid
nohup ./lane.sh 1 >> lane1.log 2>&1 & echo $! > lane1.pid
echo "switched to two lanes $(date)" >> drive.log
