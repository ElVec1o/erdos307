#!/bin/bash
# start (or resume) the run in the background: one process, one thread, nice 19.  Stop: touch STOP.  Log: drive.log
cd "$(dirname "$0")"
[ -e drive.pid ] && kill -0 "$(cat drive.pid)" 2>/dev/null && { echo "already running, pid $(cat drive.pid)"; exit 1; }
[ -e STOP ] && { echo "STOP file present: remove it first"; exit 1; }
nohup ./drive.sh >> drive.log 2>&1 &
echo $! > drive.pid; echo "started, pid $(cat drive.pid)"
