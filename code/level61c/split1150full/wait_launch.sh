#!/bin/bash
# wait_launch.sh (split1150full): starts run_all.sh only when branch 167 is finished:
# code/level61c/branchtools/run_all_167.log contains "XCHECK OK | COMPLETE" or "run_all end", and no process
# mentioning branch167 is running.  Polls every 5 minutes; near-zero CPU.  Stop it with kill, or touch prod/STOP.
cd "$(dirname "$0")" || exit 1
LOG=../branchtools/run_all_167.log
# processes mentioning branch167, except shells that merely mention this folder (e.g. the one that started us)
busy167() { for p in $(pgrep -f branch167); do ps -o command= -p $p 2>/dev/null | grep -qv split1150full && echo $p; done; }
while :; do
  [ -e prod/STOP ] && { echo "wait_launch: STOP present, exiting $(date)"; exit 0; }
  if [ -f "$LOG" ] && grep -q "XCHECK OK | COMPLETE\|run_all end" "$LOG" && [ -z "$(busy167)" ]; then
    echo "wait_launch: branch 167 finished, launching $(date)"
    exec ./run_all.sh
  fi
  sleep 300
done
