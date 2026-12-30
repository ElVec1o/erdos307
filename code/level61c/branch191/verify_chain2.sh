#!/bin/bash
# verify_chain2.sh : unattended finish: waits for the verify_rs_run2 runners, re-runs any chunk still missing a VERIFIED line, then writes rs_verify.out + summary and re-runs verify_recount.sh.
cd "$(dirname "$0")"
while pgrep -f 'verify_rs_run2.sh' >/dev/null; do sleep 30; done
for i in $(seq 0 $(( $(cat generic/NCH) - 1 ))); do n=$(printf %02d $i); grep -qh "^chunk $n: VERIFIED" rsv*.out || ./verify_rs_run2.sh rsvD.out 10 $i; done
cat rsvA.out rsvB.out rsvC*.out rsvD.out 2>/dev/null > rs_verify.out; ./verify_rs_summary.sh rs_verify.out > rs_verify.summary
nice -n 19 ./verify_recount.sh > verify_recount.out 2>&1
touch verify_chain.done
