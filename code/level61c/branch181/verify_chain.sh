#!/bin/bash
# verify_chain.sh : unattended finish of the rs_verify run: waits for the two runners, re-runs chunk 00 if its line is missing, writes rs_verify.out + summary, then re-runs verify_recount.sh.
cd "$(dirname "$0")"
while pgrep -f 'verify_rs_run.sh' >/dev/null; do sleep 30; done
grep -q '^chunk 00: VERIFIED' rsvA.out || ./verify_rs_run.sh 0 0 rsvA.out
cat rsvA.out rsvB.out > rs_verify.out; ./verify_rs_summary.sh rs_verify.out > rs_verify.summary
nice -n 19 ./verify_recount.sh > verify_recount.out 2>&1
touch verify_chain.done
