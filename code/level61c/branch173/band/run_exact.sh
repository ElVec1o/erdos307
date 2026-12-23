#!/bin/bash
# waits for all 128 band results, then runs the exact big-integer check on every dump line
cd "$(dirname "$0")"
while [ "$(ls out2/*.res 2>/dev/null | wc -l)" -lt 128 ]; do sleep 120; done
sleep 20
( cat exact_fn.gp; echo 'for(f=2,3, for(j=0,63, chk(f, Str("W",f,"_",j)))); print("ALLDONE"); quit' ) > exact_run.gp
nice -n 19 gp -q -s 400000000 exact_run.gp < /dev/null > exact_check.txt 2>&1
echo "$(date '+%F %H:%M') exact check finished: $(grep -c '^DONE' exact_check.txt) files, hits $(grep -c '^HIT' exact_check.txt), SURV lines $(grep -c '^SURVLINE' exact_check.txt)" >> log.txt
