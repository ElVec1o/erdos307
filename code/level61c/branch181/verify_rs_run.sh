#!/bin/bash
# verify_rs_run.sh A B OUT : rs_verify.gp on generic/rs chunks A..B (one GP thread, nice 19), appends to OUT.  Two runners in parallel.
cd "$(dirname "$0")"
for i in $(seq $1 $2); do n=$(printf %02d $i); g=generic/rs
 ( echo 'default(nbthreads,1);'; echo "FILE=\"$g/$n.s1\"; CERT=\"$g/$n.cert\"; OPEN=\"$g/$n.open\";"; cat rs_verify.gp ) | nice -n 19 gp -q -s 600000000 2>&1 | tail -3 | sed "s/^/chunk $n: /"; done >> $3
