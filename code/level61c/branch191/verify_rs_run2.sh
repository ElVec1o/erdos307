#!/bin/bash
# verify_rs_run2.sh OUT NICE chunk...: rs_verify.gp on the listed generic/rs chunks, skipping any chunk already VERIFIED in rsv*.out (restartable). One GP thread.
cd "$(dirname "$0")"; out=$1; ni=$2; shift 2
for i in "$@"; do n=$(printf %02d $i); g=generic/rs
 grep -qh "^chunk $n: VERIFIED" rsv*.out 2>/dev/null && continue
 ( echo 'default(nbthreads,1);'; echo "FILE=\"$g/$n.s1\"; CERT=\"$g/$n.cert\"; OPEN=\"$g/$n.open0\";"; cat rs_verify.gp ) | nice -n $ni gp -q -s 600000000 2>&1 | tail -3 | sed "s/^/chunk $n: /" >> $out; done
