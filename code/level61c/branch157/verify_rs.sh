#!/bin/bash
# re-check of every root-search certificate (rs_verify.gp: no factoring, code independent of rs.gp); one thread, nice 19.
# Prints RS VERIFIED when every chunk is VERIFIED.
cd "$(dirname "$0")"; bad=0; tc=0; to=0
for c in rs/chunk_???.txt; do k=${c#rs/chunk_}; k=${k%.txt}
  out=$( ( echo "FILE=\"$c\"; CERT=\"rs/cert_$k.txt\"; OPEN=\"rs/open_$k.txt\";"; cat rs_verify.gp ) | nice -n 19 gp -q -s 400000000 2>&1 )
  echo "$k $out" | tr '\n' ' '; echo
  echo "$out" | grep -q '^VERIFIED' || bad=1
done
[ $bad = 0 ] && echo "RS VERIFIED" || echo "RS PROBLEM"
