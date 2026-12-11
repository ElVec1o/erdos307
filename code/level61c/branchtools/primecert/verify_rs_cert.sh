#!/bin/bash
# verify_rs_cert.sh BRANCHDIR [PCDIR] : re-check every root-search certificate of BRANCHDIR/rs with primality only from
# PCDIR/pc_<k>.txt (default BRANCHDIR/primecert; extract BRANCHDIR/primecert.tar.gz first) checked by pc_lib.gp,
# and trial division.  One thread, nice 19.  Prints RS CERT VERIFIED when every chunk is VERIFIED.
T="$(cd "$(dirname "$0")" && pwd)"; B="$1"; PCD="${2:-$1/primecert}"; bad=0; n=0
for c in "$B"/rs/chunk_???.txt; do k=${c##*/chunk_}; k=${k%.txt}; n=$((n+1))
  [ -f "$PCD/pc_$k.txt" ] || { echo "$k MISSING $PCD/pc_$k.txt"; bad=1; continue; }
  out=$( ( echo "FILE=\"$c\"; CERT=\"$B/rs/cert_$k.txt\"; OPEN=\"$B/rs/open_$k.txt\"; PC=\"$PCD/pc_$k.txt\";";
           cat "$T/pc_lib.gp" "$T/rs_verify_cert.gp" ) | nice -n 19 gp -q -s 1000000000 2>&1 )
  echo "$k $out" | tr '\n' ' '; echo
  echo "$out" | grep -q '^VERIFIED' || bad=1
done
[ $n -gt 0 ] && [ $bad = 0 ] && echo "RS CERT VERIFIED ($n chunks)" || echo "RS CERT PROBLEM"
