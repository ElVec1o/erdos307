#!/bin/bash
# run_two.sh (split1348): production of the two-large-primes case of the split 13+48 (binary cf2_bin, frozen copy of
# cf1/target/release/cf1).  U = W u {u, z}, W = 59 primes <= 3000, 3000 < u, z = max P >= 10^19 (bounds2.gp).
#   Part CF: primes u in (3000, U1 = 2*10^6], NJC = 1000 jobs (u interleaved by index), the CF engine on W u {u}.
#   Part L : u > U1, the 31,481 families with S(W) > 2 - 1/U1 - 1/ZB and t_W != 3 mod 4, NJL = 1000 jobs;
#            C1 (u in Q) window + u-CRT, C2 (u in P) window + cascade, exact tests on every pass.
# Jobs interleaved (l0 cf0 l1 cf1 ...), NW = 4 workers (claims by mkdir), each binary at nice 19 under memguard.sh
# (700 MB each, 2.8 GB total).  Resumable: a job with a DONE line is skipped; `touch prod2/STOP` stops the workers
# (running jobs write STOPPED and are redone from scratch on the next run).
cd "$(dirname "$0")" || exit 1
HERE=$(pwd); P=$HERE/prod2; mkdir -p "$P"; cd "$P" || exit 1
[ -e STOP ] && { echo "prod2/STOP present; remove it to run"; exit 1; }
NJC=1000; NJL=1000; NW=${NW:-4}
echo "run_two start $(date)"
rm -rf claims; mkdir claims
worker() { for j in $(seq 0 $((NJL-1))); do
    for kind in l cf; do
      [ -e STOP ] && return
      if [ $kind = l ]; then
        grep -q "^LJOB $j/$NJL .* DONE$" l_$j.out 2>/dev/null && continue
        mkdir claims/l$j 2>/dev/null || continue
        rm -f l_$j.out
        "$HERE/memguard.sh" 700000 "$HERE/cf2_bin" ljob $j $NJL l_$j.out 2>> memguard.log
      else
        grep -q "^CFJOB $j/$NJC .* DONE$" cf_$j.out 2>/dev/null && continue
        mkdir claims/cf$j 2>/dev/null || continue
        rm -f cf_$j.out
        "$HERE/memguard.sh" 700000 "$HERE/cf2_bin" cfjob $j $NJC cf_$j.out 2>> memguard.log
      fi
    done
  done; }
for w in $(seq 1 $NW); do worker & done; wait
echo "run_two end $(date)"
"$HERE/verify_two.sh"
