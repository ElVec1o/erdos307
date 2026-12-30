#!/bin/bash
# build.sh : builds every binary of this folder into bin/ (hand-written sources only).  Safe to run again.  Programs read BRANCH_H / CORE_N at run time.
cd "$(dirname "$0")"; . ./hconf.sh || exit 1; mkdir -p bin
nb(){ [ -x bin/$2 ] && [ bin/$2 -nt $1 ] && return 0; nice -n 19 rustc -C opt-level=3 -C target-cpu=native "$1" -o "bin/$2" 2>&1 | grep -B2 -A8 '^error' && { echo "build $2 FAILED"; exit 1; }; return 0; }
nb mitm_tail.rs mitm_tail; nb mitm_g2h1.rs mitm_g2h1; nb wheel.rs wheel; nb nearh_count.rs nearh_count; nb synj2.rs synj2; nb usieve_prod.rs usieve_prod
nb tails/src/bandscan30.rs bandscan30; nb tails/src/famcount.rs famcount
[ -x ../branch167/mitm_fast ] || echo "WARNING ../branch167/mitm_fast missing (Cgate)" >&2
echo "built: $(ls bin | tr '\n' ' ')"
