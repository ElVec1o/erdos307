#!/bin/bash
# build.sh : builds every binary of this folder into bin/ (hand-written sources only).  Safe to run again; reads H.conf for nothing (the programs read BRANCH_H / CORE_N at run time).
cd "$(dirname "$0")"; . ./hconf.sh || exit 1; mkdir -p bin
nb(){ nice -n 19 rustc -C opt-level=3 -C target-cpu=native "$1" -o "bin/$2" 2>&1 | grep -B2 -A8 '^error' && { echo "build $2 FAILED"; exit 1; }; return 0; }
nb mitm_tail.rs mitm_tail; nb wheel.rs wheel; nb nearh_count.rs nearh_count
nb tails/src/usieve.rs usieve; nb tails/src/bandscan30.rs bandscan30; nb tails/src/famcount.rs famcount
echo "built: $(ls bin | tr '\n' ' ')"
