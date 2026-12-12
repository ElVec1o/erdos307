#!/bin/bash
# run_all.sh (split1249): production run of the exclusion of the split 12+49 at level 61.
# usage: run_all.sh [NWORKERS=2]
# Units (prod/plan.txt): A0..A245 (case A, z-CRT, blocks of A_in), B0..B314 (case B, 100 families each),
# C0..C1670 (case C, 50 families each).  Each worker (s1249_bin work, nice 19, under memguard.sh with a 3 GB RSS cap)
# claims units by mkdir prod/claims/<unit> and appends a DONE line per finished unit to prod/w<k>.out.
# Resumable: units with a DONE line in any prod/*.out are skipped; `touch prod/STOP` stops the workers after their
# current unit; remove prod/STOP and rerun to resume.  A survivor writes prod/SURVIVOR_FOUND and prod/STOP.
cd "$(dirname "$0")" || exit 1
HERE=$(pwd); P=$HERE/prod; cd "$P" || exit 1
[ -e STOP ] && { echo "prod/STOP present; remove it to run"; exit 1; }
NW=${1:-2}
echo "run_all start $(date) workers=$NW"
[ -s families_B.txt ] && [ -s families_C.txt ] || "$HERE/memguard.sh" 3000000 "$HERE/s1249_bin" families families_B.txt families_C.txt
[ -s plan.txt ] || "$HERE/memguard.sh" 3000000 "$HERE/s1249_bin" plan families_B.txt families_C.txt plan.txt
rm -rf claims; mkdir claims
ORD=(CAB ABC BCA CBA)
for k in $(seq 0 $((NW-1))); do
  "$HERE/memguard.sh" 3000000 /usr/bin/time -l "$HERE/s1249_bin" work plan.txt families_B.txt families_C.txt w$k.out ${ORD[$k]} 2> w$k.err &
done
wait
echo "run_all end $(date)"
[ -e STOP ] && { echo "stopped (STOP present)"; exit 0; }
"$HERE/verify.sh"
