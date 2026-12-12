#!/bin/bash
# run_all.sh (split1150full): production run of the full exclusion of the split 11+50 at level 61.
#   regime (i)      : tail7, HP=30, FORCEN=0, six shards (args as split1150/run1150.sh, Q cap 2^30), then cand30.gp
#   regimes (ii)/(iii): famx run over the 31,441 alive families, two shards
# Two worker threads (nice 19) take jobs from a list (claims by mkdir); every job is resumable:
#   - famx skips families already DONE in its output; tail7 passes resume from RESUME split nodes;
#   - `touch prod/STOP` stops both workers cleanly (tail7 within seconds, famx after the current family);
#     remove prod/STOP and run this script again to resume.
# Memory: a few MB per process (cand30.gp at the end: a few hundred MB).  Then verify.sh prints COMPLETE or not.
cd "$(dirname "$0")" || exit 1
HERE=$(pwd); P=$HERE/prod; mkdir -p "$P"; cd "$P" || exit 1
[ -e STOP ] && { echo "prod/STOP present; remove it to run"; exit 1; }
echo "run_all start $(date)"
[ -s families_exact.txt ] || nice -n 19 "$HERE/famx_bin" families families_exact.txt
rm -rf claims; mkdir claims
NSH=6
tailjob() { local sh=$1 pass=0 start=0 out
  while :; do
    out=run_s${sh}_p${pass}.out
    if [ ! -f "$out" ] || ! grep -q "^DONE\|^INCOMPLETE" "$out"; then
      HP=30 FORCEN=0 nice -n 19 "$HERE/tail7" P 22 $NSH $sh $start 1e9 30 0.1 0 > "$out" 2> run_s${sh}_p${pass}.err
    fi
    grep -q "^DONE" "$out" && return 0
    [ -e STOP ] && return 1
    start=$(grep "^RESUME" "$out" | awk '{print $5}')
    [ -z "$start" ] && { echo "shard $sh pass $pass: no resume point" >&2; return 1; }
    pass=$((pass+1))
  done; }
famjob() { nice -n 19 "$HERE/famx_bin" run families_exact.txt 2 $1 fam_s$1.out; [ -e STOP ] && return 1; return 0; }
worker() { for j in fam0 fam1 tail0 tail1 tail2 tail3 tail4 tail5; do
    [ -e STOP ] && return
    mkdir claims/$j 2>/dev/null || continue
    echo "worker $1 job $j start $(date)"
    case $j in fam*) famjob ${j#fam} ;; tail*) tailjob ${j#tail} ;; esac
    echo "worker $1 job $j end rc=$? $(date)"
  done; }
worker A & worker B & wait
[ -e STOP ] && { echo "run_all stopped $(date)"; exit 0; }
"$HERE/mkcand.sh" run_s*_p*.out
nice -n 19 gp -q "$HERE/cand30.gp" > candchk.txt 2>&1
echo "run_all end $(date)"
"$HERE/verify.sh"
