#!/bin/bash
# gate_class_plants.sh BIN OUTDIR [SEEDS] : GATE 1(b) of 2026-12-24.  CLASS-CORRECT plants (mkplant179.gp) at the real T* = 6e6 window for every live family.
# For each family: SEEDS (default 4) plants of MODE 0 (all conditions of the lemma hold for the family class), then one mutant each of MODE 1 (2-adic
# class condition broken), MODE 2 (residue broken at one odd p <= 59), MODE 3 (residue broken at one p > 59: production does NOT filter p > 59).
# Runs: P = production filters, PN = NOFILTER=1 (control: the split must reach the consumer in any case), M1 = window shifted by 1e-14 (NOFILTER).
# Expected: MODE 0: P=1 PN=1 M1=0; MODE 1, 2: P=0 PN=1; MODE 3: P=1 PN=1 (by design).  Line per plant.
cd "$(dirname "$0")"; . ../hconf.sh || exit 1; . ./trow.sh; BIN=$1; O=$2; NS=${3:-4}; mkdir -p $O; G(){ nice -n 19 gp -q -s 200000000 2>&1 | grep -v '^('; }
run1(){ K=$1; export TSV=$(trow $K); MODE=$2; SEED=$3; f=$O/K${K}_m${MODE}_s$SEED; rm -f $f.txt $f.txt.plant $f.m1.txt
  echo "K=$K; SEED=$SEED; MODE=$MODE; OUT=\"$f.txt\";" | cat - mkplant.gp | G > $f.gp.log; [ -s $f.txt.plant ] || { echo "K $K mode $MODE seed $SEED NO PLANT"; return; }
  m=$(awk '{print $2}' $f.txt.plant)
  echo "L = readstr(\"$f.txt\"); x = eval(strsplit(L[3], \" \")); sh = floor(2^100 * 10^-14); x = [x[1] + sh, x[2] + sh]; for(i = 1, #L, write(\"$f.m1.txt\", if(i == 3, Str(x[1], \" \", x[2]), L[i]))); quit;" | G > /dev/null
  r=""; for v in "P:" "PN:NOFILTER=1" "M1:NOFILTER=1"; do t=${v%%:*}; e=${v#*:}; in=$f.txt; [ $t = M1 ] && in=$f.m1.txt
    n=$(env $e nice -n 19 $BIN < $in 2>/dev/null | grep -c "^SAMP mask $m "); r="$r $t=$n"; done
  echo "K $K mode $MODE seed $SEED mask $m $(cut -d' ' -f3- $f.txt.plant | cut -c1-60) :$r"; }
for K in ${KS:-$(cat live.txt)}; do s=1; while [ $s -le $NS ]; do run1 $K 0 $s; s=$((s+1)); done; for M in 1 2 3; do run1 $K $M 1; done; done
