#!/bin/bash
# gate_plants.sh BIN OUTDIR : planted splits at the real T* = 6e6 window, every live family, V part empty (offset 0) and full (offset 32767).
# For each plant: (P) production run and NOFILTER run with MAXP = 1e6 must print "SAMP mask <plant>" (the split reached the consumer);
# (M1) window shifted by +1e-14 (plant outside) must NOT print it; (M2) offset moved by one (V entry not scanned) must NOT print it.
cd "$(dirname "$0")"; . ../hconf.sh || exit 1; . ./trow.sh; BIN=$1; O=$2; mkdir -p $O; G(){ nice -n 19 gp -q -s 100000000 2>&1; }
for K in ${KS:-$(cat live.txt)}; do TF=$(trow $K); for PV in 0 1; do for SEED in 1 2; do
  f=$O/K${K}_v${PV}_s$SEED; rm -f $f.txt $f.txt.plant $f.m1.txt $f.m1.txt.plant
  OFF=$((PV*32767)); echo "K=$K; TS=$TF; STRIDE=32768; OFF=$OFF; MAXP=1000000; PLANT=1; PV=$PV; SEED=$SEED; OUT=\"$f.txt\";" | cat - mkband.s3.gp | G > /dev/null
  m=$(awk '{print $2}' $f.txt.plant)
  # M1: same file with the window moved up by 1e-14 (xlo, xhi + 2^100 * 1e-14, about 1.27e16); M2: offset + 1 or - 1
  echo "L = readstr(\"$f.txt\"); x = eval(strsplit(L[3], \" \")); sh = floor(2^100 * 10^-14); x = [x[1] + sh, x[2] + sh]; for(i = 1, #L, write(\"$f.m1.txt\", if(i == 3, Str(x[1], \" \", x[2]), L[i]))); quit;" | G > /dev/null
  awk -v o=$((OFF == 0 ? 1 : 32766)) 'NR == 5 { print $1, o, $3; next } { print }' $f.txt > $f.m2.txt
  r=""; for v in "P:" "PN:NOFILTER=1" "M1:NOFILTER=1" "M2:NOFILTER=1"; do t=${v%%:*}; e=${v#*:}; in=$f.txt; [ $t = M1 ] && in=$f.m1.txt; [ $t = M2 ] && in=$f.m2.txt
    n=$(env $e nice -n 19 $BIN < $in 2>/dev/null | grep -c "^SAMP mask $m "); r="$r $t=$n"; done
  echo "K $K PV $PV seed $SEED mask $m eps $(awk '{print $6}' $f.txt.plant) :$r"
done; done; done
