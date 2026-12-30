#!/bin/bash
# gate_filters_onoff.sh BIN OUTDIR K OFF:J ... : GATE 1(c) of 2026-12-24.  Real job input (mkband179.gp, T* = 6e6, stride 64) at the given offsets of family K;
# run with NOFILTER=1 (OFF) and production filters (ON); dump lines = NOFLOAT / SAMENOFLOAT A,B / SURV / SAMESURV A,B as "T mask".
# Checks: ON subset of OFF; every OFF-only line violates, exactly (cmp_dumps.gp), one stated necessary condition.  Prints counts per offset.
cd "$(dirname "$0")"; . ../hconf.sh || exit 1; . ./trow.sh; BIN=$1; O=$2; K=$3; shift 3; mkdir -p $O; G(){ nice -n 19 gp -q -s 300000000 2>&1 | grep -v '^('; }
for OJ in "$@"; do OFF=${OJ%:*}; J=${OJ#*:}; f=$O/K${K}_o${OFF}_j$J; rm -f $f.*
  echo "K=$K; TS=$(trow $K); STRIDE=64; OFF=$OFF; MAXP=0; PLANT=0; OUT=\"$f.in\";" | cat - mkband.s3.gp | G > /dev/null
  # sub-window j of 32 (same xlo-side rule for both runs; xlo moved, xhi = xlo + w/32): OFF run of the whole window is too slow (measured: >5 min and 1100 dump lines on one offset)
  echo "L = readstr(\"$f.in\"); x = eval(strsplit(L[3], \" \")); w = (x[2] - x[1]) \\ 32; a = x[1] + $J * w; for(i = 1, #L, write(\"$f.in2\", if(i == 3, Str(a, \" \", a + w), L[i]))); quit;" | G > /dev/null; mv $f.in2 $f.in
  NOFILTER=1 nice -n 19 $BIN < $f.in > $f.off.out 2> $f.off.err; nice -n 19 $BIN < $f.in > $f.on.out 2> $f.on.err
  for w in off on; do awk '$1=="NOFLOAT"||$1=="SURV"{print "O", $3} $1=="SAMENOFLOAT"||$1=="SAMESURV"{print $2, $4}' $f.$w.out | sort -u > $f.$w.set; done
  nn=$(comm -13 $f.off.set $f.on.set | wc -l | tr -d ' '); comm -23 $f.off.set $f.on.set > $f.drop
  echo "K=$K; IN=\"$f.in\"; DROP=\"$f.drop\";" | cat - cmp_dumps.gp | G > $f.cmp
  echo "K $K off $OFF: OFFlines $(wc -l < $f.off.set | tr -d ' ') (O $(grep -c '^O' $f.off.set) A $(grep -c '^A' $f.off.set) B $(grep -c '^B' $f.off.set)) ONlines $(wc -l < $f.on.set | tr -d ' ') ON-not-in-OFF $nn | $(grep '^CMP' $f.cmp) | CHECKs $(grep -c '^CHECK' $f.cmp) | $(grep '^RESULT' $f.on.out | sed -E 's/ secs.*//' | cut -c1-60) | $(grep '^FILTER' $f.on.out | cut -c1-80)"
done
