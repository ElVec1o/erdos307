#!/bin/bash
# build 128 band-scan inputs: families 2,3 x offsets 0..63 (stride 64), T*=3e7, MAXP=0, SAMP=0
cd "$(dirname "$0")"
for FAM in 2 3; do
  for OFF in $(seq 0 63); do
    [ -e in/W${FAM}_$OFF.txt ] && continue
    gp -q -s 200000000 <<GP > /dev/null
FAM=$FAM; TS=3*10^7; STRIDE=64; OFF=$OFF; MAXP=0; SAMP=0;
read("mkreal.gp");
GP
    mv real_in_W$FAM.txt in/W${FAM}_$OFF.txt
  done
done
ls in | wc -l
