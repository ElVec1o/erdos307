#!/bin/bash
# rs_verify on the remaining certificate chunks (full 00,01,03,04; generic 01..37 except 19). 1 gp process, 2 threads, nice 19.
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
B=/Users/vico/Documents/elvec1o/ERDOS/307/erdos307-1.0/code/level61c/branch173
S=/Users/vico/Documents/elvec1o/ERDOS/307/erdos307-1.0/code/level61c/branch173
OUT=$B/gates/vres_rest.txt
LIST="full:00:chunks/c_00 full:01:chunks/c_01 full:03:chunks/c_03 full:04:chunks/c_04"
for i in $(seq -w 1 37); do [ "$i" = 19 ] && continue; LIST="$LIST generic:$i:rs/$i.s1"; done
for t in $LIST; do
  IFS=: read g n f <<< "$t"
  mkdir -p $B/gates/vtmp
  ( echo "default(nbthreads,2); FILE=\"$B/$g/$f\"; CERT=\"$B/$g/rs/$n.cert\"; OPEN=\"$B/$g/rs/$n.open\";"; cat $S/rs_verify.gp ) > $B/gates/vtmp/v_$g$n.gp
  echo "== $g $n $(date +%H:%M)" >> $OUT
  ( time nice -n 19 gp -q -s 600000000 < $B/gates/vtmp/v_$g$n.gp ) >> $OUT 2>&1
done
echo "ALLDONE $(date)" >> $OUT
