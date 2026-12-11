#!/bin/bash
# xcheck.sh : after the lanes.  Reruns with the reference programs (mitm.rs, wheel.rs of branch157 with the branch
# prime changed) two mitm blocks (the one with most queries and one from the middle of the first pass) and the wheel
# group with most cores, and compares the BLOCK / GROUP lines (timings removed) with the production logs.
# One thread, nice 19.  Writes validation/xcheck.log, last line XCHECK OK or XCHECK FAIL.
# 2026-12-11 (walltime seat; original in validation/xcheck.sh.orig_2026_12_11): same reruns, same commands, same
# comparisons, same xcheck.log; only the scheduling changed: (1) the reference wheel rerun is reused if xpre.sh already
# wrote it (xcheck/wheel_G_old.log with a DONE line, same command, run after every wheel group had finished, G chosen
# by the same rule); (2) the two reference mitm blocks run side by side (two threads, about 1.2 GB each).
cd "$(dirname "$0")"; . ./branch.conf; LCUT=2000000000000; mkdir -p xcheck; out=validation/xcheck.part; : > $out; bad=0
if [ ! -s cores.txt ]; then echo "no open core: nothing to cross-check" >> $out; echo "XCHECK OK" >> $out; mv $out validation/xcheck.log; exit 0; fi
# wait for xpre.sh if it is still running its reference wheel rerun (never two copies of the same rerun)
while [ -e xpre.pid ] && kill -0 "$(cat xpre.pid)" 2>/dev/null; do sleep 30; done
g=$(grep -H '^GROUP' logs/wheel_??.log | awk '{if($4+0>m){m=$4+0; g=$2}} END{print g+0}')
f=logs/wheel_$(printf %02d $g).log
grep -q '^DONE' xcheck/wheel_${g}_old.log 2>/dev/null || nice -n 19 ./wheel run cores.txt $LCUT 1 $g 99999999 $((g+1)) > xcheck/wheel_${g}_old.log 2>&1
a=$(grep -E '^(GROUP|SURV)' $f | sed 's/ elapsed.*//'); b=$(grep -E '^(GROUP|SURV)' xcheck/wheel_${g}_old.log | sed 's/ elapsed.*//')
if [ -n "$a" ] && [ "$a" = "$b" ]; then echo "wheel group $g identical: $a" >> $out; else echo "wheel group $g DIFFERS: [$a] [$b]" >> $out; bad=1; fi
read -r tag kl excl nb <<< "$(awk '$1!~/^#/&&NF==4{print; exit}' mitm.conf)"
b1=$(grep -H '^BLOCK' logs/${tag}_???.log | awk '{for(i=1;i<=NF;i++) if($i=="nQ"&&$(i+1)+0>=m){m=$(i+1)+0; b=$2}} END{print b+0}')
b2=$((nb/2)); [ $b2 = $b1 ] && b2=$(( (b1+1) % nb ))
bl="$b1 $b2"; [ $nb = 1 ] && bl=$b1
for b in $bl; do
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do sleep 60; done
  nice -n 19 ./mitm run cores.txt $kl $LCUT $excl 1 $b $((b+1)) > xcheck/${tag}_${b}_old.log 2>&1 &
  sleep 60
done
wait
for b in $bl; do
  f=logs/${tag}_$(printf %03d $b).log
  a=$(grep '^BLOCK' $f | sed 's/ tq.*//'); c=$(grep '^BLOCK' xcheck/${tag}_${b}_old.log | sed 's/ tq.*//')
  if [ -n "$a" ] && [ "$a" = "$c" ]; then echo "$tag block $b identical: $a" >> $out; else echo "$tag block $b DIFFERS: [$a] [$c]" >> $out; bad=1; fi
done
[ $bad = 0 ] && echo "XCHECK OK" >> $out || echo "XCHECK FAIL" >> $out
mv $out validation/xcheck.log
