#!/bin/bash
# Branch "every prime <= 151 in U, 157 not in U", |U| = 61.  One process at a time, ONE thread, nice 19.
# Resumable: a unit (root-search chunk / wheel group / mitm block) is done when its log has a DONE line; rerun
# ./drive.sh to resume.  Stop: touch STOP (takes effect between units).  Memory guard: waits while free memory < 15%.
# Phase 0: rs_run.gp (root search, SECS from rs.conf) on wit157_deep_survivors.txt in chunks of 2000 cores;
#          closed cores -> rs/cert_NNN.txt (certificates), the others -> rs/open_NNN.txt; cores.txt = all open cores.
# Phase 1: wheel.rs on cores.txt, tails y <= 2e12, 32 pattern groups.
# Phase 2: mitm.rs on cores.txt, tails y > 2e12.  Passes are listed in mitm.conf (written after the mitm binary is
#          validated and `mitm plan` has given the block counts), one line per pass:  TAG KL EXCL NBLOCKS
#          (cores containing the first KL primes of SEQ but not the first EXCL; EXCL = 0: no exclusion).
cd "$(dirname "$0")"
LCUT=2000000000000
SRC=wit157_deep_survivors.txt
guard() {
  [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  while [ "$(memory_pressure | awk -F': ' '/free percentage/{print $2+0}')" -lt 15 ]; do
    echo "low memory, waiting $(date)"; sleep 120
    [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  done
}
mkdir -p logs rs
if [ ! -e cores.txt ]; then
  . ./rs.conf
  [ -e rs/chunk_000.txt ] || split -a 3 -d -l 2000 $SRC rs/chunk_ || { echo "FAILED split"; exit 1; }
  for c in rs/chunk_???; do [ -e "$c" ] && mv "$c" "$c.txt"; done
  for c in rs/chunk_???.txt; do
    k=${c#rs/chunk_}; k=${k%.txt}; f=logs/rs_$k.log
    grep -q '^DONE' $f 2>/dev/null && continue
    guard
    : > rs/cert_$k.part; : > rs/open_$k.part
    ( echo "FILE=\"$c\"; SECS=$SECS; CERT=\"rs/cert_$k.part\"; OPEN=\"rs/open_$k.part\";"; cat rs_run.gp ) | nice -n 19 gp -q -s 400000000 > $f.part 2>&1
    grep -q '^DONE' $f.part || { echo "FAILED $f.part"; exit 1; }
    mv rs/cert_$k.part rs/cert_$k.txt; mv rs/open_$k.part rs/open_$k.txt; mv $f.part $f
    echo "rs $k done $(date '+%H:%M')"
  done
  cat rs/open_???.txt > cores.part
  n0=$(($(wc -l < $SRC))); n1=$(($(cat rs/cert_???.txt | wc -l))); n2=$(($(wc -l < cores.part)))
  [ $((n1+n2)) = $n0 ] || { echo "ROOT SEARCH COUNT MISMATCH $n1 + $n2 != $n0"; exit 1; }
  cat logs/rs_???.log | grep -q '^HIT' && echo "ROOT SEARCH HIT LINES PRESENT (cores kept open; examine logs/rs_*.log)"
  mv cores.part cores.txt
  echo "RSDONE closed $n1 open $n2 of $n0 $(date)"
fi
[ "$1" = rs ] && exit 0   # ./drive.sh rs : phase 0 only
for ((g=0; g<32; g++)); do
  f=logs/wheel_$(printf %02d $g).log
  grep -q '^DONE' $f 2>/dev/null && continue
  guard
  nice -n 19 ./wheel run cores.txt $LCUT 1 $g 99999999 $((g+1)) > $f 2>&1 || { echo "FAILED $f"; exit 1; }
  echo "wheel $g done $(date '+%H:%M')"
done
echo "WHEELDONE $(date)"
until [ -e mitm.conf ]; do
  [ -e STOP ] && { echo "stopped by STOP file $(date)"; exit 0; }
  sleep 60
done
run() { # tag KL EXCL nblocks
  for ((b=0; b<$4; b++)); do
    f=logs/$1_$(printf %03d $b).log
    grep -q '^DONE' $f 2>/dev/null && continue
    guard
    nice -n 19 ./mitm run cores.txt $2 $LCUT $3 1 $b $((b+1)) > $f 2>&1 || { echo "FAILED $f"; exit 1; }
    grep -q "^DONE blocks \[$b, $((b+1))) of $4 " $f || { echo "BLOCK COUNT MISMATCH $f"; exit 1; }
    echo "$1 $b done $(date '+%H:%M')"
  done
}
while read -r tag kl excl nb; do
  case "$tag" in ''|\#*) continue;; esac
  run $tag $kl $excl $nb < /dev/null
done < mitm.conf
echo "ALLDONE $(date)"
