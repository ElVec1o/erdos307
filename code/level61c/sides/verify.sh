#!/bin/bash
# verify.sh [DIR]: checks the production outputs in DIR (default: prod/ next to this script). It only reads them.
# Prints "k=K COMPLETE ..." for a k only if every check below passes, "k=K NOT complete: <reasons>" otherwise;
# exit status 0 iff all of k = 5, ..., 10 are COMPLETE.
#  k = 5, 6, 7, 8, 10 (part1, part23 of src/main.rs): exactly one START and one DONE line per run; part1 is shard 0/1
#    with in_shard = in_list; every FRACSURV line ends in a kill, their number equals frac_surv; no SURVIVOR line;
#    survivors = 0 in every part; the counts equal the logged production counts (table EXP below); the family
#    counts are 49,961 / 130,610.
#  k = 9 (src/k9.rs): every Part I+II shard 0..127 and every Part III shard 0..15 has exactly one DONE line, with
#    survivors = 0; the summed counts equal the logged totals (below); the FRACSURV lines number sum(frac_surv) and
#    each ends in a kill; no SURVIVOR line; START lines show 49,961 / 130,610 families and 7,575,380 keys;
#    the family files (if present; they are not shipped) have 49,961 / 130,610 lines; MEMGUARD killed=0 rc=0.
D=${1:-"$(cd "$(dirname "$0")" && pwd)/prod"}
cd "$D" || { echo "no directory $D"; exit 2; }
allok=1

# value of key= in the given line(s) (first line)
kv() { printf '%s\n' "$1" | head -1 | tr ' ' '\n' | sed -n "s/^$2=//p" | head -1; }
# summed value of key= over DONE lines read from stdin
ksum() { tr ' ' '\n' | sed -n "s/^$1=//p" | awk '{s+=$1} END{printf "%.0f\n", s+0}'; }

# EXP: k part1(leaves in_list noinv frac_surv) part23(L1uQ L2 IIwin IIsub IIIwin IIIsub), from the logged runs
EXP="5 1301 922 585 0 205 2 5 3 19683 19683
6 0 0 0 0 0 0 0 0 0 0
7 41219442 4288763 2648055 0 271932 9952 23434 2770 391031257 88300085
8 16 10 6 0 1 0 0 0 0 0
10 2077924 153466 57650 0 11692 179 174 88 523787 519696"

checkk() {
  local k=$1 why="" f1=part1_k$1.out f2=part23_k$1.out e d l
  e=$(printf '%s\n' "$EXP" | awk -v k=$k '$1==k')
  set -- $e
  if [ ! -f $f1 ]; then why="$why part1-missing"; else
    [ "$(grep -c '^START part1 ' $f1)" = 1 ] || why="$why part1-START-count"
    [ "$(grep -c '^DONE part1 ' $f1)" = 1 ] || why="$why part1-DONE-count"
    d=$(grep "^DONE part1 k=$k shard=0/1 " $f1)
    [ -n "$d" ] || why="$why part1-no-full-DONE"
    [ "$(kv "$d" leaves)" = "$2" ] || why="$why part1-leaves"
    [ "$(kv "$d" in_list)" = "$3" ] || why="$why part1-in_list"
    [ "$(kv "$d" in_shard)" = "$3" ] || why="$why part1-in_shard"
    [ "$(kv "$d" noinv)" = "$4" ] || why="$why part1-noinv"
    [ "$(kv "$d" frac_surv)" = "$5" ] || why="$why part1-frac_surv"
    [ "$(kv "$d" survivors)" = 0 ] || why="$why part1-survivors"
    [ "$(grep -c '^FRACSURV ' $f1)" = "$(kv "$d" frac_surv)" ] || why="$why part1-FRACSURV-count"
    [ "$(grep '^FRACSURV ' $f1 | grep -vc ' -> kill:')" = 0 ] || why="$why part1-FRACSURV-not-killed"
    grep -q 'SURVIVOR' $f1 && why="$why part1-SURVIVOR"
  fi
  if [ ! -f $f2 ]; then why="$why part23-missing"; else
    for t in START lists partII partIII DONE; do
      [ "$(grep -c "^$t " $f2)" = 1 ] || why="$why part23-$t-count"
    done
    l=$(grep "^START part23 k=$k " $f2)
    { [ "$(kv "$l" fam2)" = 49961 ] && [ "$(kv "$l" fam3)" = 130610 ]; } || why="$why part23-families"
    l=$(grep "^lists k=$k " $f2)
    { [ "$(kv "$l" L1uQ)" = "$6" ] && [ "$(kv "$l" L2)" = "$7" ]; } || why="$why part23-lists"
    l=$(grep "^partII k=$k " $f2)
    { [ "$(kv "$l" families)" = 49961 ] && [ "$(kv "$l" window)" = "$8" ] && [ "$(kv "$l" subset)" = "$9" ] &&
      [ "$(kv "$l" survivors)" = 0 ]; } || why="$why partII"
    l=$(grep "^partIII k=$k " $f2)
    { [ "$(kv "$l" families)" = 130610 ] && [ "$(kv "$l" window)" = "${10}" ] && [ "$(kv "$l" subset)" = "${11}" ] &&
      [ "$(kv "$l" survivors)" = 0 ]; } || why="$why partIII"
    [ "$(kv "$(grep "^DONE part23 k=$k " $f2)" survivors)" = 0 ] || why="$why part23-DONE"
    grep -q 'SURVIVOR' $f2 && why="$why part23-SURVIVOR"
  fi
  if [ -z "$why" ]; then echo "k=$k COMPLETE (0 survivors; counts = logged counts)"; else echo "k=$k NOT complete:$why"; allok=0; fi
}

k9check() {
  local why="" all12 all3 n fs
  if [ -f fam2_k9.txt ]; then [ "$(grep -vc '^#' fam2_k9.txt)" = 49961 ] || why="$why fam2-file"; fi
  if [ -f fam3_k9.txt ]; then [ "$(grep -vc '^#' fam3_k9.txt)" = 130610 ] || why="$why fam3-file"; fi
  all12=$(cat k9_p12_w*.out 2>/dev/null); all3=$(cat k9_p3_w*.out 2>/dev/null)
  # each shard exactly once, and nothing else
  [ "$(printf '%s\n' "$all12" | grep '^DONE k9p12 ' | sed -n 's/^DONE k9p12 shard=\([0-9]*\)\/128 .*/\1/p' | sort -n | tr '\n' ' ')" = \
    "$(seq 0 127 | tr '\n' ' ')" ] || why="$why p12-shards"
  [ "$(printf '%s\n' "$all12" | grep -c '^DONE')" = 128 ] || why="$why p12-DONE-lines"
  [ "$(printf '%s\n' "$all3" | grep '^DONE k9p3 ' | sed -n 's/^DONE k9p3 shard=\([0-9]*\)\/16 .*/\1/p' | sort -n | tr '\n' ' ')" = \
    "$(seq 0 15 | tr '\n' ' ')" ] || why="$why p3-shards"
  [ "$(printf '%s\n' "$all3" | grep -c '^DONE')" = 16 ] || why="$why p3-DONE-lines"
  [ "$(printf '%s\n%s\n' "$all12" "$all3" | grep '^DONE' | grep -vc ' survivors=0 ')" = 0 ] || why="$why DONE-with-survivors"
  # START lines: families and index size
  n=$(printf '%s\n' "$all12" | grep '^START k9p12 ' | grep -c ' fam=49961 ')
  [ "$n" -ge 1 ] && [ "$n" = "$(printf '%s\n' "$all12" | grep -c '^START')" ] || why="$why p12-START"
  n=$(printf '%s\n' "$all3" | grep '^START k9p3 ' | grep -c ' fam=130610 keys=7575380 ')
  [ "$n" -ge 1 ] && [ "$n" = "$(printf '%s\n' "$all3" | grep -c '^START')" ] || why="$why p3-START"
  # count chain: sums over the DONE lines equal the logged totals
  for kvp in leaves=23723315797 kept=2626293135 noinv=1627106180 frac_surv=1 uq=84270199 winII=6527713 subII=381852 survivors=0; do
    [ "$(printf '%s\n' "$all12" | grep '^DONE k9p12 ' | ksum ${kvp%%=*})" = "${kvp#*=}" ] || why="$why p12-sum-${kvp%%=*}"
  done
  for kvp in leaves=99076769 kept=6025498 lookups=6025498 p1pass=558722 cascade=0 survivors=0; do
    [ "$(printf '%s\n' "$all3" | grep '^DONE k9p3 ' | ksum ${kvp%%=*})" = "${kvp#*=}" ] || why="$why p3-sum-${kvp%%=*}"
  done
  # Part I frac survivors: each one has a FRACSURV line ending in a kill
  fs=$(printf '%s\n' "$all12" | grep '^DONE k9p12 ' | ksum frac_surv)
  [ "$(printf '%s\n' "$all12" | grep -c '^FRACSURV ')" = "$fs" ] || why="$why FRACSURV-count"
  [ "$(printf '%s\n' "$all12" | grep '^FRACSURV ' | grep -vc ' -> kill:')" = 0 ] || why="$why FRACSURV-not-killed"
  printf '%s\n%s\n' "$all12" "$all3" | grep -q 'SURVIVOR' && why="$why SURVIVOR"
  if [ -f k9_mem.log ]; then
    [ "$(grep -c '^MEMGUARD ' k9_mem.log)" = "$(grep '^MEMGUARD ' k9_mem.log | grep -c ' killed=0 rc=0 ')" ] || why="$why MEMGUARD"
  else why="$why no-k9_mem.log"; fi
  if [ -z "$why" ]; then
    echo "k=9 COMPLETE (0 survivors; 128 + 16 shards once each; counts = logged totals; $fs frac survivor(s), killed by the exact test)"
  else echo "k=9 NOT complete:$why"; allok=0; fi
}

for k in 5 6 7 8 9 10; do
  if [ $k = 9 ]; then k9check; else checkk $k; fi
done
[ $allok = 1 ] && exit 0 || exit 1
