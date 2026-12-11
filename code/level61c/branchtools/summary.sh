#!/bin/bash
# summary.sh [H ...] : one block of counts per branch, read from the logs (read-only).
cd "$(dirname "$0")"; [ $# -gt 0 ] || set -- 107 109 113 127 131 137 139
for H in "$@"; do D=../branch$H; n(){ echo $(($(cat "$@" 2>/dev/null | wc -l))); }
  echo "== h = $H"
  sed -n 2,3p $D/validation/near.log; grep 'subcritical\|largest tail' $D/validation/near.log
  awk -v h=$H '$1=="h="&&$2==h{print "wit.rs: cores "$3", Jacobi "$4", witness <= 1e4 "$5", both "$6", survivors "$7", two-tail 59-sets "$8}' $D/validation/wit.log
  [ -e $D/validation/wheel_near.log ] && tail -1 $D/validation/wheel_near.log
  head -1 $D/validation/wit_deep.log 2>/dev/null
  grep '^DONE' $D/logs/bg.log 2>/dev/null; tail -1 $D/validation/bg_chk.log 2>/dev/null
  if ls $D/logs/rs_???.log >/dev/null 2>&1; then cat $D/logs/rs_???.log | awk '/^DONE/{for(i=1;i<=NF;i++){if($i=="wit")w+=$(i+1); if($i=="A")a+=$(i+1); if($i=="B")b+=$(i+1); if($i=="open")o+=$(i+1); if($i=="HIT")h+=$(i+1); if($i=="candidates")c+=$(i+1)}} END{print "root search: wit "w+0" A "a+0" B "b+0" open "o+0" HIT "h+0" candidate tails "c+0}'; tail -1 $D/validation/verify_rs.log; fi
  echo "open cores (cores.txt): $(n $D/cores.txt);  mitm passes: $(grep -v '^#' $D/mitm.conf 2>/dev/null | tr '\n' ';')"
  if ls $D/logs/wheel_??.log >/dev/null 2>&1; then cat $D/logs/wheel_??.log | awk '/^DONE/{k++; for(i=1;i<=NF;i++){if($i=="cores")c+=$(i+1); if($i=="cand")a+=$(i+1); if($i=="survivors")s+=$(i+1); if($i=="elapsed")t+=$(i+1)}} END{printf "wheel to 2e12: groups done %d/32, cores %d, candidates past 43: %.4g, survivors %d, elapsed %.0f s\n",k,c,a,s,t}'; fi
  for t in $(awk '$1!~/^#/&&NF==4{print $1}' $D/mitm.conf 2>/dev/null); do cat $D/logs/${t}_???.log 2>/dev/null | awk -v t=$t '/^DONE/{k++; for(i=1;i<=NF;i++){if($i=="win")w+=$(i+1); if($i=="exact")e+=$(i+1); if($i=="FULL")f+=$(i+1); if($i=="nQ")q+=$(i+1); if($i=="wall")s+=$(i+1)}} END{printf "mitm %s: blocks done %d, nQ %.4g, pairs in a window %.4g, past filter and exact window %.4g, FULL %d, wall %.0f s\n",t,k,q,w,e,f,s}'; done
  cat $D/validation/xcheck.log 2>/dev/null | sed 's/^/xcheck: /'
  $D/verify.sh | tail -3
done
