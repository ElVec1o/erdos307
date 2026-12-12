#!/bin/bash
# verify.sh (split1150full): prints COMPLETE only if
#  (0) the exact family list is reproduced: 49,961 families, 31,441 alive, same list as ../modfour/families_t4.txt.gz;
#  (i) every tail7 shard 0..5 ends with a DONE pass, passes chain through their RESUME points, the CAND lines
#      number the sum of cands= over all passes, and cand30.gp treated them all with SURVIVORS=0;
#  (ii)/(iii) every alive family has a DONE line in the famx shard it belongs to (position mod 2), with
#      surv=0 in both regimes, and there is no SURVIVOR line.
cd "$(dirname "$0")/prod" || exit 1
HERE=..; ok=1; msg() { echo "$*"; }; bad() { echo "FAIL: $*"; ok=0; }
# (0)
nice -n 19 $HERE/famx_bin families /tmp/split1150full_fam_$$.txt > /tmp/split1150full_fam_$$.log
grep -q "FAMILIES eps=2^-30+1/1700384808: 49961 (S(W) > 2: 49961; same sets: true) alive 31441 DEAD 18520" /tmp/split1150full_fam_$$.log || bad "family recount"
cmp -s /tmp/split1150full_fam_$$.txt families_exact.txt || bad "families_exact.txt differs from a fresh recount"
gunzip -c ../../modfour/families_t4.txt.gz | awk -F' \\| ' '{print $1" | "$2" | "$4}' | cmp -s - /tmp/split1150full_fam_$$.txt.top20 || bad "family list differs from families_t4"
rm -f /tmp/split1150full_fam_$$.*
msg "families: $( [ $ok = 1 ] && echo ok )"
# (i)
ncand_lines=0; ncand_sum=0
for sh in 0 1 2 3 4 5; do
  pass=0; start=0
  while :; do
    f=run_s${sh}_p${pass}.out
    [ -f "$f" ] || { bad "shard $sh: missing $f"; break; }
    l=$(grep "^DONE\|^INCOMPLETE" "$f")
    [ -n "$l" ] || { bad "shard $sh pass $pass unfinished"; break; }
    echo "$l" | grep -q " shard=$sh/6 start=$start hbits=30 " || bad "shard $sh pass $pass: header/start mismatch"
    ncand_lines=$((ncand_lines + $(grep -c "^CAND" "$f")))
    ncand_sum=$((ncand_sum + $(echo "$l" | sed 's/.* cands=\([0-9]*\) .*/\1/')))
    echo "$l" | grep -q "^DONE" && break
    start=$(grep "^RESUME" "$f" | awk '{print $5}'); pass=$((pass+1))
  done
done
[ "$ncand_lines" = "$ncand_sum" ] || bad "CAND lines $ncand_lines != sum of cands= $ncand_sum"
c=$(grep "^CANDCHK" candchk.txt 2>/dev/null)
[ -n "$c" ] || bad "candchk.txt missing"
fl=$(echo "$c" | sed 's/.*complete-core flagged=\([0-9]*\) incomplete-core flagged=\([0-9]*\) .*/\1+\2/' | bc)
[ "$fl" = "$ncand_lines" ] || bad "cand30 treated $fl leaves, CAND lines $ncand_lines"
echo "$c" | grep -q "SURVIVORS=0$" || bad "regime (i) survivors"
grep -q "^SURVIVOR" candchk.txt && bad "regime (i) SURVIVOR lines"
msg "regime (i): CAND lines $ncand_lines, $c"
# (ii)/(iii)
awk -F' \\| ' '$3=="alive"{print $1, (n++)%2}' families_exact.txt | sort > /tmp/split1150full_exp_$$
for s in 0 1; do grep "^FAM .* DONE$" fam_s$s.out 2>/dev/null | sed 's/^FAM i=\([0-9]*\) .*/\1 '$s'/'; done | sort > /tmp/split1150full_got_$$
cmp -s /tmp/split1150full_exp_$$ /tmp/split1150full_got_$$ || bad "family DONE lines do not partition the 31,441 alive families by shard ($(wc -l < /tmp/split1150full_got_$$) lines)"
nsurv=$(cat fam_s0.out fam_s1.out 2>/dev/null | grep "^FAM " | grep -v " B: .* surv=0 .* C: .* surv=0 " | wc -l)
[ "$nsurv" -eq 0 ] || bad "$nsurv FAM lines with survivors"
grep -q "^SURVIVOR" fam_s0.out fam_s1.out 2>/dev/null && bad "regimes (ii)/(iii) SURVIVOR lines"
tot=$(cat fam_s0.out fam_s1.out 2>/dev/null | grep "^FAM " | awk '{for(i=1;i<=NF;i++){if($i=="B:")r="B"; if($i=="C:")r="C"; split($i,a,"="); if(a[1]=="cand")c[r]+=a[2]; if(a[1]=="inwin")w[r]+=a[2]}} END{printf "B cand=%d inwin=%d  C cand=%d inwin=%d", c["B"], w["B"], c["C"], w["C"]}')
msg "regimes (ii)/(iii): $(wc -l < /tmp/split1150full_got_$$) families DONE; $tot"
rm -f /tmp/split1150full_exp_$$ /tmp/split1150full_got_$$
[ $ok = 1 ] && echo COMPLETE || echo "NOT COMPLETE"
