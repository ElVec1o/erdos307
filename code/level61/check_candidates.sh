#!/bin/bash
# usage: check_candidates.sh LOG OUTLOG  -- exact PARI/GP check of every flagged (CAND) line of a level61_family log.
# Guarded: GP stack 2G, and each chunk aborts unless the number of loaded rows equals the chunk length.
LOG="$1"; OUT="$2"; : > "$OUT"
W=$(mktemp -d); grep "^CAND" "$LOG" | sed 's/^CAND d=\([0-9]*\) R_optional=\(\[[^]]*\]\) x_fixed=.*/[\1, \2]/' > $W/all.txt
echo "candidates in log: $(wc -l < $W/all.txt)" | tee -a "$OUT"
split -l 10000 $W/all.txt $W/c_
for f in $W/c_??; do n=$(wc -l < $f | tr -d ' ')
  awk -v n="$n" 'BEGIN{print "{V=["} {printf "%s%s\n",$0,(NR<n?",":"")} END{print "];}"}' $f > $f.gp
  cat > $f.chk <<EOG
read("$f.gp");
if(#V!=$n, error("GUARD: loaded ",#V," expected $n"));
nd(n)={my(f=factor(n)[,1]);n*sum(i=1,#f,1/f[i])};
ints=0;bad=0;P73=primes(21);
{for(i=1,#V,my(d=V[i][1],L=V[i][2],dp,forced,R,Rp,De,rex);dp=nd(d);forced=select(p->d%p,P73);
 R=prod(j=1,#forced,forced[j])*prod(j=1,#L,L[j]);Rp=nd(R);De=d*R-dp*Rp;
 if(De<=0,bad++;next);rex=(dp*R+d^2)/De;
 if(denominator(rex)==1,ints++;print("INTEGER r d=",d," r=",rex)));}
print("chunk checked ",#V," Delta<=0: ",bad," exactly integral r: ",ints);
quit
EOG
  gp -q -s 2G $f.chk 2>&1 | tail -1 | tee -a "$OUT"
done
rm -rf $W
