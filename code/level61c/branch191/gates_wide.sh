#!/bin/bash
# gates_wide.sh SCRATCH : gates of synj2 with WIDE cores (u32 primes up to 2^32-1), tiny size, nice 10, 1 core.  Scratch must be fresh.  Needs bin/synj2, SYNJ_MUT (default $SCRATCH/../synj2_mut), OLD_U16 (old u16 binary, optional).
R=$(cd "$(dirname "$0")" && pwd); S=$1; [ -z "$(ls -A $S 2>/dev/null)" ] || { echo "scratch $S must be fresh"; exit 2; }; mkdir -p $S; cd $R; export BRANCH_H=191 CORE_N=60; NI="nice -n 10"; P=0; F=0; B=./bin/synj2; M=${SYNJ_MUT:?set SYNJ_MUT to the --cfg mutant binary}
ok(){ if [ "$1" = 0 ]; then echo "PASS $2"; P=$((P+1)); else echo "FAIL $2"; F=$((F+1)); fi; }
head -300 stage0/near.txt.sup > $S/s300.txt; head -3000 stage0/near.txt.sup > $S/s3k.txt
# wide cores: replace the last r primes of a real h=191 core by large primes (the key primes 3..181 stay), 4 groups x 75: u near 1e7, near 4e6, near 2^31, near 2^32
( echo 'default(nbthreads,1); setrand(7);'; echo "L=readstr(\"$S/s300.txt\"); out=\"$S/wide\";"
  cat <<'GP'
mk(i, base, spread, r)={ my(c=eval(L[i]), n=#c, u=List(), q=base); for(k=1,r, q=nextprime(q + random(spread)+1); listput(u,q)); c=concat(vecextract(c, 2^(n-r)-1), Vec(u)); c };
G=[[10^7-40000,10000,1],[4*10^6-40000,10000,3],[2^31-200000,5000,2],[2^32-300000,2000,4]];
for(g=1,4, f=Str(out,g,".txt"); for(i=1,75, c=mk((g-1)*75+i, G[g][1], G[g][2], G[g][3]); if(c[#c]>=2^32 || #c!=60 || c!=vecsort(c), error("bad ",c)); write(f, Str(c)))); 
quit
GP
) | gp -q > $S/mkwide.log 2>&1
cat $S/wide[1-4].txt > $S/wide.txt; ok $([ "$(wc -l < $S/wide.txt | tr -d ' ')" = 300 ] && echo 0 || echo 1) "300 wide cores built (u near 1e7 / 4e6 / 2^31 / 2^32): max prime $(tr -d '[]' < $S/wide.txt | tr ',' '\n' | sort -n | tail -1)"
echo "== independent GP check of core_c / core_y8 (dumpc) on wide cores =="
$B join $S/wide.txt 1e6 dumpc=300 > $S/dump.txt 2>$S/dump.err
echo '{ printf "["; for (k=3;k<=NF;k++) printf "%s%s", $k, (k<NF?",":""); print "]" }' > $S/d2g.awk
cat > $S/chk.gp <<'GP'
default(nbthreads,1); ok=0; bad=0;
L=readstr(CF); D=readstr(DF);  \\ D[i] = "[y8,c_1,...,c_59]" (made by awk from the COREC lines), c_i = (prod_{j != i} p_j | p_i) from the exact integer product
{ for(i=1,#L, c=eval(L[i]); n=#c; d=eval(D[i]); pr=prod(j=1,n,c[j]); good=1;
  for(j=2,n, p=c[j]; a=(pr/p)%p; if(kronecker(a,p)!=d[j], good=0));
  m8=pr%8; f8=sum(j=1,n,(pr/c[j])%8)%8; a8=(f8+2*m8)%8; y8=0; for(y=1,7, if(y%2 && (y*a8+m8)%8==1, y8=y));
  if(good && y8==d[1], ok++, bad++)); }
print("GPCHECK ok ",ok," bad ",bad); quit
GP
awk -f $S/d2g.awk $S/dump.txt > $S/dump.gp; ( echo "CF=\"$S/wide.txt\"; DF=\"$S/dump.gp\";"; cat $S/chk.gp ) | gp -q 2>&1 | tail -1 > $S/gpchk.txt; cat $S/gpchk.txt; grep -q "GPCHECK ok 300 bad 0" $S/gpchk.txt; ok $? "core_c / core_y8 on 300 wide cores == independent GP (kronecker on the exact product)"
echo "== plants with wide primes =="
for g in 1 2 3 4; do $NI $B join $S/wide$g.txt 3e6 plant=30 brute=1 > $S/p$g.out 2>/dev/null; grep -qE "plants ([0-9]+) found \1 PLANTS-OK" $S/p$g.out; ok $? "wide group $g: plants $(grep -o "plants [0-9]*" $S/p$g.out | head -1)/same at L 3e6 (max u $(tr -d '[]' < $S/wide$g.txt | tr ',' '\n' | sort -n | tail -1))"
  grep -E "^(SURV|PLANTFOUND)" $S/p$g.out | sed 's/PLANTFOUND/SURV/' | sort > $S/pa; grep BRUTE $S/p$g.out | sed 's/BRUTE/SURV/' | sort > $S/pb; cmp -s $S/pa $S/pb; ok $? "wide group $g: brute-force identity ($(wc -l < $S/pa | tr -d ' ') survivors)"; done
$NI $B join $S/wide.txt 3e6 plant=60 seed=99 brute=1 > $S/pw.out 2>/dev/null; grep -q "PLANTS-OK" $S/pw.out; ok $? "all 300 wide cores, plants 60/60"
echo "== wide path == narrow path (old u16 binary) on cores that fit u16: byte-identical =="
if [ -x "$OLD_U16" ]; then for a in "s300.txt 3e6 plant=60 brute=1" "s3k.txt 3e8 plant=10 seed=5"; do set -- $a; $NI $OLD_U16 join $S/$1 $2 $3 $4 > $S/o_old.out 2>/dev/null; $NI $B join $S/$1 $2 $3 $4 > $S/o_new.out 2>/dev/null; cmp -s $S/o_old.out $S/o_new.out; ok $? "narrow cores $1 L $2 $3: stdout byte-identical old u16 vs new u32 ($(wc -l < $S/o_new.out | tr -d ' ') lines)"; done
  $NI $OLD_U16 join $S/s300.txt 1e8 out=$S/n_old.out ckpt=$S/n_old.ck blk=33554432 > /dev/null 2>&1; $NI $B join $S/s300.txt 1e8 out=$S/n_new.out ckpt=$S/n_new.ck blk=33554432 >/dev/null 2>&1; cmp -s $S/n_old.out $S/n_new.out; ok $? "out= file (1e8, blocks) byte-identical old vs new"
  $OLD_U16 join $S/wide.txt 1e6 > /dev/null 2> $S/old_wide.err; ok $([ $? != 0 ] && grep -q "65536" $S/old_wide.err && echo 0 || echo 1) "old u16 binary rejects wide cores (the T1S blocker reproduced)"; fi
echo "== limits =="
tr -d '[]' < $S/s300.txt | head -1 | tr ',' '\n' | head -59 > $S/lim_a; for p in 4294967291 4294967296; do ( cat $S/lim_a; echo $p ) | tr '\n' ',' | sed 's/,$//' | sed 's/^/[/;s/$/]/' > $S/lim_$p.txt; done
$B join $S/lim_4294967291.txt 1e6 dumpc=1 > $S/l1.out 2> $S/l1.err; ok $([ $? = 0 ] && grep -q COREC $S/l1.out && echo 0 || echo 1) "largest prime below 2^32 (4294967291) accepted"
$B join $S/lim_4294967296.txt 1e6 dumpc=1 > $S/l2.out 2> $S/l2.err; ok $([ $? != 0 ] && grep -q "2^32" $S/l2.err && echo 0 || echo 1) "prime >= 2^32 refused loudly"
echo "== resume identity with wide cores =="
$NI $B join $S/wide.txt 1e9 plant=20 out=$S/r1.out ckpt=$S/r1.ck blk=67108864 > /dev/null 2>&1; $NI $B join $S/wide.txt 1e9 plant=20 out=$S/r2.out ckpt=$S/r2.ck blk=67108864 2>$S/r2a.err & PP=$!
for i in $(seq 1 300); do sleep 0.2; n=$(grep -c "^ckpt next" $S/r2a.err); [ "$n" -ge 3 ] && break; done; kill -9 $PP; wait $PP 2>/dev/null
$NI $B join $S/wide.txt 1e9 plant=20 out=$S/r2.out ckpt=$S/r2.ck blk=67108864 2>$S/r2b.err >/dev/null; grep -q RESUME $S/r2b.err; ok $? "killed run actually resumed"; cmp -s $S/r1.out $S/r2.out; ok $? "resumed output byte-identical to the straight run (wide cores, 1e9, plants 20)"
grep -q "primes 50847494 .*PLANTS-OK" $S/r1.out; ok $? "wide cores: pi(1e9) - 40 = 50847494 primes tested and plants 20/20"
a=$($NI $B join $S/wide.txt 5e7 2>/dev/null | grep -o 'primes [0-9]*' | cut -d' ' -f2); b=$($NI $B join $S/wide.txt 1e8 lo=50000001 2>/dev/null | grep -o 'primes [0-9]*' | cut -d' ' -f2); [ $((a+b)) = 5761415 ]; ok $? "wide cores: tiling [1,5e7]+[5e7+1,1e8] = $a + $b = 5761415"
echo "== mutants must be caught =="
SYNJ_MUTANT=7 $M join $S/wide.txt 1e6 plant=20 > $S/m7.out 2> $S/m7.err; ok $([ $? != 0 ] && echo 0 || echo 1) "mutant 7 (truncate wide primes to u16): loud stop ($(grep -m1 -o 'not ascending\|lacks key\|FAILS\|panicked' $S/m7.err | head -1))"
SYNJ_MUTANT=8 $M join $S/wide.txt 1e6 dumpc=300 > $S/dump8.txt 2>/dev/null; cmp -s $S/dump.txt $S/dump8.txt; ok $([ $? != 0 ] && echo 0 || echo 1) "mutant 8 (wrong cast of p to u16 in core_c): dumpc differs from clean ($(diff $S/dump.txt $S/dump8.txt | grep -c '^<') cores)"
SYNJ_MUTANT=9 $M join $S/wide.txt 1e6 dumpc=300 > $S/dump9.txt 2>/dev/null; cmp -s $S/dump.txt $S/dump9.txt; ok $([ $? != 0 ] && echo 0 || echo 1) "mutant 9 (u32 overflow in the product of core_c): dumpc differs from clean ($(diff $S/dump.txt $S/dump9.txt | grep -c '^<') cores)"
for m in 8 9; do awk -f $S/d2g.awk $S/dump$m.txt > $S/dump$m.gp; ( echo "CF=\"$S/wide.txt\"; DF=\"$S/dump$m.gp\";"; cat $S/chk.gp ) | gp -q 2>&1 | tail -1 > $S/gpm$m.txt; grep -q "ok 300 bad 0" $S/gpm$m.txt; ok $([ $? != 0 ] && echo 0 || echo 1) "mutant $m dump fails the GP check (or the run panics) ($(cat $S/gpm$m.txt))"; done
SYNJ_MUTANT=8 $M join $S/s300.txt 1e6 dumpc=300 > $S/d8n.txt 2>/dev/null; SYNJ_MUTANT=0 $M join $S/s300.txt 1e6 dumpc=300 > $S/d0n.txt 2>/dev/null; cmp -s $S/d8n.txt $S/d0n.txt; ok $? "(control) mutants 8/9 are invisible on narrow cores whose primes fit u16 for mutant 8 / 2^16 products (why wide gates are needed)"
echo "SUMMARY PASS $P FAIL $F"
