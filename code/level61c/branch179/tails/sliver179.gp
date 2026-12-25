\\ sliver179.gp: run in branch179/tails (gp -q sliver179.gp). For each of the 24 near sets of near.txt (2 - 1/6400 < S(W) < 2) lists the primes u > 6400 with 2 - 1e-8 < S(W) + 1/u < 2 (cores with y > 1e8 not in the 99 of stage0/near179.txt nor in nc). Output 2025-12-25: lines 1,2,3,5 (n1 = 27, dead): 19+2+1+2 primes; line 6: u = 24071 (n1 = 28, u = 3 mod 4: dead); line 7: u = 17971 (n1 = 26, ymax 1.69e8 < 1e10: prop:l61height1e10); no other. 26 in all.
default(realprecision,60);
L=readstr("near.txt");
{
for(k=1,#L,
  F=eval(Str("[",strsplit(L[k],"F [")[2]));
  W=concat(primes([2,173]),F); S=sum(i=1,#W,1/W[i]); d=2-S;
  lo=1/d; hi=1/(d-10^-8);
  p=nextprime(max(floor(lo),6400)); ps=List();
  while(p<hi, if(S+1/p<2 && S+1/p>2-10^-8, listput(ps,p)); p=nextprime(p+1));
  print(k," ",k," n=",#ps," ",Vec(ps)));
}
