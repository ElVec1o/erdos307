\p 50
T167=sum(i=1,39,1/prime(i)); e0=2-T167;
R=select(p->p>167,primes([168,3000]));
\\ rigorous: ln D(Y) <= sum top-n of (ln p + lam/p) - lam*e  (for any lam>=0), Y n-subset of R with sigma(Y)>=e
lb(n,e,lam)=my(v=vecsort(apply(p->log(p)+lam/p,R),,4));sum(i=1,n,v[i])-lam*e;
best(n,e)=my(b=10^9,bl=0);forstep(l=0,4000,5,my(t=lb(n,e,l));if(t<b,b=t;bl=l));forstep(l=bl-5,bl+5,0.05,my(t=lb(n,e,l));if(t<b,b=t;bl=l));[b,bl];
zmin10=19688405156; 
b60=best(21,e0-1/zmin10); b59=best(20,e0-1/3001-1/zmin10);
th=sum(i=1,39,log(prime(i)));
print("lnDmax60 <= ",th+b60[1]," lam=",b60[2]);
print("lnDmax59 <= ",th+b59[1]," lam=",b59[2]);
print("first 21 after 167 lnD=",th+sum(i=1,21,log(R[i]))," first20=",th+sum(i=1,20,log(R[i])));
