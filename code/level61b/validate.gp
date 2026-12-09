\\ validate.gp : independent exact recount (rationals, kronecker) of the 61-subsets of the primes <= X with reciprocal sum > 2,
\\ of those passing (L) at every odd prime <= 73, and of those passing (L) at every member in [79,179].
{X=XX; pr=primes(primepi(X)); n=#pr; ps=vector(n+1); for(i=1,n,ps[i+1]=ps[i]+1/pr[i]); cS=0; cA=0; cB=0;}
leaf(L)={my(N=vecprod(L),a=1,b=1,l,kk); cS++; for(t=1,#L, l=L[t]; if(l>2&&l<=179, kk=kronecker(N/l,l); if(l<=73, if(kk!=1,a=0), if(kk!=1,b=0)))); cA+=a; cB+=b;}
rec(i,k,s,L)={ if(k==0, if(s>2, leaf(L)); return); for(j=i, n-k+1, if(s+ps[j+k]-ps[j]<=2, break); rec(j+1,k-1,s+1/pr[j],concat(L,[pr[j]]))); }
rec(1,61,0,[]);
print("GP X=",X," supports=",cS," passA(<=73)=",cA," passB(79..179)=",cB);
quit
