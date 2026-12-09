\\ survivor_check.gp : exact test of the supports that pass every Legendre condition (L) in the bounded search.
\\ A solution has N' + 2N = (a+b)^2 and N' - 2N = (a-b)^2 with N = prod U, N' = sum N/p.
{V=readvec("logs/full_survivor.txt");
 for(i=1,#V, my(L=V[i], N=vecprod(L), D=sum(k=1,#L,N/L[k]), okL=1, c1=0);
   for(k=1,#L, if(!isprime(L[k]), error("not prime")); if(L[k]>2 && kronecker(N/L[k],L[k])!=1, okL=0); if(L[k]>2 && L[k]%4==1, c1++));
   print("support ",i,": #U=",#L," #distinct=",#Set(L)," S(U)>2: ",D>2*N," (L) holds at all odd primes (GP recheck): ",okL,
         "  #{p=1 mod 4}=",c1," (mod 4 law needs 2 mod 4: ",c1%4==2,")",
         "  N'+2N square: ",issquare(D+2*N),"  N'-2N square: ",issquare(D-2*N),
         "  (N'+2N mod 8, N'-2N mod 8) = ",[(D+2*N)%8,(D-2*N)%8]));}
quit
