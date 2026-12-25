\\ exact test of (M), (L) and (Q) from the definitions for each support in the file (one vector per line)
V=readvec(FN);
{
for(k=1,#V, U=vecsort(V[k]); N=prod(i=1,#U,U[i]); Np=sum(i=1,#U,N/U[i]);
  pr=1; for(i=1,#U, if(!isprime(U[i]),pr=0)); L=1; for(i=2,#U, if(kronecker(N/U[i],U[i])!=1,L=0));
  print("QEXACT |U|=",#U," distinct=",#Set(U)," allprime=",pr," mass>2=",sum(i=1,#U,1/U[i])>2," (L)=",L," tails=",U[#U-1],",",U[#U],
        " sq(N'+2N)=",issquare(Np+2*N)," sq(N'-2N)=",issquare(Np-2*N)," (N'+2N)%16=",(Np+2*N)%16," (N'-2N)%16=",(Np-2*N)%16));
}
