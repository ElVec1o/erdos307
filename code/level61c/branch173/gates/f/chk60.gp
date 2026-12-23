\\ independent check of wit_deep kills: own Jacobi symbol (binary algorithm, no kronecker), own trial division by primes < 10^6 with Euler's criterion.
jac(a,n)={my(t=1,r); a=a%n; while(a, while(a%2==0, a/=2; r=n%8; if(r==3||r==5, t=-t)); [a,n]=[n,a]; if(a%4==3 && n%4==3, t=-t); a=a%n); if(n==1,t,0)};
P=primes(78498); \\ primes < 10^6
{V=readvec("ks60.txt"); n=#V; ok=0; bad=0; cJ=0; cF=0; cC=0;
for(i=1,n, my(L=V[i], M=vecprod(L), F=sum(k=1,#L,M/L[k]), dead=0);
  foreach([F+2*M, F-2*M], c, if(dead, next);
    if(jac(M,c)==-1, dead=1; cJ++; next);
    my(co=c);
    for(k=1,#P, my(p=P[k]); if(co%p==0, while(co%p==0, co/=p); if(Mod(M,p)^((p-1)/2)==Mod(-1,p), dead=1; cF++; break)));
    if(!dead && co>1 && jac(M,co)==-1, dead=1; cC++));
  if(dead, ok++, bad++; print("NOT CONFIRMED line ",i)));
print("checked ",n," killed cores: confirmed ",ok," (Jacobi ",cJ,", witness prime ",cF,", cofactor ",cC,")  NOT confirmed ",bad);}
quit
