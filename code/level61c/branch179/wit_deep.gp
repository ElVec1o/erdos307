\\ wit_deep.gp : survivors of wit.rs (cores passing the whole-coefficient Jacobi test and having no witness w <= B).
\\ For each core M: c+ = F(M)+2M, c- = F(M)-2M. A solution M + {y} needs M to be a square modulo every divisor of c+ and c-.
\\ Tests, for c in {c+, c-}:  (1) Jacobi (M/c) [recheck];  (2) every prime factor f < LIM of c (trial division): (M|f) = -1 kills;
\\ (3) the cofactor after removing those factors: Jacobi symbol -1 kills (valid for composite moduli).
\\ Input: FILE with one GP vector of 60 primes per line.  Output: counts, and the surviving cores in OUT.
{V=readvec(FILE); n=#V; kJ=0; kF=0; kC=0; sv=0; maxw=0;
 for(i=1,n, my(L=V[i], M=vecprod(L), F=sum(k=1,#L,M/L[k]), dead=0, why=0);
   foreach([F+2*M, F-2*M], c,
     if(dead, next);
     if(c<=0 || gcd(c,M)!=1, error("bad core ",i));
     if(kronecker(M,c)==-1, dead=1; why=1; next);
     my(fa=factor(c,LIM), co=c);
     for(k=1,#fa~, my(f=fa[k,1]);
       if(f<LIM, co=co/f^fa[k,2]; if(kronecker(M,f)==-1, dead=1; why=2; maxw=max(maxw,f); break)));
     if(!dead && co>1 && kronecker(M,co)==-1, dead=1; why=3));
   if(why==1,kJ++); if(why==2,kF++); if(why==3,kC++);
   if(!dead, sv++; write(OUT, L));
   if(i%2000==0, print("progress ",i,"/",n," survivors ",sv)));
 print("GP deep: cores in ",n,"  killed: Jacobi ",kJ,", prime factor < ",LIM," : ",kF,", cofactor Jacobi ",kC,"  survivors ",sv,"  largest witness used ",maxw);}
quit
