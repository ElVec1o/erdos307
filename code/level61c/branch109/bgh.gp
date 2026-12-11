\\ bgh.gp : batch-gcd prime witnesses in (10^6, LIMMAX] for the cores of FILE (bg.gp of the 2026-12-10 trial, for a
\\ whole file, in batches of 3000 cores).  Witness: a prime w | c, c = F + 2M (sign 1) or F - 2M (sign -1), with
\\ (M|w) = -1: then y c + M is never a square, so the core has no tail.  Variables: FILE, CERT, OPEN, LIMMAX.
\\ Appends [core, sign, w] to CERT for a killed core and the core to OPEN otherwise (same order as FILE); CERT / OPEN
\\ must not exist before.  The certificates are re-checked by bg_chk.gp, which shares nothing with this file.
default(parisizemax, 800*10^6);
{ my(V=readvec(FILE), N=#V, NB=3000, SEG=10^7, tot=0, t0=getabstime());
  forstep(s=1,N,NB, my(e=min(N,s+NB-1), n=e-s+1, C=vector(2*n), MM=vector(n), KL=vector(n), KS=vector(n), Z, a=10^6);
    for(j=1,n, my(L=V[s+j-1], M=vecprod(L), F=sum(k=1,#L,M/L[k]));
      if(F-2*M<=0 || #Set(L)!=#L, error("bad core ",s+j-1)); MM[j]=M; C[2*j-1]=F+2*M; C[2*j]=F-2*M);
    Z=vecprod(C);
    while(a<LIMMAX, my(b=min(a+SEG,LIMMAX), P=primes([a+1,b]), Sg=vecprod(P), R=Sg%Z);
      for(i=1,2*n, my(j=(i+1)\2); if(KL[j],next);
        my(g=gcd(C[i], R%C[i]));
        if(g>1, my(fa=factor(g)[,1]);
          for(k=1,#fa, my(w=fa[k]); if(w>10^6 && kronecker(MM[j],w)==-1, KL[j]=w; KS[j]=if(i%2,1,-1); break))));
      a=b);
    for(j=1,n, if(KL[j], write(CERT,[V[s+j-1],KS[j],KL[j]]); tot++, write(OPEN,V[s+j-1])));
    print("batch ",s,"-",e," killed so far ",tot," t ",(getabstime()-t0)\1000,"s"));
  print("DONE cores ",N," killed ",tot," open ",N-tot," LIMMAX ",LIMMAX," time ",(getabstime()-t0)\1000,"s"); }
quit
