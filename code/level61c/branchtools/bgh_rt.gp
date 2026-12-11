\\ bgh_rt.gp : bgh.gp with the residues R mod C[i] computed by a remainder tree (product tree of the C[i]) instead of
\\ 2n separate reductions of R.  Same segments, same order of tests, same witness choice: CERT / OPEN identical.
\\ Extra variable NB (batch size; 3000 = bgh.gp).
default(parisizemax, 800*10^6);
ptree(C)={ my(T=List([C]), v=C); while(#v>1, my(m=#v\2, w=vector(m+#v%2, i, if(2*i<=#v, v[2*i-1]*v[2*i], v[2*i-1]))); listput(T,w); v=w); T };
rtree(T,R)={ my(r=[R%T[#T][1]]); forstep(k=#T-1,1,-1, my(v=T[k]); r=vector(#v, i, r[(i+1)\2] % v[i])); r };
{ my(V=readvec(FILE), N=#V, SEG=10^7, tot=0, t0=getabstime());
  forstep(s=1,N,NB, my(e=min(N,s+NB-1), n=e-s+1, C=vector(2*n), MM=vector(n), KL=vector(n), KS=vector(n), T, a=10^6);
    for(j=1,n, my(L=V[s+j-1], M=vecprod(L), F=sum(k=1,#L,M/L[k]));
      if(F-2*M<=0 || #Set(L)!=#L, error("bad core ",s+j-1)); MM[j]=M; C[2*j-1]=F+2*M; C[2*j]=F-2*M);
    T=ptree(C);
    while(a<LIMMAX, my(b=min(a+SEG,LIMMAX), P=primes([a+1,b]), Sg=vecprod(P), r=rtree(T,Sg));
      for(i=1,2*n, my(j=(i+1)\2); if(KL[j],next);
        my(g=gcd(C[i], r[i]));
        if(g>1, my(fa=factor(g)[,1]);
          for(k=1,#fa, my(w=fa[k]); if(w>10^6 && kronecker(MM[j],w)==-1, KL[j]=w; KS[j]=if(i%2,1,-1); break))));
      a=b);
    for(j=1,n, if(KL[j], write(CERT,[V[s+j-1],KS[j],KL[j]]); tot++, write(OPEN,V[s+j-1])));
    print("batch ",s,"-",e," killed so far ",tot," t ",(getabstime()-t0)\1000,"s"));
  print("DONE cores ",N," killed ",tot," open ",N-tot," LIMMAX ",LIMMAX," time ",(getabstime()-t0)\1000,"s"); }
quit
