\\ wit_check.gp : recompute with kronecker() on the actual integers the whole-coefficient Jacobi symbols and the
\\ small-witness verdicts written by wit.rs in PREFIX_sample.txt (lines [list, j, w]).
{V=readvec(FILE); bad=0; nj=0; nw=0;
 for(i=1,#V, my(L=V[i][1], j=V[i][2], w=V[i][3], M=vecprod(L), F=sum(k=1,#L,M/L[k]), cp=F+2*M, cm=F-2*M);
   if(cm<=0, bad++; print("cm<=0 at ",i); next);
   if(kronecker(M,cp)!=j || kronecker(M,cm)!=j, bad++; print("JACOBI MISMATCH at ",i));
   if(j==-1,nj++);
   if(w, nw++; if(!((cp%w==0||cm%w==0) && kronecker(M,w)==-1), bad++; print("WITNESS MISMATCH at ",i)),
      \\ no witness reported: confirm none exists among odd primes <= BB outside the core
      forprime(q=3,BB, if(M%q && (cp%q==0||cm%q==0) && kronecker(M,q)==-1, bad++; print("MISSED WITNESS ",q," at ",i); break))));
 print("GP sample check: ",#V," cores, Jacobi -1: ",nj,", with small witness: ",nw,", mismatches: ",bad);}
quit
