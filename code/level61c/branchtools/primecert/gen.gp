\\ gen.gp : write the primality certificates for the primes >= 2^32 of one root-search certificate file.
\\ Variables: CERT (rs/cert_<k>.txt), OUT.  ECPP by primecert (flag 0); the last q of the chain, if >= 2^32, and every
\\ prime factor >= 2^32 met below it, by a Lucas (Pratt) step (factor + znprimroot).  Output format: see pc_lib.gp.
\\ This program is UNTRUSTED: everything it writes is re-checked by pc_lib.gp.
default(nbthreads,1);
TD=2^32;
gen_block(p) = { my(qu=List([p]), L=List([Str("P ",p)]), c);
  while(#qu, my(n=qu[1]); listpop(qu,1); if(n<TD, next);
    if(n>=2^64,
      c=primecert(n); if(c===0 || c[1][1]!=n, error("primecert failed ",n));
      my(e=c[1], q=(e[1]+1-e[2])/e[3]);
      listput(L, Str("E ",e[2]," ",e[3]," ",e[4]," ",e[5][1]," ",e[5][2])); listput(qu, q);
      \\ the remaining steps of the same chain are used directly
      for(j=2,#c, if(c[j][1]!=q, error("chain")); listpop(qu,#qu); e=c[j]; q=(e[1]+1-e[2])/e[3];
        listput(L, Str("E ",e[2]," ",e[3]," ",e[4]," ",e[5][1]," ",e[5][2])); listput(qu, q)),
      my(f=factor(n-1)[,1]~, g=lift(znprimroot(n)), s=Str("L ",g));
      foreach(f, r, s=Str(s," ",r)); listput(L, s); foreach(f, r, listput(qu, r))));
  L; }
{ my(C=readvec(CERT), S=List(), t0=getabstime());
  foreach(C, c, if(c[3]=="wit", listput(S,c[4][2]), foreach(c[4][2], q, listput(S,q[1]))));
  S=select(p->p>=TD, Set(S));
  system(Str("rm -f ",OUT));
  foreach(S, p, foreach(gen_block(p), l, write(OUT, l)));
  print(CERT," primes ",#S," ms ",getabstime()-t0); }
quit
