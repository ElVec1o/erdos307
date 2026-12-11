\\ extract.gp : list the distinct primes used by the root-search certificates of one branch.
\\ Variables: DIR (branch folder), OUT.  Every prime p of a "wit" certificate or of a factorisation in an "A"/"B"
\\ certificate is written to OUT (one per line, sorted, distinct).  Prints counts by size class.
default(nbthreads,1);
{ my(fl=externstr(Str("ls ",DIR,"/rs/ | grep '^cert_'")), S=List(), n=0, nwit=0);
  foreach(fl, f, my(C=readvec(Str(DIR,"/rs/",f)));
    foreach(C, c, n++;
      if(c[3]=="wit", nwit++; listput(S, c[4][2]),
         foreach(c[4][2], q, listput(S, q[1])))));
  S=Set(S);
  system(Str("rm -f ",OUT)); foreach(S, p, write(OUT, p));
  my(c1=#select(p->p<2^32,S), c2=#select(p->p>=2^32 && p<2^64,S));
  print("certs ",n," wit ",nwit," distinct primes ",#S,"  <2^32: ",c1,"  [2^32,2^64): ",c2,"  >=2^64: ",#S-c1-c2,
        "  max digits ",if(#S,#Str(S[#S]),0)); }
quit
