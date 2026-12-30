\\ g1.gp (build191/usieve_g1): remainder-tree witness stage G1b.  Nothing here is a result about #307.
\\ For each core M (60 primes) with A = F(M)+2M, B = F(M)-2M: ALL primes p in [3, X] dividing A or B are found by a remainder tree
\\ (P = product of all A, B of the batch; P mod p = 0 iff p | some A or B).  Then, per core and side,
\\   known primes (proven: they come from a prime table) with (M|p) = -1 close the core ("wit", certificate [core, side, p]);
\\   the cofactor cof (all prime factors > X) closes it if the Jacobi symbol (M|cof) = -1 ("J", certificate [core, side, cof]; valid for composite cof);
\\   else if cof = 1 or cof is a proven prime the factorisation is complete and rs_enum (rs.gp) enumerates the roots ("A"/"B"), HIT stays open.
\\ This subsumes wit_deep.gp (whole Jacobi, prime factors < LIM, cofactor Jacobi) whenever X >= LIM, and rs_core with secs = 0.
\\ Variables: FILE (one GP vector of 60 primes per line), STEP, X, OUT (certificate file prefix), RSON (1 = also run the rs step).
read("rs.gp");
RT_NP = 1<<17;
rt_levels(pr) = { my(L=List([pr])); while(#L[#L]>1, my(v=L[#L], m=#v, w=vector((m+1)\2, i, if(2*i<=m, v[2*i-1]*v[2*i], v[2*i-1]))); listput(L,w)); L; }
rt_zero(P, pr) = { \\ primes p of pr with p | P
  my(L=rt_levels(pr), top=#L, r=[P % L[top][1]], res=List());
  forstep(k=top-1,1,-1, my(v=L[k]); r=vector(#v, i, r[(i+1)\2] % v[i]));
  for(i=1,#pr, if(r[i]==0, listput(res, pr[i]))); Vec(res); }
{ g1_run(FILE, STEP, X, OUT, RSON) =
  my(V=readvec(FILE), S=List(), n, C, MM, FL, t0=getwalltime(), nfac=0, cnt=Map(), cert=List(), openL=List(), P, a=2, prall, wk=0);
  forstep(i=1,#V,STEP, listput(S,V[i])); n=#S; kill(V);
  C=vector(2*n); MM=vector(n); FL=vector(2*n, j, List());
  for(i=1,n, my(L=S[i], M=vecprod(L), F=rs_ad(L)); if(#Set(L)!=60, error("core ",i)); MM[i]=M; C[2*i-1]=F+2*M; C[2*i]=F-2*M;
     if(C[2*i]<=0 || gcd(C[2*i-1],M)!=1 || gcd(C[2*i],M)!=1, error("bad core ",i)));
  P=vecprod(C); my(tp=getwalltime()-t0);
  my(np=max(1024, min(RT_NP*8, ceil(#binary(P)/28))));
  print("g1: ",n," cores, P ",#binary(P)," bits, X = ",X,", prime chunk ",np," (setup ",tp," ms)");
  a=2; \\ primes > 2 (A, B odd)
  while(a<X, my(pr=List(), q=a, b); \\ next np primes in (a, X]
    forprime(p=a+1, X, listput(pr,p); if(#pr>=np, break));
    pr=Vec(pr); if(#pr==0, break); b=pr[#pr];
    foreach(rt_zero(P, pr), p, nfac++; for(j=1,2*n, if(C[j]%p==0, listput(FL[j],p))));
    a=b; wk++; if(wk%20==0, print("  at ",a," factors ",nfac," t ",(getwalltime()-t0)\1000," s")));
  my(tt=getwalltime()-t0); print("g1 tree: primes to ",X," factors found ",nfac," wall ",tt\1000," s = ",tt/n," ms per core");
  my(kw=0,kj=0,kA=0,kB=0,hit=0,op=0,kwprimeonly=0);
  for(i=1,n, my(M=MM[i], Mv=S[i], st="open", cf=vector(2), done=0, wp=0);
    for(sd=1,2, my(j=2*i-2+sd, c=C[j], co=c);
      foreach(FL[j], p, co/=p^valuation(co,p); if(kronecker(M,p)==-1 && !wp, wp=p; if(!done, done=1; st="wit"; listput(cert,[i,sd,"wit",p]))));
      cf[sd]=co);
    if(done, kw++,
      for(sd=1,2, if(kronecker(M,cf[sd])==-1, done=1; st="J"; listput(cert,[i,sd,"J",cf[sd]]); break));
      if(done, kj++));
    if(!done && RSON,
      my(fa=vector(2), ok=vector(2));
      for(sd=1,2, my(co=cf[sd], L=List());
        foreach(FL[2*i-2+sd], p, listput(L,[p, valuation(C[2*i-2+sd],p)]));
        if(co==1, ok[sd]=1, if(ispseudoprime(co) && isprime(co), listput(L,[co,1]); ok[sd]=1));
        fa[sd]=Vec(L));
      for(sd=1,2, if(ok[sd] && !done, my(r=rs_enum(C[2*i-2+sd], fa[sd], C[2*i-2+(3-sd)], M, M));
        if(!(r===0), if(#r[2], hit++; print("HIT core ",i), done=1; st=if(sd==1,"A","B"); listput(cert,[i,sd,st,fa[sd]]); if(sd==1,kA++,kB++))))));
    if(!done, op++; listput(openL, Mv)));
  print("g1 DONE cores ",n," X ",X," closed: wit ",kw," J ",kj," A ",kA," B ",kB," open ",op," HIT ",hit," wall ",(getwalltime()-t0)\1000," s");
  if(OUT!="0", write(Str(OUT,".cert"), Vec(cert)); foreach(openL, c, write(Str(OUT,".open"), c)));
  [cert, openL]; }
