\\ rs_verify.gp : re-check of the certificates written by rs_run.gp.  No factoring (the factors are in the certificate)
\\ and no code shared with rs.gp: local roots by sqrt(Mod(c,p)) and a hand-written Hensel step, CRT by idempotents.
\\ Variables: FILE (cores), CERT, OPEN.  Checks: every core of FILE is in exactly one of CERT, OPEN (same order);
\\ "wit": p proven prime, p | A (side 1) or B (side 2), (M|p) = -1;
\\ "A"/"B": the primes are proven, multiply back to A or B, and no root s (or t) gives a y in (0, M] with both squares;
\\ the number of candidates must equal the one in the certificate.  Prints VERIFIED or the problems.
v_enum(X, pe, X2, c, ymax) = {
  my(k=#pe, q=vector(k), r=vector(k), e=vector(k), P=1, cand=0, hits=0, smax=sqrtint(X*ymax+c));
  for(i=1,k, my(p=pe[i][1], x);
    if(!isprime(p) || p==2 || c%p==0, return(-1));
    if(kronecker(c,p)!=1, return(-1));
    x=lift(sqrt(Mod(c,p))); q[i]=p;
    for(j=2,pe[i][2], q[i]*=p; x=lift(Mod(x,q[i]) - Mod(x^2-c,q[i])/Mod(2*x,q[i])));
    if((x^2-c)%q[i], return(-1));
    r[i]=x; P*=q[i]);
  if(P!=X, return(-1));
  for(i=1,k, my(m=X/q[i]); e[i]=m*lift(Mod(m,q[i])^-1));
  for(mask=0,2^k-1, my(s=0);
    for(i=1,k, s+=if(bittest(mask,i-1), q[i]-r[i], r[i])*e[i]);
    s=s%X; if((s^2-c)%X, return(-1));
    while(s<=smax, my(y=(s^2-c)/X); if(y>0 && y<=ymax, cand++; if(issquare(X2*y+c), hits++)); s+=X));
  [cand,hits];
}
{ my(V=readvec(FILE), C=readvec(CERT), O=readvec(OPEN), bad=0, seen=vector(#V), no=0, nw=0, nr=0, io=1);
  for(k=1,#C, my(i=C[k][1], Mv=C[k][2], st=C[k][3], ce=C[k][4], M, F, A, B, XX);
    if(i<1 || i>#V || Mv!=V[i] || seen[i], bad++; print("PROBLEM index ",i); next); seen[i]=1;
    M=vecprod(Mv); F=sum(j=1,#Mv,M/Mv[j]); A=F+2*M; B=F-2*M; XX=[A,B];
    if(B<=0, bad++; print("PROBLEM B<=0 ",i); next);
    if(st=="wit", my(p=ce[2]); nw++;
        if(!(isprime(p) && XX[ce[1]]%p==0 && kronecker(M,p)==-1), bad++; print("PROBLEM witness ",i)),
      st=="A" || st=="B", my(sd=ce[1], r); nr++;
        if((st=="A")!=(sd==1), bad++; print("PROBLEM side ",i));
        r=v_enum(XX[sd], ce[2], XX[3-sd], M, M);
        if(r===-1 || r[2]!=0 || r[1]!=C[k][5], bad++; print("PROBLEM enumeration ",i," ",r)),
      bad++; print("PROBLEM status ",i)));
  for(i=1,#V, if(!seen[i], no++; if(io>#O || O[io]!=V[i], bad++; print("PROBLEM open list at ",i)); io++));
  if(no!=#O, bad++; print("PROBLEM open count"));
  print("cores ",#V,"  closed ",#C," (witness ",nw,", roots ",nr,")  open ",#O,"  problems ",bad);
  if(bad==0, print("VERIFIED")); }
quit
