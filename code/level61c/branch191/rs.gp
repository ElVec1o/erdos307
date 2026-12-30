\\ rs.gp : ROOT SEARCH on one-tail cores (Lemma lem:l61root of paper/erdos307.tex; shared copy code/level61c/branchtools/rs.gp).
\\ Core M (60 primes, S(M) > 2), tail y = max U.  F = M', A = F + 2M, B = F - 2M > 0.  A solution M + {y} needs
\\     s^2 = y A + M   and   t^2 = y B + M      (both squares; this is (Q)),     0 < y < M.
\\ [y < M: M = g h, a = g y, b = h; b' = a gives h' = g y, so y = M sigma(h)/g^2 with g >= 2 (g = 1 forces h = 1), and
\\  sigma(h) < S(U) < 3.  The enumeration below does not use A > 4M: it runs s = r + kA up to sqrt(A M + M).]
\\ Hence s is a square root of M modulo A and t a square root of M modulo B.  If A (or B) is completely factored into
\\ PROVEN primes, all the square roots are listed (CRT), every y = (s^2 - M)/A with s <= sqrt(A M + M) is formed and the
\\ other square is tested: the core is CLOSED for every tail when no y gives two squares.  A proven prime p | A or p | B
\\ with (M|p) = -1 closes the core at once (witness).
\\ Everything is exact integer arithmetic.  Default on any failure (no factorisation, time-out, too many candidates,
\\ GP error) is "open": the core goes on to wheel.rs and mitm.rs.  A double square is reported as "HIT" and the core
\\ is kept open.
\\ rs_fac(n, secs): [list of proven prime factors [p,e], complete?].  Trial division below 10^6; the cofactor is used
\\ only if it is a proven prime (isprime); with secs > 0 a call factorint(cof, 9) (rho, SQUFOF, ECM; no MPQS) limited to
\\ secs seconds of wall time is added.  secs = 0 is deterministic.
rs_ad(v) = my(P=vecprod(v)); sum(i=1,#v,P/v[i]);
rs_fac(n, secs) = {
  my(fa=factor(n, 10^6), k=matsize(fa)[1], L=List(), cof=1, r);
  for(i=1,k, my(p=fa[i,1], e=fa[i,2]);
    if(p<10^6, if(!isprime(p), error("trial factor not prime")); listput(L,[p,e]),
       if(i!=k || e!=1 || cof!=1, return([Vec(L),0])); cof=p));
  if(cof==1, return([Vec(L),1]));
  if(ispseudoprime(cof), if(isprime(cof), listput(L,[cof,1]); return([Vec(L),1]), return([Vec(L),0])));
  if(secs<=0, return([Vec(L),0]));
  r=alarm(secs, factorint(cof, 9));
  if(type(r)=="t_ERROR", return([Vec(L),0]));
  my(ok=1);
  for(i=1,matsize(r)[1], if(ispseudoprime(r[i,1]) && isprime(r[i,1]), listput(L,[r[i,1],r[i,2]]), ok=0));
  [Vec(L),ok];
}
\\ all square roots of c modulo prod p^e (odd primes, gcd(c,p)=1); [] if c is a non-residue at some prime
rs_roots(c, pe) = {
  my(k=#pe, mods=vector(k), rts=vector(k), L=List());
  for(i=1,k, my(p=pe[i][1], e=pe[i][2]);
    if(p==2 || c%p==0, error("bad modulus"));
    if(kronecker(c,p)!=1, return([]));
    mods[i]=p^e; rts[i]=lift(sqrt(c+O(p^e)));
    if((rts[i]^2-c)%mods[i], error("bad local root")));
  forvec(sg=vector(k,i,[0,1]), my(z=Mod(0,1));
    for(i=1,k, z=chinese(z, Mod(if(sg[i],-rts[i],rts[i]), mods[i])));
    listput(L, lift(z)));
  Vec(L);
}
\\ all y in (0, ymax] with X y + c and X2 y + c both squares, given the complete factorisation pe of X.
\\ returns [number of candidates y examined, hits], or 0 if there would be more than CMAX candidates (caller: open).
RS_CMAX = 2*10^6;
rs_enum(X, pe, X2, c, ymax) = {
  my(P=1, rts, smax=sqrtint(X*ymax+c), cand=0, hits=List());
  for(i=1,#pe, P*=pe[i][1]^pe[i][2]); if(P!=X, error("factorisation does not multiply back"));
  if(2^#pe*(smax\X+1) > RS_CMAX, return(0));
  rts=rs_roots(c, pe); if(#rts==0, error("no root although no witness"));
  if(#rts!=2^#pe, error("root count"));
  foreach(rts, r, my(s=r); while(s<=smax, my(y=(s^2-c)/X);
    if(denominator(y)!=1, error("non-integral y"));
    if(y>0 && y<=ymax, cand++; if(issquare(X2*y+c), listput(hits,y))); s+=X));
  [cand, Vec(hits)];
}
\\ generic kernel.  X, X2 odd, positive, coprime to c.  Result [status, certificate, cand, hits]:
\\   "wit"  certificate [side, p]        : p proven prime, p | X (side 1) or X2 (side 2), (c|p) = -1
\\   "A"/"B" certificate [side, pe]      : complete factorisation of X / X2, no double square among cand candidates
\\   "HIT"  certificate [side, pe], hits : double squares found (core stays open, to be examined)
\\   "open"
rs_close(X, X2, c, ymax, secs) = {
  my(XX=[X,X2], fs=vector(2));
  if(X<=0 || X2<=0 || X%2==0 || X2%2==0 || gcd(c,X)!=1 || gcd(c,X2)!=1, return(["open",0,0,[]]));
  \\ pass 1: free information on both sides; pass 2: timed factoring
  foreach(if(secs>0,[0,secs],[0]), sc,
    for(sd=1,2,
      if(sc>0 && fs[sd][2], next);
      fs[sd]=rs_fac(XX[sd], sc);
      foreach(fs[sd][1], q, if(XX[sd]%q[1], error("not a factor")); if(kronecker(c,q[1])==-1, return(["wit",[sd,q[1]],0,[]]))));
    for(sd=1,2, if(fs[sd][2],
      my(r=rs_enum(XX[sd], fs[sd][1], XX[3-sd], c, ymax));
      if(!(r===0), return([if(#r[2],"HIT",if(sd==1,"A","B")), [sd,fs[sd][1]], r[1], r[2]])))));
  ["open",0,0,[]];
}
\\ one core (vector of primes)
rs_core(Mv, secs) = {
  my(M=vecprod(Mv), F=rs_ad(Mv), A=F+2*M, B=F-2*M, r);
  if(#Set(Mv)!=#Mv || B<=0, return(["open",0,0,[]]));
  for(i=1,#Mv, if(!isprime(Mv[i]), return(["open",0,0,[]])));
  iferr(r=rs_close(A, B, M, M, secs), E, r=["open",0,0,[]]; print("  GP error caught, core left open: ",E));
  r;
}
