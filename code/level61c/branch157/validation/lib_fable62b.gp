\\ lib.gp : split-free enumeration of ALL tails via square roots modulo a factored modulus.
\\ Two tails, family W (product Wp), tooth u, other tail v:  s^2 = X v + c,  t^2 = X2 v + c,  X = A u + Wp, X2 = B u + Wp, c = Wp u.
\\   v < Wp u / 2 = c/2 (b' = a gives h' v = g u - h, h >= 2; same side: u v = h'/g), X > 4c, hence 0 < s < X/2:
\\   s is one of the square roots of c modulo X.  On the B side t = r + k X2, 0 <= t <= sqrt(X2 c/2 + c).
\\ One tail, core M, tail y:  s^2 = y A + M, t^2 = y B + M, y < M, A > 4M, hence s < A/2+1; t <= sqrt(M B + M).
ad(v) = my(P=vecprod(v)); sum(i=1,#v,P/v[i]);
\\ full factorisation with proven primes, or 0 if not obtained within secs seconds of rho/ECM (no MPQS)
tryfactor(n, secs) = {
  my(fa=factor(n, 10^6), k=matsize(fa)[1], cof=fa[k,1], out);
  if(ispseudoprime(cof), out=fa,
    if(secs<=0, return(0));
    my(r=alarm(secs, factorint(cof, 9)));
    if(type(r)=="t_ERROR", return(0));
    for(i=1,matsize(r)[1], if(!ispseudoprime(r[i,1]), return(0)));
    if(fa[k,2]!=1, return(0));
    out=matconcat([fa[1..k-1,]; r]));
  for(i=1,matsize(out)[1], if(!isprime(out[i,1]), return(0)));
  if(factorback(out)!=n, error("factorback"));
  out;
}
\\ all square roots of c modulo n = factorback(fa), n odd, gcd(c,n)=1 ; [] if c is a non-residue at some prime
allroots(c, fa) = {
  my(k=matsize(fa)[1], mods=vector(k), rts=vector(k), L=List());
  for(i=1,k, my(p=fa[i,1], e=fa[i,2]);
    if(p==2 || c%p==0, error("bad modulus"));
    if(kronecker(c,p)!=1, return([]));
    mods[i]=p^e; rts[i]=lift(sqrt(c+O(p^e))));
  forvec(sg=vector(k,i,[0,1]), my(z=Mod(0,1));
    for(i=1,k, z=chinese(z, Mod(if(sg[i],-rts[i],rts[i]), mods[i])));
    listput(L, lift(z)));
  Vec(L);
}
\\ generic: all integers v in (0, vmax) with X v + c and X2 v + c both squares, using a factorisation of X (side 1) or X2 (side 2)
\\ returns [status, number of candidates v examined, list of v with both squares]; status "A","B","wit" (no root: closed), "open"
closeall(X, X2, c, vmax, secs) = {
  my(fa, rts, cand=0, hits=List());
  fa=tryfactor(X, secs);
  if(fa!=0, rts=allroots(c, fa); if(#rts==0, return(["wit",0,[]]));
    my(smax=sqrtint(X*vmax+c));
    foreach(rts, r, my(s=r); while(s<=smax, my(v=(s^2-c)/X); if(v>0, cand++; if(issquare(X2*v+c), listput(hits,v))); s+=X));
    return(["A",cand,Vec(hits)]));
  fa=tryfactor(X2, secs);
  if(fa!=0, rts=allroots(c, fa); if(#rts==0, return(["wit",0,[]]));
    my(tmax=sqrtint(X2*vmax+c)); if(tmax\X2>200000, return(["open",0,[]]));
    foreach(rts, r, my(t=r); while(t<=tmax, my(v=(t^2-c)/X2); if(v>0, cand++; if(issquare(X*v+c), listput(hits,v))); t+=X2));
    return(["B",cand,Vec(hits)]));
  ["open",0,[]];
}
