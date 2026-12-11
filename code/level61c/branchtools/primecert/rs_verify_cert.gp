\\ rs_verify_cert.gp : re-check of the root-search certificates rs/cert_<k>.txt in which every primality claim comes
\\ from the certificates primecert/pc_<k>.txt, checked by pc_lib.gp (primes >= 2^32), or from trial division by the
\\ primes below 2^16 of pc_lib.gp (primes < 2^32).  No isprime / ispseudoprime / primecert / primecertisvalid /
\\ kronecker / sqrt(Mod) / factor: Euler's criterion for quadratic characters, Tonelli-Shanks for local roots (the
\\ root is checked), a Hensel step for prime powers, CRT by idempotents.  Same checks as ../rs_verify.gp, plus: every
\\ prime of every core is checked by trial division.
\\ Variables: FILE (cores rs/chunk_<k>.txt), CERT, OPEN, PC (primecert/pc_<k>.txt).  Prints VERIFIED or problems.
default(nbthreads,1);
\\ pc_lib.gp must have been read before (the driver does it)
vc_prime(p) = if(p<2, 0, p<PC_TD, pc_td(p), setsearch(VC_S,p)>0);
\\ Euler's criterion; p an odd proven prime, p does not divide c: returns 1 or -1
vc_chi(c,p) = { my(z=Mod(c,p)^((p-1)/2)); if(z==1, 1, z==-1, -1, error("Euler criterion: neither 1 nor -1")); }
\\ Tonelli-Shanks; p odd proven prime, c a quadratic residue mod p; returns x with x^2 = c mod p (checked)
vc_sqrt(c,p) = { my(q=p-1, e=0, z, n=2, m, cc, t, R, b, i);
  c%=p; while(q%2==0, q/=2; e++);
  while(vc_chi(n,p)!=-1, n++); z=Mod(n,p)^q;
  m=e; cc=z; t=Mod(c,p)^q; R=Mod(c,p)^((q+1)/2);
  while(t!=1, i=0; b=t; while(b!=1, b=b^2; i++; if(i>=m, error("Tonelli-Shanks")));
    b=cc^(2^(m-i-1)); m=i; cc=b^2; t=t*cc; R=R*b);
  R=lift(R); if((R^2-c)%p, error("bad root")); R; }
v_enum(X, pe, X2, c, ymax) = {
  my(k=#pe, q=vector(k), r=vector(k), e=vector(k), P=1, cand=0, hits=0, smax=sqrtint(X*ymax+c));
  for(i=1,k, my(p=pe[i][1], x);
    if(!vc_prime(p) || p==2 || c%p==0, return(-1));
    if(vc_chi(c,p)!=1, return(-1));
    x=vc_sqrt(c,p); q[i]=p;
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
{ my(t0=getabstime(), pc=pc_check_file(PC), V=readvec(FILE), C=readvec(CERT), O=readvec(OPEN), bad=pc[5], seen=vector(#V),
     no=0, nw=0, nr=0, io=1, used=0, ncp=0);
  VC_S=pc[1];
  for(i=1,#V, foreach(V[i], p, ncp++; if(!(p<PC_TD && pc_td(p)), bad++; print("PROBLEM core prime ",i," ",p); break)));
  for(k=1,#C, my(i=C[k][1], Mv=C[k][2], st=C[k][3], ce=C[k][4], M, F, A, B, XX);
    if(i<1 || i>#V || Mv!=V[i] || seen[i], bad++; print("PROBLEM index ",i); next); seen[i]=1;
    M=vecprod(Mv); F=sum(j=1,#Mv,M/Mv[j]); A=F+2*M; B=F-2*M; XX=[A,B];
    if(B<=0, bad++; print("PROBLEM B<=0 ",i); next);
    if(st=="wit", my(p=ce[2]); nw++; used+=(p>=PC_TD);
        if(!(p>2 && vc_prime(p) && XX[ce[1]]%p==0 && M%p && vc_chi(M,p)==-1), bad++; print("PROBLEM witness ",i)),
      st=="A" || st=="B", my(sd=ce[1], r); nr++;
        foreach(ce[2], z, used+=(z[1]>=PC_TD));
        if((st=="A")!=(sd==1), bad++; print("PROBLEM side ",i));
        r=iferr(v_enum(XX[sd], ce[2], XX[3-sd], M, M), E, print("  ",E); -1);
        if(r===-1 || r[2]!=0 || r[1]!=C[k][5], bad++; print("PROBLEM enumeration ",i," ",r)),
      bad++; print("PROBLEM status ",i)));
  for(i=1,#V, if(!seen[i], no++; if(io>#O || O[io]!=V[i], bad++; print("PROBLEM open list at ",i)); io++));
  if(no!=#O, bad++; print("PROBLEM open count"));
  print("primecert blocks ",pc[2]," proven ",#pc[1]," (E ",pc[3],", L ",pc[4],")  large primes used ",used,
        "  core primes ",ncp,"  cores ",#V,"  closed ",#C," (witness ",nw,", roots ",nr,")  open ",#O,
        "  problems ",bad,"  ms ",getabstime()-t0);
  if(bad==0, print("VERIFIED")); }
quit
