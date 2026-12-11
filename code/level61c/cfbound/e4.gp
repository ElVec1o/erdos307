\\ e4.gp : continued-fraction lemmas on real data.
\\ CF1 (family level). a = g u, b = h v, h <= g (h^2 <= W). x = sigma(g), y = sigma(h), x + y = S = F/W.
\\   y(S - y) - 1 = -theta, theta = g/(hv) + h/(gu) - 1/(uv), so |y - r| <= theta/Delta0 for a root r of Y^2 - S Y + 1, Delta0 = sqrt(S^2-4).
\\   h/(gu) = 1/(v sigma(b)), sigma(b) > 1/2.13.  If v > 6.3 W / Delta0 then 2 h^2 theta < Delta0 and h'/h is a convergent of r (Legendre).
\\   Test: for every live family and both roots, every convergent p/q with q <= sqrt(W): q | W and p = q' ?
\\ CF2 (tooth level). Tooth u on the side of g. S_u = S + 1/u, roots r of Y^2 - S_u Y + 1, |y - r| <= h/(g u Delta_u).
\\   If 2 h^4 < Delta_u W u then h'/h is a convergent of r.  Test on 3 families x 300 teeth, q up to (Delta_u W u/2)^(1/4).
default(parisize, 400000000);
default(realprecision, 320);
C = primes(39);
ad(v) = my(P=vecprod(v)); sum(i=1,#v,P/v[i]);
adn(q) = my(f=factor(q,2000)); if(q==1, return(0)); sum(i=1,matsize(f)[1], f[i,2]*q/f[i,1]);
\\ convergents of the real r with denominators <= qmax ; returns [count of q | Wp, count of hits p = q'], prints hits
cfscan(r, qmax, Wp, tag, F=0) = {
  my(cf=contfrac(r,,260), M=contfracpnqn(cf,#cf-1), nd=0, nh=0, last=0);
  for(k=1,matsize(M)[2], my(p=M[1,k], q=M[2,k]); last=q; if(q>qmax, break);
    if(Wp%q==0, nd++; if(q>1 && p==adn(q), nh++; if(F, my(g=Wp/q, g1=(F-g*p)/q, D=g*q-g1*p); if(denominator(g1)>1, error("g1")); if(D>0 && (q^2+g*p)%D==0 && (g^2+g1*q)%D==0, NINT++; print("  INTEGRAL SPLIT ",tag," h=",q)), print("  HIT ",tag," q=",q)))));
  if(last<=qmax, error("continued fraction too short"));
  [nd,nh];
}
NINT=0;
fam = readvec("fam_alive.txt");
{ my(nd=0, nh=0, mx=0., mn=1e300, dmax=0);
for(f=1,#fam, my(W=concat(C,fam[f]), Wp=vecprod(W), F=ad(W), dl=sqrt(F^2-4*Wp^2), qm=sqrtint(Wp));
  if(#W!=59 || F<=2*Wp, error("family ",f));
  foreach([(F+dl)/(2*Wp),(F-dl)/(2*Wp)], r, my(z=cfscan(r,qm,Wp,Str("family ",f),F)); nd+=z[1]; nh+=z[2]; dmax=max(dmax,z[1]));
  my(bd=13.5*Wp/(dl/Wp)); mx=max(mx,bd); mn=min(mn,bd));
print("CF1: families ",#fam,"  convergents with q | W (q<=sqrt W), total ",nd,", max per root ",dmax,"  hits (p = q') ",nh);
print("CF1: resulting bound max(u,v) <= 13.5 W/Delta0 ranges over families from 10^",precision(log(mn)/log(10),9)," to 10^",precision(log(mx)/log(10),9));
}
{ my(nd=0, nh=0, nt=0, qlo=1e300, qhi=0.);
foreach([1,10000,25000], f, my(W=concat(C,fam[f]), Wp=vecprod(W), F=ad(W), u=vecmax(W));
  for(i=1,300, u=nextprime(u+1); my(Fu=F*u+Wp, Wu=Wp*u, dl=sqrt(Fu^2-4*Wu^2), qm=sqrtnint(floor(dl/Wu*Wp*u/2),4));
    nt++; qlo=min(qlo,qm); qhi=max(qhi,qm);
    foreach([(Fu+dl)/(2*Wu),(Fu-dl)/(2*Wu)], r, my(z=cfscan(r,qm,Wp,Str("family ",f," tooth ",u),F)); nd+=z[1]; nh+=z[2])));
print("CF2: (family, tooth) pairs ",nt,"  q range up to 10^",precision(log(qlo)/log(10),9),"..10^",precision(log(qhi)/log(10),9),"  convergents with q | W ",nd,"  hits ",nh);
}
{ my(W=concat(C,fam[1]), Wp=vecprod(W), q=2*3*5*7*173*283, z=cfscan(adn(q)/q+1e-60, 10^20, Wp, "CONTROL (planted, expected)")); print("candidate splits tested exactly by Cramer: integral ",NINT);
print("control: planted convergent found = ",z[2]==1); }
quit;
