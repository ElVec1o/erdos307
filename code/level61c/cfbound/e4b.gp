\\ e4b.gp : independent recheck of CF1 (e4.gp) with EXACT integer continued fractions of the quadratic
\\ irrational roots r = (F +- sqrt(F^2-4W^2))/(2W); no floating point anywhere.
default(parisize, 200000000);
C = primes(39);
dv(q) = my(f=factor(q)); sum(i=1,#f~, f[i,2]*q/f[i,1]);
\\ CF of (P+sqrt(D))/Q, Q | D-P^2, D not a square; returns convergents with denominator <= qmax
scan(P,D,Q,qmax,Wp,F) = {
  my(s=sqrtint(D), p0=0, p1=1, q0=1, q1=0, nd=0, nh=0, ni=0, a);
  while(1,
    a = if(Q>0, (P+s)\Q, floor((P+s+1)/Q));
    [p0,p1] = [p1, a*p1+p0]; [q0,q1] = [q1, a*q1+q0];
    if(q1 > qmax, break);
    if(Wp%q1==0, nd++; if(q1>1 && p1==dv(q1), nh++;
      my(g=Wp/q1, gn=F-g*p1, g1, Dt, u, v);
      if(gn%q1, error("g1 not integral")); g1=gn/q1; Dt=g*q1-g1*p1;
      if(Dt!=0 && (q1^2+g*p1)%Dt==0 && (g^2+g1*q1)%Dt==0, ni++; print("INTEGRAL ",q1))));
    P = a*Q-P; Q = (D-P^2)/Q);
  [nd,nh,ni];
}
fam = readvec("fam_alive.txt"); T=[0,0,0];
{for(f=1,#fam, my(W=concat(C,fam[f]), Wp=vecprod(W), F=sum(i=1,#W,Wp/W[i]), D=F^2-4*Wp^2, qm=sqrtint(Wp));
  if(#W!=59 || issquare(D), error("family ",f));
  T += scan(F,D,2*Wp,qm,Wp,F) + scan(-F,D,-2*Wp,qm,Wp,F));
print("e4b families ",#fam,"  q|W convergents ",T[1],"  hits p=q' ",T[2],"  integral splits ",T[3]);}
quit;
