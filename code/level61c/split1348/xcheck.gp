\\ xcheck.gp (split1348): independent GP recount, on sampled one-tail families, of the convergents examined by cf1
\\ (exact integer CF of (F +- sqrt(F^2-4W^2))/(2W) as in cfbound/e4b.gp).  Input lines (from cf1 dumpsample):
\\   [X (21 primes > 167)] | M | conv=.. stages=[s0,..,s7]
\\ For each family: number of convergents with q <= M (both roots), and the number with q even, q | W, omega(q) = 12,
\\ p = q' (stage >= 3 of cf1); these must equal conv and s3+s4+s5+s6 of cf1 (weak_all mode: every convergent tested).
C = primes(39);
dv(q) = my(f=factor(q)); sum(i=1,#f~, f[i,2]*q/f[i,1]);
scan(P,D,Q,qmax,Wp) = {
  my(s=sqrtint(D), p0=0, p1=1, q0=1, q1=0, nc=0, nd=0, n2=0, a);
  while(1,
    a = if(Q>0, (P+s)\Q, floor((P+s+1)/Q));
    [p0,p1] = [p1, a*p1+p0]; [q0,q1] = [q1, a*q1+q0];
    if(q1 > qmax, break);
    nc++;
    if(q1%2==0 && Wp%q1==0, n2++; if(omega(q1)==12 && p1==dv(q1), nd++));
    P = a*Q-P; Q = (D-P^2)/Q);
  [nc,n2,nd];
}
L = readstr("dev/sample_dump.txt"); bad = 0; T = [0,0,0];
{for(i=1,#L, my(fs=strsplit(L[i]," | "), X=eval(fs[1]), M=eval(fs[2]), W=concat(C,X), Wp=vecprod(W), F=sum(j=1,#W,Wp/W[j]),
   D=F^2-4*Wp^2, r, rest=fs[3], cv, st);
  r = scan(F,D,2*Wp,M,Wp) + scan(-F,D,-2*Wp,M,Wp); T += r;
  cv = eval(strsplit(strsplit(rest," ")[1],"=")[2]); st = eval(strsplit(rest,"stages=")[2]);
  if(cv != r[1] || st[4]+st[5]+st[6]+st[7] != r[3] || st[3]+st[4]+st[5]+st[6]+st[7] != r[2], bad++; print("MISMATCH line ",i," gp=",r," cf1 conv=",cv," stages=",st)));
print("XCHECK families ",#L,"  convergents (q <= M) ",T[1],"  even q | W ",T[2],"  with omega=12 and p=q' ",T[3],"  mismatches ",bad);}
quit;
