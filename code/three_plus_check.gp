\\ Check of the numerical claims for prop:threeplus (A = 6g, B = 5g+6, every prime of B is >= 7).
\\ Method: H. Wang's rational comparison (Two-member sides, 13 Dec 2026) adapted to the target 6/5.
\\ Run: nice -n 19 gp -q three_plus_check.gp   (a few seconds, one core)
\\ All sums of reciprocals are exact rationals. Logarithms carry a margin of tens of units, so floats suffice there.
default(realprecision,60);
Q=select(p->p>=7, primes(3000)); \\ the primes >= 7
Sx=vector(#Q); s=0; for(i=1,#Q, s+=1/Q[i]; Sx[i]=s);
S(n)=if(n==0,0,Sx[n]);                       \\ exact rational
l10(x)=log(x)/log(10);
t=6/5; N=205; K0=207; T=10^6; L=t-10^(-80);
print("1. S_204 < 6/5 - 6.7e-4: ",S(204)<t-67/10^5,"   S_205 > 6/5: ",S(205)>t,"   p_205 = ",Q[205]);
M=prod(i=1,N,Q[i]); logM=l10(M); print("2. M = prod of the first 205 primes >= 7 has ",#digits(M)," digits; log10 M = ",logM);
cf=contfrac(S(N)); mx=vecmax(cf); print("3. continued fraction of S_205: ",#cf," terms, max partial quotient ",mx,"  -> c = ",mx+2," <= 1400: ",mx+2<=1400);
print("4. mass: S(204)+3/T < L: ",S(204)+3/T<L,"  (so j<=2 when k<=207)");
{ for(j=0,2,
   r=1; while(S(N-r)+S(K0-j+r)-S(N)+j/T>=L, r++); hmax=r-1; worst=-1;
   for(h=0,hmax,
     c=K0-j-N+h; e=h*l10(Q[N]); f=e+c*l10(T)+l10(5); g=f; for(i=1,j, g=5+3*g);
     bd=5+2*e+g; if(bd>worst, worst=bd));
   print("5. j=",j,": omission threshold r=",r," (h <= ",hmax,"), worst exponent 5+2e+g_final = ",worst," < log10 M = ",logM,"  : ",worst<logM-1));
}
print("6. recursion constants used: q < 10 c D^2 <= 10^4.2 D^2, D_new < 10^5 D^3 (g -> 5+3g); M < 36 c H^2 D <= 10^5 H^2 D");
print("7. other cases of prop:three: p=5,7,11 counts 262,1846,479 and p>=13: 207 (from the proof of prop:three) -> after parity all >= 208");
