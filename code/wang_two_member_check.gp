\\ Independent exact check (PARI/GP) of the numerical claims in H. Wang, "Two-member sides in
\\ Erdos problem #307", unpublished note, 13 December 2026 (Proposition: k >= 1416).
\\ Run: nice -n 19 gp -q wang_two_member_check.gp   (about 1 s, 1 core, small memory)
\\ Checks: the continued fraction of S_1412, the fifteen inequalities of Sections 1 and 4,
\\ the sharpness of the thresholds r = 71,62,52,39,18, the exponent table of Section 4 and
\\ the recursion g -> 6 + 3g of Section 5. It checks numbers only; the logic is the note's.
P=select(p->p>2,primes(1700)); P=P[1..1500];
S=vector(1501); S[1]=0; for(i=1,1500,S[i+1]=S[i]+1/P[i]);
s(n)=S[n+1];
N=1412; M=prod(i=1,N,P[i]);
print("p_N=",P[N]," digits M=",#digits(M)," denominator of S_N is M: ",denominator(s(N))==M);
cf=contfrac(s(N)); print("partial quotients (with a0): ",#cf,"  maximum: ",vecmax(cf));
L=2-1/10^8; T=6*10^6;
print("S8+1/2<3/2: ",1/2+s(8)<3/2,"  S9<6/5: ",s(9)<6/5);
print("2*prod9>1e9: ",2*prod(i=1,9,P[i])>10^9,"  prod10>4e8: ",prod(i=1,10,P[i])>4*10^8);
print("1/2+S1415<3-9e-9: ",1/2+s(1415)<3-9/10^9);
print("S1416-1/2500+1/2500^2<L: ",s(1416)-1/2500+1/2500^2<L);
print("S1411+5/T<L: ",s(1411)+5/T<L);
jr=[71,62,52,39,18];
for(j=0,4,r=jr[j+1]; ub=s(N-r)+s(1416-j+r)-s(N)+j/T; print("j=",j," r=",r," passes: ",ub<L,"  r-1 fails: ",!(s(N-(r-1))+s(1416-j+r-1)-s(N)+j/T<L)));
print("exceptional-prime claims: ",s(1411)+3/50000+2/T<L," ",s(1411)+2/32000+3/T<L," ",s(N-35)+s(N+35)-s(N)+1/16000+3/T<L," ",s(1411)+1/16000+4/T<L);
tab=[[0,286,804],[1,286,804],[2,208,462],[3,155,320],[4,70,141]];
for(i=1,5,j=tab[i][1];e=tab[i][2];f=tab[i][3]; g=f+200*max(0,j-2); for(t=1,min(j,2),g=6+3*g); print("row j=",j,": 6+2e+g_final=",6+2*e+g," <= 5040: ",6+2*e+g<=5040));
b=P[N]; Tt=T;
print("H,X exponents: ",[ceil(70*log(b)/log(10)),ceil(70*log(b)/log(10)+74*log(Tt)/log(10)),ceil(51*log(b)/log(10)),ceil(51*log(b)/log(10)+51*log(50000)/log(10)+2*log(Tt)/log(10)),ceil(38*log(b)/log(10)),ceil(max(34*log(b)/log(10)+34*log(32000)/log(10)+log(Tt)/log(10),38*log(b)/log(10)+39*log(16000)/log(10))),ceil(17*log(b)/log(10)),ceil(17*log(b*16000)/log(10))]);
