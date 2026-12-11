\\ chkh.gp : chk.gp of branch157 with the branch prime as a variable.  Variables: FILE (cores.txt), H, PH (the prime
\\ before H).  Reads vt_lines.txt (mitm vt) and win.txt (mitm win).  (1) the per-prime conditions (C1)/(C4) from the
\\ definitions; (2) the windows of every core at 90 digits; (3) the wheel candidates of core 0 up to 2e8.
{
V=readvec("vt_lines.txt"); bad=0; tot=0; pass=0;
for(i=1,#V, my(pr=V[i][1], Z=V[i][2], bits=V[i][3], M=vecprod(pr), a=vecprod(Z), b0=M/a, Fa=sum(k=1,#Z,a/Z[k]), Zc=setminus(Set(pr),Set(Z)), Fb=sum(k=1,#Zc,b0/Zc[k]));
  for(k=1,#pr, my(p=pr[k], ok);
    if(a%p, ok=(Fa%p==0), ok=0; for(y=1,p-1, if((Fa-b0*y)%p==0 && (Fb*y+b0-a)%p==0, ok=1; break)));
    tot++; pass+=ok; if(ok!=bits[k], bad++)));
print("VT lines ",#V," conditions ",tot," pass ",pass," mismatches ",bad);
}
rm(s)=(s-sqrt(s^2-4))/2;
rp(s)=(s+sqrt(s^2-4))/2;
{
default(realprecision,90);
W=readvec("win.txt"); V=readvec(FILE); k=0; bad=0; maxslack=0; T=2^62; minw=10^30; maxw=0;
for(i=1,#V, my(L=V[i]); if(!vecsearch(L,PH)||vecsearch(L,H), next); k++;
  my(S=sum(j=1,#L,1/L[j]), S2=S+1/(2*10^12), w=W[k]);
  if(w[1]!=k, error("id"));
  my(a1=floor(rm(S2)*T)-60, a2=ceil(rm(S)*T), a3=floor(rp(S)*T)-60, a4=ceil(rp(S2)*T));
  if(w[2]>a1 || w[3]<a2 || w[4]>a3 || w[5]<a4, bad++);
  maxslack=max(maxslack, max(max(a1-w[2], w[3]-a2), max(a3-w[4], w[5]-a4)));
  minw=min(minw,w[3]-w[2]); maxw=max(maxw,w[3]-w[2]));
if(k!=#V || k!=#W, bad++);
print("WIN cores ",k," of ",#V," not-covering ",bad," max slack (units) ",maxslack," window width min 2^",precision(log(minw)/log(2),9)," max 2^",precision(log(maxw)/log(2),9));
}
{
L=V[1]; if(!vecsearch(L,PH)||vecsearch(L,H),error("not this branch"));
M=vecprod(L); F=sum(k=1,#L,M/L[k]); A=F+2*M;
y8=0; forstep(y=1,7,2, if((y*A+M)%8==1, y8=y));
cnt=0; s=0; c53=0; c61=0;
forstep(y=y8, 2*10^8, 8, my(ok=1); forprime(p=3,43, if(kronecker(y,p)!=kronecker(A,p), ok=0; break));
  if(ok, cnt++; s+=y; my(ok2=1); forprime(p=47,53, if(kronecker(y,p)!=kronecker(A,p), ok2=0; break));
    if(ok2, c53++; forprime(p=59,61, if(kronecker(y,p)!=kronecker(A,p), ok2=0; break)); if(ok2, c61++))));
print("GPWHEEL y8 ",y8," cand ",cnt," sum ",s," p1 ",c53," p2 ",c61);
}
quit
