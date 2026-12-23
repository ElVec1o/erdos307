\\ Exact big-integer check of every NOFLOAT / SAMENOFLOAT dump line in band/out2/*.res.
\\ For mask m: Z = {W[k+1] : bit k of m}, Z' = rest. D,N,D',N' exact, Delta = D*D' - N*N'.
\\ NOFLOAT (opposite sides): integral tails need Delta | N'*D + D'^2 (equivalently Delta | N*D' + D^2). HIT if so.
\\ SAMENOFLOAT A (tails with Z): needs D | N', then uy = N'/D, u+y = Delta/D^2 with integer roots. HIT if so.
\\ SAMENOFLOAT B (tails with Z'): needs D' | N, uy = N/D', u+y = Delta/D'^2 with integer roots. HIT if so.
chk(fam, nm)={my(W=readvec(Str("gate/w",fam,".txt"))[1], n=#W, L=readstr(Str("out2/",nm,".res")), no=0, sa=0, sb=0, hit=0, surv=0);
 foreach(L, s, my(t, typ, m);
  if(#s<9, next);
  if(s[1..4]=="SURV" || s[1..8]=="SAMESURV", surv++; print("SURVLINE ",nm," ",s); next);
  if(s[1..9]=="NOFLOAT m", typ=0; t=strsplit(s," "); m=eval(t[3]),
   if(s[1..14]=="SAMENOFLOAT A ", typ=1; t=strsplit(s," "); m=eval(t[4]),
    if(s[1..14]=="SAMENOFLOAT B ", typ=2; t=strsplit(s," "); m=eval(t[4]), next)));
  my(D=1,Dp=1,N=0,Np=0);
  for(k=1,n, if(bittest(m,k-1), D*=W[k], Dp*=W[k]));
  for(k=1,n, if(bittest(m,k-1), N+=D/W[k], Np+=Dp/W[k]));
  my(De=D*Dp-N*Np);
  if(typ==0, no++; if(De>0 && (Np*D+Dp^2)%De==0, hit++; print("HIT opp ",nm," mask ",m)),
   typ==1, sa++; if(Np%D==0 && De%(D^2)==0, my(P=Np/D, S=De/D^2, d=S^2-4*P); if(issquare(d), hit++; print("HIT sameA ",nm," mask ",m))),
   sb++; if(N%Dp==0 && De%(Dp^2)==0, my(P=N/Dp, S=De/Dp^2, d=S^2-4*P); if(issquare(d), hit++; print("HIT sameB ",nm," mask ",m)))));
 print("DONE ",nm," opp ",no," sameA ",sa," sameB ",sb," hits ",hit," surv ",surv);}
for(f=2,3, for(j=0,63, my(nm=Str("W",f,"_",j)); if(fileexists(Str("out2/",nm,".res")), chk(f,nm))));
print("ALLDONE");
quit
