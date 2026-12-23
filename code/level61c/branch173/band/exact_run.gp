chk(fam, nm)={my(W=readvec(Str("gate/w",fam,".txt"))[1], n=#W, L=readstr(Str("out2/",nm,".res")), no=0, sa=0, sb=0, hit=0, surv=0);
 foreach(L, s, my(t=strsplit(s," "), typ, m, h=t[1]);
  if(h=="SURV" || h=="SAMESURV", surv++; print("SURVLINE ",nm," ",s); next);
  if(h=="NOFLOAT", typ=0; m=eval(t[3]),
   if(h=="SAMENOFLOAT", typ=if(t[2]=="A",1,2); m=eval(t[4]), next));
  my(D=1,Dp=1,N=0,Np=0);
  for(k=1,n, if(bittest(m,k-1), D*=W[k], Dp*=W[k]));
  for(k=1,n, if(bittest(m,k-1), N+=D/W[k], Np+=Dp/W[k]));
  my(De=D*Dp-N*Np);
  if(typ==0, no++; if(De>0 && (Np*D+Dp^2)%De==0, hit++; print("HIT opp ",nm," mask ",m)),
   typ==1, sa++; if(Np%D==0 && De%(D^2)==0, my(P=Np/D, S=De/D^2, d=S^2-4*P); if(issquare(d), hit++; print("HIT sameA ",nm," mask ",m))),
   sb++; if(N%Dp==0 && De%(Dp^2)==0, my(P=N/Dp, S=De/Dp^2, d=S^2-4*P); if(issquare(d), hit++; print("HIT sameB ",nm," mask ",m)))));
 print("DONE ",nm," opp ",no," sameA ",sa," sameB ",sb," hits ",hit," surv ",surv);}
for(f=2,3, for(j=0,63, chk(f, Str("W",f,"_",j)))); print("ALLDONE"); quit
