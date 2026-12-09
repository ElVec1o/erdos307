V=readvec(FILE); L=V[1]; if(!vecsearch(L,139)||vecsearch(L,149),error("not h=149"));
M=vecprod(L); F=sum(k=1,#L,M/L[k]); A=F+2*M; B=F-2*M;
y8=0; forstep(y=1,7,2, if((y*A+M)%8==1, y8=y));
cnt=0; s=0; c53=0; c61=0; call=0;
forstep(y=y8, 2*10^8, 8, ok=1; forprime(p=3,43, if(kronecker(y,p)!=kronecker(A,p), ok=0; break)); if(ok, cnt++; s+=y;
  ok2=1; forprime(p=47,53, if(kronecker(y,p)!=kronecker(A,p), ok2=0; break)); if(ok2, c53++;
  forprime(p=59,61, if(kronecker(y,p)!=kronecker(A,p), ok2=0; break)); if(ok2, c61++))));
print("GP core 0 y8 ",y8," lim 2e8: cand ",cnt," sum ",s," p1 ",c53," p2 ",c61);
quit
