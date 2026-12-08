default(realprecision,80);
{my(bad=readvec("bad2.txt")[1], B=Set(bad), f=fileopen("w.txt"), s, tau=2.^-40);
 while(s=filereadstr(f), my(v=eval(s),S=v[6],sig,d0,x0,xt);
  if(setsearch(B,v[1]), sig=sum(i=1,#S,1/S[i]); d0=sig*sig-4; x0=(sig-sqrt(d0*1.))/2; xt=(sig-sqrt(d0*1.+4*tau))/2;
   my(line=Str(v[1]," ",floor(xt*2^62)-128," ",ceil(x0*2^62)+64)); for(i=1,#S,line=Str(line," ",S[i])); write("bad_exact.txt",line)));}
