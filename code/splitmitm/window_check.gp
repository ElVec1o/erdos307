default(realprecision,80);
{my(f=fileopen("w.txt"),s,tau=2.^-40,n=0,mind=10.,bad1=0,bad2=0,w1=10^30,w2=10^30,l1=List(),l2=List());
 while(s=filereadstr(f), my(v=eval(s),S=v[6],sig=sum(i=1,#S,1/S[i]),d0,x0,xt,need_lo,need_hi,m1,m2);
  n++; mind=min(mind,sig-2.); d0=sig*sig-4; x0=(sig-sqrt(d0*1.))/2; xt=(sig-sqrt(d0*1.+4*tau))/2;
  need_lo=floor(xt*2^62)-59; need_hi=ceil(x0*2^62);
  m1=min(need_lo-v[2], v[3]-need_hi); m2=min(need_lo-v[4], v[5]-need_hi);
  w1=min(w1,m1); w2=min(w2,m2);
  if(m1<0,bad1++; listput(l1,v[1])); if(m2<0,bad2++; listput(l2,v[1])));
 print("bases ",n,"  min Sigma-2 = ",precision(mind,19));
 print("split_mitm: uncovered bases ",bad1,"  worst slack (units 2^-62) ",w1);
 print("stageA2:    uncovered bases ",bad2,"  worst slack ",w2);
 write("bad1.txt",Vec(l1)); write("bad2.txt",Vec(l2));}
