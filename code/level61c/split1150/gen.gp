\\ random mass-consistent configurations (F, R, r): sigma(F)(sigma(R)+1/r) <= 1 <= (sigma(F)+1/Z0)(sigma(R)+1/r)
\\ the random walk uses real arithmetic; the final test is in exact rationals
Z0=10^9; setrand(20261209);
sig(v)=sum(i=1,#v,1/v[i]);
pool=primes([5,300]);
one()={ my(F,s,t,av,R,sR,tries,r,ok=0);
  while(!ok,
    F=if(random(2),[2,3],[2,5,7]);
    while(#F<10, my(p=pool[random(#pool)+1]); if(!setsearch(Set(F),p), F=concat(F,[p])));
    if(random(3)==0, F[10]=nextprime(300+random(3700)));
    F=vecsort(F); if(#Set(F)<10 || F[10]>4095, next);
    s=sig(F); if(s<93/100||s>107/100,next); t=1./s;
    av=select(p->!setsearch(Set(F),p), primes([3,1500]));
    R=av[1..49]; sR=1.*sig(R); if(sR<=t-25e-6, next);
    tries=0;
    while(sR>=t-1e-9 && tries<200000, tries++;
      my(i=random(49)+1,p=av[random(#av)+1],s2); if(setsearch(Set(R),p),next);
      s2=sR-1./R[i]+1./p; if(s2<sR && s2>t-25e-6, R[i]=p; sR=s2));
    if(sR>=t-1e-9, next);
    R=vecsort(R); if(#Set(R)<49,next);
    r=ceil(1/(1/s-sig(R))); if(r<40000||r>=2^30, next);
    if(s*(sig(R)+1/r)<=1 && (s+1/Z0)*(sig(R)+1/r)>=1, ok=1));
  print(strjoin(apply(x->Str(x),F),","),";",strjoin(apply(x->Str(x),R),","),";",r) }
for(i=1,400,one());
quit
