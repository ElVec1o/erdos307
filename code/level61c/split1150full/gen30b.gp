\\ gen30b.gp (split1150full): random mass-consistent configurations for the HP=30 trace test of tail7, of the kind
\\ that HP=12 never met: F = F0 u {T} with T a prime in (3000, 2^30), Q = 50 primes <= 3000 and no tail of Q.
\\ (By the mass bound a prime of F above 3000 forces every prime of Q to be <= 3000.)  Condition, exact:
\\     sigma(F) sigma(Q) <= 1 <= (sigma(F) + 1/Z0) sigma(Q),   Z0 = 10^9.
\\ Output in the trace format of tail7: F (10 primes) ; Q (50 primes) ; 1
\\ usage: echo "NGEN=400; read(\"gen30b.gp\")" | gp -q > trace30b.txt
Z0=10^9; setrand(20261212);
sig(v)=sum(i=1,#v,1/v[i]);
pool=primes([280,3000]); P59=primes(59);
one()={ my(W,S,F0,Q,s,sq,d,dst,T,F,ok=0,it);
  while(!ok,
    W=P59; for(j=1,random(4), my(i=2+random(58),p=pool[random(#pool)+1]); if(!setsearch(Set(W),p), W[i]=p));
    W=vecsort(W); if(#Set(W)<59, next); S=sig(W); if(S<=2-1/4000, next);
    my(o=W[2..59], perm=numtoperm(58,random(58!)));
    F0=concat([2],vector(8,j,o[perm[j]])); Q=vector(50,j,o[perm[8+j]]);
    s=1.*sig(F0); sq=1.*sig(Q);
    dst=10^(-8+random(45*10^5)/10^6);      \\ target delta, log-uniform in (1e-8, 3e-4)
    d=1/sq-s;
    for(it=1,20000,
      my(i=2+random(8),j=1+random(50),s2,q2,d2);
      s2=s-1./F0[i]+1./Q[j]; q2=sq-1./Q[j]+1./F0[i]; d2=1/q2-s2;
      if(d2>0 && abs(log(d2/dst))<abs(log(max(d,1e-30)/dst)) || (d<=0 && d2>d),
        my(x=F0[i]); F0[i]=Q[j]; Q[j]=x; s=s2; sq=q2; d=d2));
    if(d<=0, next);
    F0=vecsort(F0); Q=vecsort(Q);
    d=1/sig(Q)-sig(F0); if(d<=0, next);
    T=nextprime(ceil(1/d)); if(T<=3000 || T>2^30, next);
    F=vecsort(concat(F0,[T]));
    if(sig(F)*sig(Q)<=1 && (sig(F)+1/Z0)*sig(Q)>=1, ok=1));
  print(strjoin(apply(x->Str(x),F),","),";",strjoin(apply(x->Str(x),Q),","),";1") }
for(i=1,NGEN,one());
quit
