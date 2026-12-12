\\ cand30.gp (split1150full, regime (i)): exact treatment of the flagged leaves of tail7 run with HP=30 (every prime
\\ of P other than z, and every prime of Q, is at most 2^30).  Same tests as ../split1150/cand.gp, with the cap 4095
\\ on the unknown primes of F replaced by 2^30 and the rule "at most one prime of U other than z exceeds 3000"
\\ applied jointly to the unknown part T of F and the unknown part I of Q.
\\ A flagged leaf has ONE possible value of D(I) (complete core, line C0) or of (Y, X^2) (incomplete core, line C1).
\\ Facts used: primes of T and I exceed B; at most two primes of U exceed 3000 and z is one of them
\\ (S(58 smallest primes) + 3/3001 < 2), so at most one prime of T u I exceeds 3000; every prime of T u I is <= 2^30.
\\ input: cand_in.gp (from mkcand.sh); output: one CANDCHK line, SURVIVOR lines if any.
if(sum(i=1,58,1/prime(i))+3/3001>=2,error("H58"));
HB=2^30; HPC=2^30; st=vector(9); SURV=List();
\\ is rho a product of exactly tq distinct primes > B, at most `big` of them above 3000 (those <= 2^30)?  factor list or 0
splitI(rho,B,tq,big)={ my(f=List(),c=rho); forprime(p=B+1,3000, if(c%p==0, c\=p; if(c%p==0,return(0)); listput(f,p)));
  if(#f==tq, return(if(c==1,Vec(f),0)));
  if(big && #f==tq-1 && c>3000 && c>B && c<=HB && isprime(c), return(concat(Vec(f),[c])));
  0 };
fin(S,K,I,tag)={ my(F=S,d=vecprod(F),n=sum(j=1,#F,d/F[j]),Q=concat(K,I),DQ=vecprod(Q),NQ=sum(j=1,#Q,DQ/Q[j]),z);
  \\ D(Q) = n z + d and N(Q) = d z
  if((DQ-d)%n!=0, st[5]++; return);
  z=(DQ-d)/n; if(NQ!=d*z, st[6]++; return);
  st[7]++; listput(SURV,[tag,S,K,I,z]) };
C0(tq,B,S,K,rho)={ my(I); st[1]++; I=splitI(rho,B,tq,1); if(I===0, st[2]++; return); fin(S,K,I,"C0") };
\\ X = D(T): tp distinct primes > B, <= 2^30, at most one above 3000
splitT(X,B,tp)={ my(f=List(),c=X); forprime(p=2,3000, if(c%p==0, if(p<=B,return(0)); c\=p; if(c%p==0,return(0)); listput(f,p)));
  if(c==1, return(if(#f==tp,[Vec(f),1],0)));
  if(#f==tp-1 && c>B && c<=HPC && isprime(c), return([concat(Vec(f),[c]),0]));
  0 };
C1(tp,tq,i,S,K,r,t)={ my(B=max(vecmax(S),vecmax(K)),X,sp,T,dS,nS,n,I,dI); st[3]++;
  if(!issquare(t,&X), st[4]++; return);
  sp=splitT(X,B,tp); if(sp===0, st[4]++; return);
  T=sp[1]; dS=vecprod(S); nS=sum(j=1,#S,dS/S[j]); n=nS*X+dS*sum(j=1,tp,X/T[j]);
  if(r%n!=0, st[4]++; return); dI=r/n;
  I=splitI(dI,B,tq,sp[2]); if(I===0, st[8]++; return);
  fin(vecsort(concat(S,T)),K,I,"C1") };
read("cand_in.gp");
print("CANDCHK complete-core flagged=",st[1]," incomplete-core flagged=",st[3]," rejected: C0-not-a-product-of-tq-primes=",st[2]," C1-X-or-n-test=",st[4]," C1-not-a-product-of-tq-primes=",st[8]," z-not-integer=",st[5]," N(Q)!=dz=",st[6]," SURVIVORS=",st[7]);
for(i=1,#SURV,print("SURVIVOR ",SURV[i]));
quit
