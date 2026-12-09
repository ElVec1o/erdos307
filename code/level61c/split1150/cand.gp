\\ exact treatment of the flagged leaves.  A flagged leaf has ONE possible value of D(I) (complete core)
\\ or of (Y, X^2) (incomplete core); it is rejected here by exact tests only.
\\ Facts used: primes of I exceed B; at most two primes of U exceed 3000 and z is one of them
\\ (S(58 smallest primes) + 3/3001 < 2), so at most one prime of I exceeds 3000; r <= 2^30 (hypothesis).
if(sum(i=1,58,1/prime(i))+3/3001>=2,error("H58"));
HB=2^30; st=vector(8); SURV=List();
\\ is rho a product of exactly tq distinct primes > B, at most one above 3000 (that one <= 2^30)?  returns factor list or 0
splitI(rho,B,tq)={ my(f=List(),c=rho); forprime(p=B+1,3000, if(c%p==0, c\=p; if(c%p==0,return(0)); listput(f,p)));
  if(#f==tq, return(if(c==1,Vec(f),0)));
  if(#f==tq-1 && c>3000 && c<=HB && isprime(c), return(concat(Vec(f),[c])));
  0 };
fin(S,K,I,tag)={ my(F=S,d=vecprod(F),n=sum(j=1,#F,d/F[j]),Q=concat(K,I),DQ=vecprod(Q),NQ=sum(j=1,#Q,DQ/Q[j]),z);
  \\ D(Q) = n z + d and N(Q) = d z
  if((DQ-d)%n!=0, st[5]++; return);
  z=(DQ-d)/n; if(NQ!=d*z, st[6]++; return);
  st[7]++; listput(SURV,[tag,S,K,I,z]) };
C0(tq,B,S,K,rho)={ my(I); st[1]++; I=splitI(rho,B,tq); if(I===0, st[2]++; return); fin(S,K,I,"C0") };
C1(tp,tq,i,S,K,r,t)={ my(B=max(vecmax(S),vecmax(K)),X,fx,T,dS,nS,n,I,dI); st[3]++;
  if(!issquare(t,&X), st[4]++; return);
  fx=factor(X); if(matsize(fx)[1]!=tp, st[4]++; return);
  for(j=1,tp, if(fx[j,2]!=1||fx[j,1]<=B||fx[j,1]>4095, st[4]++; return));
  T=fx[,1]~; dS=vecprod(S); nS=sum(j=1,#S,dS/S[j]); n=nS*X+dS*sum(j=1,tp,X/T[j]);
  if(r%n!=0, st[4]++; return); dI=r/n;
  I=splitI(dI,B,tq); if(I===0, st[2]++; return);
  fin(vecsort(concat(S,T)),K,I,"C1") };
read("cand_in.gp");
print("CANDCHK complete-core flagged=",st[1]," incomplete-core flagged=",st[3]," rejected: not-a-product-of-tq-primes=",st[2]," X-or-n-test=",st[4]," z-not-integer=",st[5]," N(Q)!=dz=",st[6]," SURVIVORS=",st[7]);
for(i=1,#SURV,print("SURVIVOR ",SURV[i]));
quit
