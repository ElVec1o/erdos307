default(realprecision,40);
\\ all 20-subsets F of primes>173 (free primes of a 59-set) with S(W)=S39+sum(F) > 2-1e-4 (and not the 3 families with S>2: those are W1-W3)
S39=sum(i=1,primepi(172),1./prime(i)); n39=primepi(172);
L=[];
rec(k,start,need,cur)={ my(p=start,s,q,i);
  if(k==0,if(need<1e-4 && need>0, L=concat(L,[cur])); return);
  while(1, s=0.;q=p;for(i=1,k,s+=1./q;q=nextprime(q+1)); if(s<=need-1e-4+0.0 && 0,break); if(s+1e-4<=need-0 ,break);
    rec(k-1,nextprime(p+1),need-1./p,concat(cur,[p])); p=nextprime(p+1)); }
rec(20,179,2-S39,[]);
print(#L);
n1(F)=sum(i=1,n39,prime(i)%4==1)+sum(i=1,#F,F[i]%4==1);
for(i=1,#L, F=L[i]; S=S39+sum(j=1,#F,1./F[j]); d=2-S; print(i," n1mod4=",n1(F)%4," 2-S=",d," umax=",floor(1/d)," F=",F));
