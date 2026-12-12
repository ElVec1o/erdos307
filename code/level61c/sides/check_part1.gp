\\ independent check of Part I (sides): for each A in the dump, exact CRT z0 mod M = prod_{q<=167, q notin A} q^2
\\ of 1/z = q - sigma(A) (mod q^2); counts the A with some q | N(A) (no z) and the A with z0 <= M/2^30.
chk(file)={my(L=readstr(file),noinv=0,surv=0,n=0,qs=primes([2,167]));
 for(i=1,#L, my(A=eval(Str("[",L[i],"]")),x=sum(j=1,#A,1/A[j]),z=Mod(0,1),bad=0); n++;
  for(t=1,#qs, my(q=qs[t]); if(setsearch(Set(A),q),next); if(numerator(x)%q==0,bad=1;break);
    z=chinese(z,Mod(1/(q-x),q^2)));
  if(bad,noinv++;next);
  if(lift(z)*2^30<=z.mod, surv++; print("SURV ",A)));
 print(file," n=",n," noinv=",noinv," frac_surv=",surv);}
