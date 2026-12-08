\\ four_primes.gp -- a member with exactly four primes forces |U| >= 66 (prop:four). Run: gp -q -f four_primes.gp
default(realprecision,60);
P=primes(3200); V=vector(#P,i,1./P[i]);
mc(t,F)={my(s=0.,n=0,prev);for(i=1,#P,if(setsearch(F,P[i]),next);prev=s;s+=V[i];n++;if(s>=t,return([n,t-prev,s-t]));if(n>=3000,return([n,1.,1.])));error("short")}
tau(x)=1/(x+1/10^12);
{
best=10^9;L=List();ms=1.;ms2=1.;m60=1.;cnt=0;
forprime(p=3,60,forprime(r=p+1,3000,
 d=2*p*r; dp=p*r+2*r+2*p; F=Set(concat([2,p,r],factor(dp)[,1]~));
 R=mc(tau(1/2+1/p+1/r),F); m=R[1]; w=m+(m%2); u=4+w; cnt++;
 ms=min(ms,R[2]); ms2=min(ms2,R[3]);
 if(u<best,best=u;L=List());if(u==best,listput(L,[d,dp,m]));
 \\ margin: 60 primes must fall short
 s=0.;n=0;i=0;while(n<60,i++;if(!setsearch(F,P[i]),n++;s+=V[i])); m60=min(m60,tau(1/2+1/p+1/r)-s)));
print("pairs ",cnt," min ",best," at ",Vec(L));
print("slack tau-S_{m-1} ",ms*1.," S_m-tau ",ms2*1.," min tau-S60 ",m60*1.);
t=10^9;forprime(p=3,60,R=mc(tau(1/2+1/p+1/3001),Set([2,p]));t=min(t,4+R[1]+R[1]%2));print("tail r>3000 ",t);
R=mc(tau(1/2+2/61),[2]);print("tail p>60 ",4+R[1]+R[1]%2);
sA=1/3+1/5+1/7+1/11; R=mc(sA+1/sA,[]);print("odd: |U|>=",R[1]);
}
