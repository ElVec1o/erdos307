\\ recount.gp : direct recount, independent of level61_family.rs, of the sets R with largest prime <= 311, for a core d with
\\ omega(d) = 4 (so omega(e) = 56). Usage: gp -q recount.gp   (cores 858, 1722, 770). Prints [m, number of sets with max R = m].
default(realprecision,60);
nd(n)={my(f=factor(n)[,1]);n*sum(i=1,#f,1/f[i])};
recount(d)={my(dp=nd(d),t=1.*d/dp,forced,pool,n,need,om,tot,cnt=Map());
 forced=select(p->d%p&&dp%p,primes(21));
 pool=select(p->p>73&&p<=311&&d%p&&dp%p,primes(64));
 n=#pool; need=55-#forced; om=n-need;
 tot=sum(i=1,#forced,1./forced[i])+sum(i=1,n,1./pool[i]);
 forsubset([n,om], S, my(s=tot-sum(i=1,om,1./pool[S[i]]), omitted=vector(n), m=0);
   for(k=1,om, omitted[S[k]]=1);
   forstep(i=n,1,-1, if(!omitted[i], m=pool[i]; break));
   if(s<t && s+1./m>t, mapput(cnt,m,1+if(mapisdefined(cnt,m),mapget(cnt,m),0))));
 print("d=",d," ",Mat(cnt))};
foreach([858,1722,770], d, recount(d));
quit
