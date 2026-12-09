\\ e5.gp : list the 49,961 two-tail families with t_W mod 4, exact check S(W) > 2 in rationals at every leaf.
\\ line: t_W mod 4 | status | eps (12 digits) | primes of W above 167
default(parisize, 256000000); default(realprecision, 50);
PL = primes(140); n = #PL; inv = vector(n,i,1./PL[i]);
pre = vector(n+1); for(i=1,n, pre[i+1]=pre[i]+inv[i]);
best(i,k) = if(i+k-1>n, -1, pre[i+k]-pre[i]);
tot = 0; exbad = 0; cls = vector(4); common = 0;
rec(i,c,s,idx) = { if(c==59, if(s>2, tot++; my(W=vector(59,j,PL[idx[j]]), ex=sum(j=1,59,1/W[j]), t=sum(j=1,59,W[j]%4==3)%4);
      if(ex<=2, exbad++); if(W[39]!=167, common++); cls[t+1]++;
      write("families_t4.txt", t, " | ", if(t==3,"DEAD","alive"), " | ", precision(s-2,12), " | ", W[40..59])); return);
  if(i>n, return); my(b=best(i,59-c)); if(b<0 || s+b<=2, return);
  rec(i+1,c+1,s+inv[i],concat(idx,[i])); rec(i+1,c,s,idx); }
system("rm -f families_t4.txt");
rec(1,0,0.,[]);
print("families ", tot, "  exact-rational failures ", exbad, "  families not containing all primes <= 167: ", common, "  classes ", cls);
quit
