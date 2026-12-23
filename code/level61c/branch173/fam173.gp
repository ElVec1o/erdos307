\\ fam173.gp: exact enumeration of 59-sets W = {primes < 173} u {20 primes > 173} with S(W) > 2 - eps, eps in {0, 1e-4}; independent of the seat's script.
default(realprecision, 60);
small = primes(39); \\ the 39 primes < 173
\\ nope: 173 is the 40th prime; primes < 173 are the first 39
if(small[39] != 167, error("small"));
Ds = vecprod(small); Ns = sum(i=1,39, Ds/small[i]);
pool = select(p -> p > 173, primes([2, 20000])); np = #pool;
pre = vector(np+1); for(i=1,np, pre[i+1] = pre[i] + 1/pool[i]*1.);
res = List();
rec(start, k, need, cur) = {
  if(k == 0, my(D = Ds * vecprod(cur), N = Ns * vecprod(cur) + D * sum(i=1,#cur, 1/cur[i])); \\ exact below
     my(S = sum(i=1,#cur, 1/cur[i]) + sum(i=1,39, 1/small[i])); if(S > 2 - 1/10^4 - 1/10^30, listput(res, [S - 2, cur])); return);
  for(i = start, np - k + 1, if(pre[i+k] - pre[i] <= need - 1e-12, break); rec(i+1, k-1, need - 1.0/pool[i], concat(cur, pool[i])));
}
base = sum(i=1,39, 1.0/small[i]);
rec(1, 20, 2 - 1e-4 - base, []);
res = vecsort(Vec(res), 1, 4);
print("59-sets with S > 2 - 1e-4: ", #res);
for(i=1, #res, my(w = concat(small, res[i][2]), n1 = #select(p -> p%4==1, w)); print(" S-2 = ", precision(res[i][1]*1., 6), "  top primes ", res[i][2][16..20], "  #(1 mod 4) in W = ", n1, "  tails (u,y) with #(1 mod 4) = 2 mod 4: ", vector(3, k, (n1 + k - 1) % 4 == 2), " for (0,1,2) of them being 1 mod 4", "  u < ", if(res[i][1] < 0, floor(2/(-res[i][1])), "infinite")));
quit;
