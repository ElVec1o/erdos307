\\ fam.gp (branch181; = fam179.gp with h from the environment H).  Branch h, |U| = 61.  All 59-sets W = {p < h} u F, |F| = KF = 59 - pi(h-1) primes > h,
\\ with S(W) > 2 - 1/6400 (exact rationals).
\\ Bound: the KF-1 smallest primes > h plus w give S <= S0 + R + 1/w, so w <= wmax computed below; then forsubset over the primes h+1..wmax.
\\ Verdicts: n1 = #{p in W : p = 1 mod 4}; lem:l61mod4tails: n1 = 3 dead, 2 -> u = y = 3, 0 -> u = y = 1, 1 -> one tail 1, one 3 (mod 4).
\\ mod 8 (proof of prop:onemodfour, w = omega(M) = 60 = 0 mod 4 for |U| = 61): M = prod of the odd primes of U = 5 mod 8, so u y = 5 / prod(odd W) mod 8.
\\ Output: families.txt (one line per S > 2 set), near.txt (S < 2), stdout summary.  Run in a scratch directory (it deletes families.txt / near.txt there).
H = eval(getenv("H")); if(!isprime(H) || H < 181, error("H"));
small = primes([2, precprime(H - 1)]); KF = 59 - #small; if(KF < 1, error("KF < 1"));
S0 = sum(i = 1, #small, 1/small[i]); thr = 2 - 1/6400;
big = select(p -> p > H, primes([2, 4000])); R = sum(i = 1, KF - 1, 1/big[i]);
if(thr - S0 - R <= 0, error("no wmax: S0 + R >= thr"));
wmax = floor(1/(thr - S0 - R)); print("H = ", H, "  KF = ", KF, "  S0 = ", S0*1., "  R = ", R*1., "  w < ", 1/(thr - S0 - R)*1., "  wmax ", wmax);
if(wmax >= big[#big], error("wmax beyond the prime table"));
B = select(p -> p <= wmax, big); print("candidate primes ", B[1], "..", B[#B], ": ", #B);
fam = List(); nr = List(); cnt = 0;
\\ Enumeration: pruned DFS (branch181; the forsubset of branch179 is C(#B, KF) subsets: 4.8e5 at h = 181, hopeless from h = 191).  Prune: the current sum plus the
\\ reciprocals of the next k candidates (the largest completion), in exact rationals, must exceed thr; leaves are tested exactly.  Same sets as forsubset (checked at h = 181).
nB = #B; pre = vector(nB + 1); pre[1] = 0; for(i = 1, nB, pre[i + 1] = pre[i] + 1/B[i]);
rec(i, ch, s) = { my(k = KF - #ch); cnt++;
  if(k == 0, if(s > thr, my(F = Vec(ch)); if(s > 2, listput(fam, [s, F]), listput(nr, [s, F]))); return);
  for(j = i, nB - k + 1, if(s + pre[j + k] - pre[j] <= thr, break); rec(j + 1, concat(ch, B[j]), s + 1/B[j])); };
rec(1, [], S0);
print("DFS nodes ", cnt, "; S > 2 - 1/6400: ", #fam + #nr, "; S > 2: ", #fam);
v(F) = { my(W = concat(small, F), n1 = sum(i = 1, #W, W[i] % 4 == 1), po = prod(i = 2, #W, W[i]) % 8, c = lift(Mod(5, 8) / Mod(po, 8)), cl);
  cl = [ "(1,1)", "(1,3)", "(3,3)", "DEAD" ][n1 % 4 + 1];
  [n1, cl, c, setminus(Set(primes([H, F[KF]])), Set(concat([H], F)))] };
pr(L, nm) = { my(L2 = vecsort(Vec(L), 1, 4)); for(i = 1, #L2, my(S = L2[i][1], F = L2[i][2], r = v(F));
  write(nm, i, " S-2 ", precision(S - 2.0, 20), " 1/|2-S| ", floor(1/abs(S - 2)), " max ", F[KF], " n1 ", r[1], " class ", r[2], " uy=", r[3], "(8) missing ", r[4], " F ", F)); };
system("rm -f families.txt near.txt"); pr(fam, "families.txt"); pr(nr, "near.txt");
print("S > 2 classes: ", vecsort(apply(x -> v(x[2])[2], Vec(fam)))); print("S < 2 classes: ", vecsort(apply(x -> v(x[2])[2], Vec(nr))));
quit;
