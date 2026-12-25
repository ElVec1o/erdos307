\\ fam179.gp : branch h = 179, |U| = 61.  All 59-sets W = {p <= 173} u F, F = 19 primes > 179, with S(W) > 2 - 1/6400 (exact rationals).
\\ Bound: the 18 smallest primes > 179 plus w give S <= S0 + R18 + 1/w, so w <= wmax computed below; then forsubset over the primes 181..wmax.
\\ Verdicts: n1 = #{p in W : p = 1 mod 4}; lem:l61mod4tails: n1 = 3 dead, 2 -> u = y = 3, 0 -> u = y = 1, 1 -> one tail 1, one 3 (mod 4).
\\ mod 8 (proof of prop:onemodfour, w = omega(M) = 60 = 0 mod 4): M = prod of the odd primes of U = 5 mod 8, so u y = 5 / prod(odd W) mod 8.
\\ Output: families.txt (one line per S > 2 set), near.txt (S < 2), stdout summary.
small = primes([2, 173]); S0 = sum(i = 1, #small, 1/small[i]); thr = 2 - 1/6400;
big = primes([181, 2000]); R18 = sum(i = 1, 18, 1/big[i]);
wmax = floor(1/(thr - S0 - R18)); print("S0 = ", S0*1., "  R18 = ", R18*1., "  w < ", 1/(thr - S0 - R18)*1., "  wmax ", wmax);
B = select(p -> p <= wmax, big); print("candidate primes 181..", B[#B], ": ", #B);
fam = List(); nr = List(); cnt = 0;
forsubset([#B, 19], s, cnt++; my(F = vector(19, i, B[s[i]]), S = S0 + sum(i = 1, 19, 1/F[i])); if(S > thr, if(S > 2, listput(fam, [S, F]), listput(nr, [S, F]))));
print("subsets examined ", cnt, "; S > 2 - 1/6400: ", #fam + #nr, "; S > 2: ", #fam);
v(F) = { my(W = concat(small, F), n1 = sum(i = 1, #W, W[i] % 4 == 1), po = prod(i = 2, #W, W[i]) % 8, c = lift(Mod(5, 8) / Mod(po, 8)), cl);
  cl = [ "(1,1)", "(1,3)", "(3,3)", "DEAD" ][n1 % 4 + 1];
  [n1, cl, c, setminus(Set(primes([179, F[19]])), Set(concat([179], F)))] };
pr(L, nm) = { my(L2 = vecsort(Vec(L), 1, 4)); for(i = 1, #L2, my(S = L2[i][1], F = L2[i][2], r = v(F));
  write(nm, i, " S-2 ", precision(S - 2.0, 20), " 1/|2-S| ", floor(1/abs(S - 2)), " max ", F[19], " n1 ", r[1], " class ", r[2], " uy=", r[3], "(8) missing ", r[4], " F ", F)); };
system("rm -f families.txt near.txt"); pr(fam, "families.txt"); pr(nr, "near.txt");
print("S > 2 classes: ", vecsort(apply(x -> v(x[2])[2], Vec(fam)))); print("S < 2 classes: ", vecsort(apply(x -> v(x[2])[2], Vec(nr))));
quit;
