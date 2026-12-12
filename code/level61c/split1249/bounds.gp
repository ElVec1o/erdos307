\\ bounds.gp (split1249): exact checks of the facts used by s1249 (run: gp -q bounds.gp < prod/plan.txt-derived input is not needed)
\p 60
\\ (F1) at most two primes of U exceed 3000: sum of reciprocals of the first 58 primes + 3/3001 < 2 (and sigma(U) > 2)
T58 = sum(i=1,58,1/prime(i)); print("F1 T58+3/3001<2: ", T58 + 3/3001 < 2, "  (value ", T58 + 3/3001.*1., ")");
\\ (F2) z = max P >= ZB = 96737070: if z <= ZB-1 then N(P) < 12 (ZB-1)^11 < 2*3*...*227 <= D(Q) = N(P)
ZB = 96737070; P49 = prod(i=1,49,prime(i));
print("F2 12(ZB-1)^11 < prod of the 49 smallest primes: ", 12*(ZB-1)^11 < P49, "; fails for ZB+1: ", !(12*ZB^11 < P49));
\\ (F3) the primes <= 167 are the first 39 primes; the pool (167,3000] has the expected size
print("F3 primepi(167)=", primepi(167), " pool size=", primepi(3000)-primepi(167));
\\ (F4) Lagrangian bounds: for each j and the lambdas printed by s1249 (LAGR lines), recompute exactly-rounded
\\      top_m(log p + lam/p) - lam L with L the exact rational e0 - top_j - 1/ZB (resp. minus 1/3001), and compare
pool = select(p->p>167, primes([2,3000])); T167 = sum(i=1,39,1/prime(i)); e0 = 2 - T167;
top(m) = sum(i=1,m,1/pool[i]);
lb(m, lam, L) = my(v = vecsort(apply(p->log(p)+lam/p, pool),,4)); sum(i=1,m,v[i]) - lam*L;
chk(j, lam1, lam2, lnDIu) = {
  my(L = e0 - top(j) - 1/ZB, b1 = lb(21-j, lam1, L), b2 = lb(20-j, lam2, L - 1/3001) + 30*log(2), b = max(b1,b2));
  printf("F4 j=%d L=%.15f b1=%.9f b2+30ln2=%.9f max=%.9f s1249 lnDIu=%.9f ok=%d  ln(M/zmax) at sigma(A)=r1, X empty >= %.4f\n",
    j, L, b1, b2, b, lnDIu, b < lnDIu, -(lnDIu - sum(i=1,39,log(prime(i)))));
}
