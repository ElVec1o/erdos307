\\ second part: the killed u with no witness <= 3e6: scan witness primes in (3e6, 1e8] (T of the sieve), independent kronecker test.
read("gates/nl.gp");
sm = primes(39); w1 = primes([179, 281]);
tails = [apply(p -> if(p == 281, 283, p), w1), apply(p -> if(p == 277, 283, p), w1)];
found = 0; nf = 0;
for(i = 1, #NL, f = NL[i][1]; u = NL[i][2]; W = concat(sm, tails[f]); D = vecprod(W); F = sum(j = 1, #W, D / W[j]); S = Set(W); M = D * u; Fc = F * u + D; cs = [Fc + 2 * M, Fc - 2 * M]; ok = 0; forprime(w = 3000000, 100000000, if(setsearch(S, w), next); if(cs[1] % w == 0 || cs[2] % w == 0, if(kronecker(M, w) == -1, ok = 1; break))); if(ok, found++, nf++; print("NO WITNESS to 1e8: ", NL[i])));
print("second part: ", #NL, " u with no small witness; witness found in (3e6,1e8]: ", found, "  none: ", nf);
quit
