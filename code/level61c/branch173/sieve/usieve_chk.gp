\\ independent brute force: for each prime u = 3 mod 4 in [179, TT], not in W: killed iff some prime w <= TT, w not in W, w | c (c = F+2M or F-2M of core W u {u}) and kronecker(M, w) == -1.
TT = 100000;
sm = primes(39); w1 = select(p -> p >= 179 && p <= 281, primes([179, 281]));
fams = ["W2", "W3"]; tails = [apply(p -> if(p == 281, 283, p), w1), apply(p -> if(p == 277, 283, p), w1)];
PW = primes([2, TT]);
{ for(f = 1, 2,
  W = concat(sm, tails[f]); D = vecprod(W); F = sum(i = 1, #W, D / W[i]);
  surv = List(); S = Set(W);
  forprime(u = 179, TT, if(u % 4 != 3 || setsearch(S, u), next);
    M = D * u; Fc = F * u + D; cs = [Fc + 2 * M, Fc - 2 * M]; killed = 0;
    foreach(PW, w, if(setsearch(S, w) || w == 2, next); if(kronecker(M, w) != -1, next); if(cs[1] % w == 0 || cs[2] % w == 0, killed = 1; break));
    if(!killed, listput(surv, u)));
  fl = readvec(Str("surv_", fams[f], ".txt"));
  print(fams[f], ": brute-force survivors ", #surv, "  sieve survivors ", #fl, "  identical lists: ", Vec(surv) == fl)); }
quit;
