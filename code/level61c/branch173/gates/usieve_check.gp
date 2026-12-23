\\ independent check of the u-sieve at scale (own GP code, kronecker): (1) soundness of kills: for sampled killed u in (1e5, 3e7], find a witness w (w | c, kronecker(M,w) = -1, w not in W) by scanning primes; (2) soundness of survivors/completeness vs small witnesses: sampled surviving u have no witness w <= 2e6.
setrand(20261223);
sm = primes(39); w1 = primes([179, 281]);
fams = ["W2", "W3"]; tails = [apply(p -> if(p == 281, 283, p), w1), apply(p -> if(p == 277, 283, p), w1)];
PW = primes([3, 3000000]);
nk = 0; nfound = 0; nnot = 0; nsv = 0; nsvbad = 0; notl = List();
{ for(f = 1, 2,
  W = concat(sm, tails[f]); D = vecprod(W); F = sum(i = 1, #W, D / W[i]); S = Set(W);
  surv = Set(readvec(Str("sieve/surv_", fams[f], "_T1e8.txt")));
  \\ killed sample
  cnt = 0;
  while(cnt < 1500, u = nextprime(random(29900000) + 100000); if(u % 4 != 3 || setsearch(S, u) || setsearch(surv, u), next);
    cnt++; nk++; M = D * u; Fc = F * u + D; cs = [Fc + 2 * M, Fc - 2 * M]; found = 0;
    for(k = 1, #PW, w = PW[k]; if(setsearch(S, w), next); if(cs[1] % w == 0 || cs[2] % w == 0, if(kronecker(M, w) == -1, found = 1; break)));
    if(found, nfound++, nnot++; listput(notl, [f, u])));
  \\ survivor sample
  cnt = 0;
  while(cnt < 400, u = surv[random(#surv) + 1]; if(u < 100000, next); cnt++; nsv++; M = D * u; Fc = F * u + D; cs = [Fc + 2 * M, Fc - 2 * M]; bad = 0;
    for(k = 1, #PW, w = PW[k]; if(setsearch(S, w), next); if(cs[1] % w == 0 || cs[2] % w == 0, if(kronecker(M, w) == -1, bad = 1; break)));
    if(bad, nsvbad++; print("SURVIVOR HAS WITNESS ", [f, u]))));
  print("killed sampled ", nk, " witness found (<=3e6) ", nfound, " not found ", nnot, "  survivors sampled ", nsv, " with a small witness ", nsvbad);
  print("not found list ", Vec(notl)); }
quit
