sm = primes(39); w1 = select(p -> p >= 179 && p <= 281, primes([179, 281]));
W = concat(sm, apply(p -> if(p == 281, 283, p), w1));
H = readvec("nofloat_W2.txt"); n = 0; integ = 0; t0 = getabstime(); minDlbits = 10^9;
{ foreach(H, mask, my(Z = [], Zc = []);
  for(i = 1, #W, if(bittest(mask, i-1), Z = concat(Z, W[i]), Zc = concat(Zc, W[i])));
  my(D = vecprod(Z), Dc = vecprod(Zc), N = sum(i = 1, #Z, D / Z[i]), Nc = sum(i = 1, #Zc, Dc / Zc[i]), Dl = D * Dc - N * Nc);
  my(un = Nc * D + Dc^2, yn = N * Dc + D^2); n++;
  if(Dl <= 0, print("NONPOS ", mask); next);
  if(un % Dl == 0 && yn % Dl == 0, integ++; print("INTEGRAL mask ", mask, " u ", un / Dl, " y ", yn / Dl)));
  my(ms = getabstime() - t0); print("NOFLOAT hits checked exactly: ", n, "; both u and y integral: ", integ, "; ms per hit: ", ms * 1. / max(n, 1)); }
quit;
