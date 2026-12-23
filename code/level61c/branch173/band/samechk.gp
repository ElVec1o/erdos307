sm = primes(39); w1 = select(p -> p >= 179 && p <= 281, primes([179, 281]));
W = concat(sm, apply(p -> if(p == 281, 283, p), w1));
L = readstr("samenf_W2.csv"); n = 0; integ = 0; t0 = getabstime();
{ foreach(L, ln, my(tk = strsplit(ln, ","), side = tk[1], mask = eval(tk[2]), Z = [], Zc = []);
  for(i = 1, #W, if(bittest(mask, i-1), Z = concat(Z, W[i]), Zc = concat(Zc, W[i])));
  my(tt = Z); if(side == "B", Z = Zc; Zc = tt);
  my(D = vecprod(Z), Dc = vecprod(Zc), N = sum(i = 1, #Z, D / Z[i]), Nc = sum(i = 1, #Zc, Dc / Zc[i])); n++;
  if(Nc % D != 0, next);
  my(c1 = Nc / D, sn = Dc - N * c1); if(sn % D != 0, next);
  my(s = sn / D, disc = s^2 - 4 * c1);
  if(disc >= 0 && issquare(disc), integ++; print("INTEGRAL same-side ", side, " mask ", mask, " u,y = ", (s - sqrtint(disc)) / 2, " ", (s + sqrtint(disc)) / 2)));
  print("same-side NOFLOAT hits checked exactly: ", n, "; integral solutions: ", integ, "; ms/hit ", (getabstime() - t0) * 1. / max(n, 1)); }
quit;
