\\ usage: gp -s ... with FAM (2 or 3), TS (T*), STRIDE, OFF set on the command line via a prefix string
default(realprecision, 90);
sm = primes(39); w1 = select(p -> p >= 179 && p <= 281, primes([179, 281]));
W = if(FAM == 2, concat(sm, apply(p -> if(p == 281, 283, p), w1)), concat(sm, apply(p -> if(p == 277, 283, p), w1)));
sg = sum(i = 1, #W, 1 / W[i]); dsc = sqrt(sg^2 - 4); r1 = (sg - dsc) / 2; r2 = (sg + dsc) / 2;
E = 2.0206 / TS; d = r2 - r1; t = (-d + sqrt(d^2 + 4 * E)) / 2;
fx(v) = floor(v * 2^100);
write(Str("real_in_W", FAM, ".txt"), Str(#W, " ", strjoin(apply(p -> Str(p), W), " "), "\n19 20\n", fx(r1 - t), " ", fx(r1), "\n", fx(r1), " ", fx(r2), " ", fx(sg), "\n", STRIDE, " ", OFF, " ", MAXP, "\n", strjoin(apply(p -> Str(fx(log(p))), W), " "), "\n", SAMP));
print("fam ", FAM, " sigma-2 = ", sg - 2, "  r1 = ", r1, "  r2-r1 = ", d, "  window width t = ", t, "  E = ", E);
quit;
