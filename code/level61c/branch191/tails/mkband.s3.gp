\\ mkband.s3.gp (S3 per-family T*; = branch191 mkband.gp + the TTAB check below).  Original header: mkband179.gp : band-scan inputs for branch 179 (bandscan30 format, 21/23 split).  Prefix variables: K (family line number in
\\ families.txt), TS (T*), STRIDE, OFF, MAXP, OUT (file); optional PLANT = 1 with SEED: writes a narrow window around a constructed split.
\\ Window (harmonic-mean form, tau = 1/u + 1/y < 2/T*): E = c(S) (1 + 1e-6) / T*, c(S) = 2 r2(S + 2/T*), r2(s) = (s + sqrt(s^2 - 4))/2.
\\ x = sigma(Z) in (r1 - t, r1), t (d + t) = E.  Also checks the opposite-side bound 2 (r2 + t) + 1/T* < c(S)(1 + 1e-6) (eps < max(a,b) tau + tau^2/4).
default(realprecision, 90);
\\ S3: optional prefix TTAB (path of a "K T U1" table).  If given, TS must equal the table entry of K exactly (loud error otherwise, also if K has no entry).  Without TTAB: legacy behaviour.
{ if(type(TTAB) == "t_STR", my(R = readstr(TTAB), f = 0); for(i = 1, #R, if(#R[i] > 0 && Vecsmall(R[i])[1] != 35, my(t = strsplit(R[i], " ")); if(eval(t[1]) == K, f++; if(TS != eval(t[2]), print("S3 FATAL: TS ", TS, " != table T ", t[2], " for K ", K); quit(3))))); if(f != 1, print("S3 FATAL: family ", K, " has ", f, " entries in ", TTAB); quit(3))); }
L = readstr("families.txt")[K];
F = eval(Str("[", strsplit(L, "F [")[2]));
W = concat(primes([2, precprime(eval(getenv("H")) - 1)]), F); if(#W != 59, error("W size"));   \\ H from the environment (hconf.sh): the primes below h, then F
S = sum(i = 1, 59, 1/W[i]); sg = S * 1.; dsc = sqrt(sg^2 - 4); r1 = (sg - dsc)/2; r2 = (sg + dsc)/2; d = r2 - r1;
r2f(s) = (s + sqrt(s^2 - 4))/2;
c = 2 * r2f(sg + 2/TS); E = c * (1 + 10^-6) / TS; t = (-d + sqrt(d^2 + 4*E))/2;
if(!(2*(r2 + t) + 1/TS < c * (1 + 10^-6)), error("opposite bound fails"));
fx(v) = floor(v * 2^100);
xlo = fx(r1 - t); xhi = fx(r1);
\\ PLANT: Z = (random part of the primes 1..29) u (a subset of the primes 30..44) u (V part: none if PV = 0, all 15 primes 45..59 if PV = 1),
\\ chosen so that sigma(Z) lies in the real window (r1 - t, r1); the V part is the first (PV = 0) or last (PV = 1) entry of the sorted V list.
{ if(PLANT, setrand(SEED); my(Z, a, A = vector(59, i, 1/W[i]), ok = 0, vp = if(PV, [45..59], []), av = if(PV, sum(i = 45, 59, A[i]), 0));
  while(!ok, Z = select(i -> random(2), [1..29]); a = av + sum(i = 1, #Z, A[Z[i]]);
    if(a < r1 && a > r1 - 0.12, forsubset(15, s, my(b = a + sum(j = 1, #s, A[29 + s[j]])); if(b > r1 - t && b < r1, Z = concat(concat(Z, apply(j -> 29 + j, Vec(s))), vp); a = b; ok = 1; break))));
  ZM = sum(i = 1, #Z, 2^(Z[i] - 1)); PA = a; xlo = fx(a - 10^-15); xhi = fx(a + 10^-15);
  write(Str(OUT, ".plant"), "mask ", ZM, " a ", precision(a * 1., 30), " eps ", precision((r1 - a) * (r2 - a), 20), " Z ", vecextract(W, Z))); }
write(OUT, Str(59, " ", strjoin(apply(p -> Str(p), W), " "), "\n21 23\n", xlo, " ", xhi, "\n", fx(r1), " ", fx(r2), " ", fx(sg), "\n", STRIDE, " ", OFF, " ", MAXP, "\n", strjoin(apply(p -> Str(fx(log(p))), W), " "), "\n0"));
print("K ", K, " S-2 ", precision(sg - 2, 8), " d ", precision(d, 8), " c ", precision(c, 12), " t ", precision(t, 8), " n1 ", sum(i = 1, 59, W[i] % 4 == 1));
quit;
