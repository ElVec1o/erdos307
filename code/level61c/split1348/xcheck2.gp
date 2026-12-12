\\ xcheck2.gp (split1348, two large primes): independent check of the mod p^2 residues of Part L.
\\ Input dev/rdump.txt (cf1 rdump): W ; odd primes of A ; resid per odd p of A (largest p first) ; ucrt2 ; cascade.
\\ resid_p = sigma(W_odd \ A) mod p^2.  ucrt2 = 1 iff no t_p = p - resid_p is 0 mod p and the CRT solution of
\\ u = t_p^-1 (mod p^2) is <= 2^60.  cascade = 1 iff resid_p = p for all p.
L = readstr("dev/rdump.txt"); bad = 0; n = 0; pass = 0; casc = 0;
{
for (k = 1, #L,
  f = strsplit(L[k], ";");
  W = apply(eval, strsplit(f[1], ",")); A = apply(eval, strsplit(f[2], ","));
  R = apply(eval, strsplit(f[3], ",")); du = eval(f[4]); dc = eval(f[5]);
  As = vecsort(A, , 4);  \\ descending
  B = select(w -> w > 2 && !setsearch(Set(A), w), W);
  ok = 1; kill0 = 0; md = List(); cs = 1;
  for (j = 1, #As,
    p = As[j]; r = lift(Mod(sum(i = 1, #B, 1/B[i]), p^2));
    if (r != R[j], ok = 0);
    if (r != p, cs = 0);
    t = (p - r) % p^2;
    if (t % p == 0, kill0 = 1, listput(md, Mod(1/t, p^2))));
  if (kill0, uu = 0, U = chinese(Vec(md)); uu = (lift(U) <= 2^60));
  if (uu != du || cs != dc, ok = 0);
  pass += uu; casc += cs; n++;
  if (!ok, bad++; print("MISMATCH line ", k)));
}
print("XCHECK2 lines=", n, " ucrt_pass=", pass, " cascade_pass=", casc, " mismatches=", bad);
quit;
