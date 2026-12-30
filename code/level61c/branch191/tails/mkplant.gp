\\ mkplant179.gp (GATE 1, 2026-12-24): CLASS-CORRECT plants for bandscan30 at the real T* = 6e6 window, opposite-side type.
\\ Prefix: K (family line of families.txt), SEED, MODE, VSEED, OUT.  MODE 0: plant = Z with sigma(Z) in the real window (r1 - t, r1) satisfying
\\ ALL of: (2-adic) there are tail residues (u8, y8) mod 8 of the family's class (n1(W) mod 4: 2 -> (3,3), 0 -> (1,1), 1 -> mixed) with
\\ [2 in Z: |Z| even, S(W\Z) + y8 = 2 mod 8] or [2 not in Z: |Z| odd, S(Z) + u8 = 2 mod 8]  (O = the side without 2 has |O| even and S(O) = 2 mod 8,
\\ prop:mod8(c); gateE.md), written HERE from the lemma, not from the code; (residue) for EVERY odd p in W the W-part of the side not containing p has
\\ sum of reciprocals != 0 mod p (rigid opposite sides: sigma(other side) = sum_W + 1/tail must be 0 mod p, tail unit).
\\ MODE 1 (class mutant): all but the 2-adic test, and the 2-adic test FAILS for the family class (it holds for the wrong class when one exists).
\\ MODE 2 (residue mutant at p <= 59): all conditions hold except residue at exactly one odd p <= 59.
\\ MODE 3 (residue mutant at p > 59): all hold except residue at exactly one p > 59 (production does NOT filter these: expected kept).
\\ The V part (primes 45..59) is a random subset (VSEED); its rank in the sorted V list is the offset, STRIDE = 32768 (one V entry per run).
default(realprecision, 90);
L = readstr("families.txt")[K]; F = eval(Str("[", strsplit(L, "F [")[2])); W = concat(primes([2, precprime(eval(getenv("H")) - 1)]), F); if(#W != 59, error("W"));
A = vector(59, i, 1/W[i]); S = sum(i = 1, 59, A[i]); sg = S * 1.; dsc = sqrt(sg^2 - 4); r1 = (sg - dsc)/2; r2 = (sg + dsc)/2; d = r2 - r1;
r2f(s) = (s + sqrt(s^2 - 4))/2
tv = getenv("TSV"); TS = if(type(tv) == "t_STR", eval(tv), 6*10^6); c = 2 * r2f(sg + 2/TS); E = c * (1 + 10^-6) / TS; t = (-d + sqrt(d^2 + 4*E))/2;
fx(v) = floor(v * 2^100)
n1 = sum(i = 1, 59, W[i] % 4 == 1); cl = n1 % 4; SW = sum(i = 1, 59, W[i]);
R1 = [1, 5]; R3 = [3, 7];
mk2(P, Q) = concat(apply(a -> apply(b -> [a, b], Q), P));
pairs = if(cl == 2, mk2(R3, R3), if(cl == 0, mk2(R1, R1), if(cl == 1, concat(mk2(R1, R3), mk2(R3, R1)), [])));
pairsW = if(cl == 2, mk2(R1, R1), if(cl == 0, mk2(R3, R3), []));   \\ the wrong class (class mutant); mixed: none, the mutant then violates the parity
adm2(M, PR) = { my(has2 = bittest(M, 0), nz = hammingweight(M), SZ = 0); for(k = 1, 59, if(bittest(M, k-1), SZ += W[k]));
  for(i = 1, #PR, my(u8 = PR[i][1], y8 = PR[i][2]);
    if(has2, if(nz % 2 == 0 && (SW - SZ + y8) % 8 == 2, return(1)), if(nz % 2 == 1 && (SZ + u8) % 8 == 2, return(1)))); 0 }
resbad(M) = { my(bad = List()); for(k = 2, 59, my(p = W[k], s = 0, inz = bittest(M, k-1));
    for(j = 1, 59, if(j != k && bittest(M, j-1) == !inz, s += Mod(1/W[j], p)));   \\ other side = side NOT containing p
    if(s == 0, listput(bad, p))); Vec(bad) }
\\ note: for p in Z the other side is W\Z (bit clear), for p not in Z it is Z (bit set): bittest(M, j-1) == !inz
setrand(SEED); setrand(SEED);
Vp = [45..59]; vs = random(2^15); Vz = select(j -> bittest(vs, j-1), [1..15]); Vidx = apply(j -> 44 + j, Vz);
av = sum(i = 1, #Vidx, A[Vidx[i]]);
ok = 0; tries = 0;
{ while(!ok && tries < 400000, tries++; Zc = select(i -> random(2), [1..29]);
    ac = av + sum(i = 1, #Zc, A[Zc[i]]); if(ac < r1 && ac > r1 - 0.12,
      M0 = sum(i = 1, #Zc, 2^(Zc[i]-1)) + sum(i = 1, #Vidx, 2^(Vidx[i]-1));
      forsubset(15, ss, bc = ac + sum(j = 1, #ss, A[29 + ss[j]]); if(bc > r1 - t && bc < r1,
        Mc = M0 + sum(j = 1, #ss, 2^(29 + ss[j] - 1)); a2c = adm2(Mc, pairs); rbc = resbad(Mc);
        gd = if(MODE == 0, a2c && #rbc == 0, if(MODE == 1, !a2c && #rbc == 0, if(MODE == 2, a2c && #rbc == 1 && rbc[1] <= 59, a2c && #rbc == 1 && rbc[1] > 59)));
        if(gd && MODE == 1 && #pairsW > 0, gd = adm2(Mc, pairsW));   \\ class mutant: passes the other class, fails its own
        if(gd, ZM = Mc; PA = bc; ok = 1; RB = rbc; break))))) }
if(!ok, error("no plant found"));
\\ rank of the V part in the sorted V list (ascending fixed-point sums, as build())
rc(p) = floor(2^100 / p);
kv = sum(i = 1, #Vz, rc(W[44 + Vz[i]])); rank = 0;
forsubset(15, s, if(sum(j = 1, #s, rc(W[44 + s[j]])) < kv, rank++));
xlo = fx(PA - 10^-15); xhi = fx(PA + 10^-15);
write(Str(OUT, ".plant"), "mask ", ZM, " rank ", rank, " resbad ", RB, " tries ", tries, " nz ", hammingweight(ZM), " has2 ", bittest(ZM, 0), " adm2 ", adm2(ZM, pairs));
write(OUT, Str(59, " ", strjoin(apply(p -> Str(p), W), " "), "\n21 23\n", xlo, " ", xhi, "\n", fx(r1), " ", fx(r2), " ", fx(sg), "\n", 32768, " ", rank, " ", 1000000, "\n", strjoin(apply(p -> Str(fx(log(p))), W), " "), "\n0"));
quit;
