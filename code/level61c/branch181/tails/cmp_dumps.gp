\\ cmp_dumps.gp (GATE 1(c), 2026-12-24): every dump line that the production filters DROPPED (present with NOFILTER=1, absent with filters) must violate,
\\ exactly, a stated necessary condition.  Prefix: K, IN (job input of bandscan30), DROP (file of lines "T mask", T = O opposite, A same-A, B same-B).
\\ Conditions (written from the lemma; gateE.md; the residue condition = rigid sides, sigma(side without a tail) = 0 mod p for p on the other side):
\\  class pairs (u8, y8) mod 8: n1(W) mod 4 = 2 -> {3,7}^2, 0 -> {1,5}^2, 1 -> mixed.  O = the member without 2 has |O| even, S(O) = 2 mod 8.
\\  O (opposite, Z + u | (W\Z) + y): 2 in Z: |Z| even and S(W\Z) + y8 = 2;  2 not in Z: |Z| odd and S(Z) + u8 = 2 (mod 8).
\\  A (tails with Z): 2 in Z: |Z| odd, S(W\Z) = 2 (mod 8);  2 not in Z: |Z| even, S(Z) + u8 + y8 = 2.
\\  B (tails with W\Z): 2 in Z: |Z| odd, S(W\Z) + u8 + y8 = 2;  2 not in Z: |Z| even, S(Z) = 2.
\\  residue (all odd p in W): O: sum of 1/z over the W-part of the side not containing p is != 0 mod p.  A: for p in Z the sum over W\Z is 0 mod p.
\\  B: for p not in Z the sum over Z is 0 mod p.   Same-side log bounds (the code's own, reproduced): A needs ln rho >= lna, B needs ln rho <= lnb.
\\ Output: per dropped line the first violated reason; final line "CMP n N viol2adic X violres16 Y violresOnly>59 Z violLog U NONE V" (NONE must be 0).
default(realprecision, 90);
L = readstr("families.txt")[K]; F = eval(Str("[", strsplit(L, "F [")[2])); W = concat(primes([2, precprime(eval(getenv("H")) - 1)]), F);
n1 = sum(i = 1, 59, W[i] % 4 == 1); cl = n1 % 4; SW = sum(i = 1, 59, W[i]);
R1 = [1, 5]; R3 = [3, 7];
mk2(P, Q) = concat(apply(a -> apply(b -> [a, b], Q), P))
pairs = if(cl == 2, mk2(R3, R3), if(cl == 0, mk2(R1, R1), if(cl == 1, concat(mk2(R1, R3), mk2(R3, R1)), [])))
sumZ(M) = { my(s = 0); for(k = 1, 59, if(bittest(M, k-1), s += W[k])); s }
ad(T, M) = { my(has2 = bittest(M, 0), nz = hammingweight(M), SZ = sumZ(M), SO = SW - SZ);
  for(i = 1, #pairs, my(u8 = pairs[i][1], y8 = pairs[i][2]);
    if(T == "O", if(has2, if(nz % 2 == 0 && (SO + y8) % 8 == 2, return(1)), if(nz % 2 == 1 && (SZ + u8) % 8 == 2, return(1))),
       if(T == "A", if(has2, if(nz % 2 == 1 && SO % 8 == 2, return(1)), if(nz % 2 == 0 && (SZ + u8 + y8) % 8 == 2, return(1))),
         if(has2, if(nz % 2 == 1 && (SO + u8 + y8) % 8 == 2, return(1)), if(nz % 2 == 0 && SZ % 8 == 2, return(1)))))); 0 }
\\ residue: s_p(M) = sum over the W-part of the side NOT containing p
sp(M, k) = { my(p = W[k], inz = bittest(M, k-1), s = Mod(0, p)); for(j = 1, 59, if(j != k && bittest(M, j-1) == !inz, s += Mod(1/W[j], p))); s }
resok(T, M, lim) = { for(k = 2, 59, if(W[k] > lim, next); my(inz = bittest(M, k-1), s = sp(M, k));
    if(T == "O", if(s == 0, return(0)), if(T == "A", if(inz && s != 0, return(0)), if(!inz && s != 0, return(0))))); 1 }
\\ window data from the input: line 3 = xlo xhi, line 4 = r1 r2 sg (fixed point 2^100)
In = readstr(IN); xl = eval(strsplit(In[3], " ")); rr = eval(strsplit(In[4], " ")); sc = 2^100;
emax = ((rr[1] - xl[1]) / sc) * ((rr[2] - xl[1]) / sc) * 1.01; lna = log(3.9) - 2 * log(emax) - 0.01; lnb = 2 * log(emax) - log(3.5) + 0.01;
lr(M) = { my(z = 0); for(k = 1, 59, if(bittest(M, k-1), z += log(W[k]))); sum(k = 1, 59, log(W[k])) - 2 * z }
{ my(D = readstr(DROP), n = 0, v2 = 0, v16 = 0, v59 = 0, vl = 0, none = 0, bad = 0);
  foreach(D, s, my(t = strsplit(s, " "), T = t[1], M = eval(t[2]), r = "");
    n++;
    if(!ad(T, M), v2++; r = "2adic",
       if(!resok(T, M, 59), v16++; r = "res<=59",
         if(!resok(T, M, 10^9), v59++; r = "res>59 ONLY",
           if((T == "A" && lr(M) < lna) || (T == "B" && lr(M) > lnb), vl++; r = "log", none++; r = "NONE"))));
    if(r == "NONE" || r == "res>59 ONLY", print("CHECK ", s, " ", r)));
  print("CMP n ", n, " viol2adic ", v2, " violres16 ", v16, " violresOnly>59 ", v59, " violLog ", vl, " NONE ", none); }
quit;
