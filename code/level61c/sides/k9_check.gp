\\ k9_check.gp (2026-12-12): independent GP recount, for single families, of what the Rust k9 code counts.
\\ II : #{B subset of the odd primes of W, |B| = 7 : x = 1/2 + sigma(B) has x(S-x) < 1 <= (x+1/ZL)(S-x+2^-30)}
\\ III: #{B, |B| = 6 : x = 1/2 + sigma(B) has x(S-x) < 1 <= (x+1/3001+1/ZL)(S-x), and sigma(W \ A) = p1 (mod p1^2),
\\       A = {2} u B, p1 = max B}
\\ (Rust: FAMCNT lines, summed over shards.)  Enumeration: meet in the middle (3 smallest + rest), float windows with
\\ margin 1e-25, then the exact rational test.  ZL = 10^12.
\p 60
\\ (set parisizemax in the caller: changing it inside a read() aborts the read)
ZL = 10^12;
famline(file, i) = {my(L = readstr(file)); eval(Str("[", L[i + 2], "]"));}   \\ i = 0-based family index (line 1 = header)
\\ windows for x as float intervals
wins(Sf, a, b) = {
  my(so = Sf + a + b, dout = so^2 - 4, din = Sf^2 - 4, olo, ohi, pad = 1e-25);
  if(dout < 0, return([]));
  olo = (so - sqrt(dout))/2 - a - pad; ohi = (so + sqrt(dout))/2 - a + pad;
  if(din > 0, my(ilo = (Sf - sqrt(din))/2 + pad, ihi = (Sf + sqrt(din))/2 - pad);
    if(ilo < ihi, return([[olo, ilo], [ihi, ohi]])));
  [[olo, ohi]];
}
\\ first index k in sorted vector V with V[k] >= t (#V+1 if none)
lb(V, t) = {my(lo = 1, hi = #V + 1, m); while(lo < hi, m = (lo + hi) \ 2; if(V[m] < t, lo = m + 1, hi = m)); lo;}
\\ all r-subsets of 1..n as [sums (sorted), mins, codes]
subs(O, r) = {
  my(n = #O, L = List());
  forsubset([n, r], s, my(v = Vec(s)); listput(L, [sum(j = 1, r, 1./O[v[j]]), v[1], v]));
  L = Vec(L); L = vecsort(L, 1);
  [vector(#L, i, L[i][1]), vector(#L, i, L[i][2]), vector(#L, i, L[i][3])];
}
chk2(W) = {
  my(S = sum(i = 1, #W, 1/W[i]), O = select(p -> p > 2, W), n = #O, iv = wins(S*1., 1./ZL, 2.^-30), T = subs(O, 4), cnt = 0);
  forsubset([n, 3], s, my(v = Vec(s), s3 = sum(j = 1, 3, 1./O[v[j]]));
    for(w = 1, #iv, my(k = lb(T[1], iv[w][1] - 0.5 - s3));
      while(k <= #T[1] && T[1][k] <= iv[w][2] - 0.5 - s3,
        if(T[2][k] > v[3],
          my(B = concat(vector(3, j, O[v[j]]), vector(4, j, O[T[3][k][j]])), x = 1/2 + sum(j = 1, 7, 1/B[j]));
          if(x*(S - x) < 1 && (x + 1/ZL)*(S - x + 2^-30) >= 1, cnt++));
        k++)));
  cnt;
}
chk3(W) = {
  my(S = sum(i = 1, #W, 1/W[i]), O = select(p -> p > 2, W), n = #O, a = 1./3001 + 1./ZL,
     iv = wins(S*1., a, 0.), T = subs(O, 3), cnt = 0, win = 0, R, inv);
  \\ R[i] = sigma(W \ {O[i]}) mod O[i]^2 ; inv[i][j] = 1/W[j] mod O[i]^2
  R = vector(n, i, lift(sum(j = 1, #W, if(W[j] == O[i], 0, Mod(1, O[i]^2)/W[j]))));
  forsubset([n, 3], s, my(v = Vec(s), s3 = sum(j = 1, 3, 1./O[v[j]]));
    for(w = 1, #iv, my(k = lb(T[1], iv[w][1] - 0.5 - s3));
      while(k <= #T[1] && T[1][k] <= iv[w][2] - 0.5 - s3,
        if(T[2][k] > v[3],
          my(i1 = T[3][k][3], p = O[i1], B = concat(vector(3, j, O[v[j]]), vector(3, j, O[T[3][k][j]])), t);
          t = lift(Mod(p, p^2) + Mod(1, p^2)/2 + sum(j = 1, 5, Mod(1, p^2)/B[j]));
          if(t == R[i1],
            my(x = 1/2 + sum(j = 1, 6, 1/B[j]));
            if(x*(S - x) < 1 && (x + 1/3001 + 1/ZL)*(S - x) >= 1, cnt++)));
        k++)));
  cnt;
}
