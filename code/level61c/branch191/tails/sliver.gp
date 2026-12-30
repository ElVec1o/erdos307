\\ sliver.gp (h-parameterised port of sliver179.gp; run in branch<H>/tails:  H=181 CANDB=6400 gp -q sliver.gp > sliver.out).
\\ For each near set W of near.txt (2 - 1/CANDB < S(W) < 2), lists the primes u > CANDB with 2 - 1e-8 < S(W) + 1/u < 2, i.e. the cores M = W u {u} with
\\ y < 1/(2 - S(M)), 2 - S(M) < 1e-8 (y can be > 1e8): not in stage0/near.txt (candidates u <= CANDB) and not in nc (u < 1/(2 - S(W)), S(M) > 2).
\\ All comparisons are EXACT rationals.  For each (set, u) it prints: n1(W), u mod 8, the class needed (e = #{u,y = 1 mod 4}, n1 + e = 2 mod 4, lem:l61mod4tails),
\\ the verdict by the mod-4 law, the verdict by uy = 5/prod(odd W) mod 8 (prop:onemodfour), and the exact bound ymax = floor(1/(2 - S(M))) vs 1e10 (prop:l61height1e10).
\\ CLOSED_MOD4 / CLOSED_MOD8 / CLOSED_1E10 as applicable, else OPEN.
H = eval(getenv("H")); CB = eval(getenv("CANDB")); P0 = precprime(H - 1);
L = readstr("near.txt"); tot = 0; nopen = 0; ymaxall = 0; ncl = [0, 0, 0];
{
for(k = 1, #L,
  F = eval(Str("[", strsplit(L[k], "F [")[2]));
  W = concat(primes([2, P0]), F); if(#W != 59 || #Set(W) != 59, error("bad W ", k));
  S = sum(j = 1, #W, 1/W[j]); d = 2 - S; if(d <= 0 || d >= 1/CB, error("not near ", k));
  n1 = #select(p -> p % 4 == 1, W);
  P8 = lift(Mod(vecprod(select(p -> p % 2, W)), 8)); uy = lift(Mod(5, 8)/Mod(P8, 8));
  dd = d - 1/10^8; lo = floor(1/d);                        \\ S + 1/p < 2  <=>  p > 1/d ;  S + 1/p > 2 - 1e-8  <=>  p*(d - 1e-8) < 1
  if(dd <= 0, print(k, " INFINITE sliver (d <= 1e-8): OPEN"); nopen++; next);
  p = nextprime(max(lo + 1, CB + 1)); cnt = 0;
  while(p * dd < 1,
    if(!(S + 1/p < 2 && S + 1/p > 2 - 1/10^8), error("exactness ", p));
    cnt++; tot++; ymax = floor(1/(2 - S - 1/p)); ymaxall = max(ymaxall, ymax);
    u8 = p % 8; y8 = lift(Mod(uy, 8)/Mod(u8, 8));          \\ y = uy/u mod 8
    e = (p % 4 == 1) + (y8 % 4 == 1);                        \\ number of free tails = 1 mod 4 if y follows uy/u
    m4 = ((n1 + (p % 4 == 1)) % 4 != 2 && (n1 + (p % 4 == 1) + 1) % 4 != 2);  \\ no y class (3 or 1 mod 4) fixes n1 + e = 2 mod 4
    m4b = (n1 + e) % 4 != 2;                                 \\ with y mod 4 forced by uy mod 8
    if(m4, v = "CLOSED_MOD4", m4b, v = "CLOSED_MOD8", ymax <= 10^10, v = "CLOSED_1E10", v = "OPEN"; nopen++);
    ncl[1] += (v == "CLOSED_MOD4"); ncl[2] += (v == "CLOSED_MOD8"); ncl[3] += (v == "CLOSED_1E10");
    print(k, " u=", p, " n1(W)=", n1, " u%8=", u8, " y%8=", y8, " ymax=", ymax, " ", v);
    p = nextprime(p + 1));
  if(cnt == 0, print(k, " none")));
}
print("TOTAL slivers ", tot, " CLOSED_MOD4 ", ncl[1], " CLOSED_MOD8 ", ncl[2], " CLOSED_1E10 ", ncl[3], " OPEN ", nopen, " max ymax ", ymaxall);
quit
