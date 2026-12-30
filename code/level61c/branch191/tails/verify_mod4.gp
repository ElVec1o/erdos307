\\ verify_mod4.gp : independent recomputation of the law mod 4 on the families of families.txt / near.txt (|U|=61; branch H from the environment: H=181 gp -q verify_mod4.gp > verify_mod4.out).
\\ Law (lem:l61mod4tails, Lean L61Mod4Tails.lean): n1(W) + e = 2 mod 4, e = #{u,y = 1 mod 4}.  Mod 8 (prop:onemodfour): u*y = 5/prod(odd W) mod 8.
\\ Reads the F-list of each line, rebuilds W = primes<=173 u F, recomputes S, n1, the class and uy mod 8 and compares with the file.
chk(file, tag) = {
  my(L = readstr(file), bad = 0, live = 0, dead = 0);
  for(i = 1, #L, my(s = L[i], a, F, W, S, n1, cls, e, ok, prod8, uy, full);
    a = strsplit(s, "F ["); F = eval(Str("[", strsplit(a[2], "]")[1], "]"));
    W = concat(primes([2, precprime(eval(getenv("H")) - 1)]), F);
    if(#W != 59 || #Set(W) != 59 || !vecmin(apply(isprime, W)), bad++; print("BAD W ", i));
    S = sum(j = 1, #W, 1/W[j]);
    n1 = #select(p -> p % 4 == 1, W);
    prod8 = lift(Mod(vecprod(select(p -> p % 2, W)), 8));   \\ odd primes of W
    uy = lift(Mod(5, 8) / Mod(prod8, 8));
    \\ possible e in {0,1,2} with n1 + e = 2 mod 4, and u,y odd primes: e=0 -> both 3 mod 4, e=1 -> (1,3), e=2 -> (1,1)
    ok = []; for(e = 0, 2, if((n1 + e) % 4 == 2, ok = concat(ok, e)));
    \\ uy mod 4 test: e=0 or 2 needs uy = 1 mod 4; e=1 needs uy = 3 mod 4
    ok = select(e -> (e == 1) == (uy % 4 == 3), ok);
    cls = if(#ok == 0, "DEAD", ok[1] == 0, "(3,3)", ok[1] == 1, "(1,3)", "(1,1)");
    \\ file class: (c1,c2) with c = tail residue mod 4 for u,y
    full = Str(strsplit(strsplit(s, "class ")[2], " uy")[1]);
    my(fc = if(full == "DEAD", "DEAD", full == "(3,3)", "(3,3)", full == "(1,1)", "(1,1)", "(1,3)"));
    my(sfile = strsplit(strsplit(s, "n1 ")[2], " class")[1]);
    my(S2 = if(S > 2, "S>2", S < 2, "S<2", "S=2"));
    if(cls != fc || Str(n1) != sfile, bad++; print("MISMATCH ", tag, i, " mine ", cls, " n1 ", n1, " file ", full, " ", sfile));
    if(cls == "DEAD", dead++, live++);
    print(tag, i, " ", S2, " 1/|2-S|=", floor(1/abs(S - 2)), " n1=", n1, " n1 mod 4=", n1 % 4, " e-needed=", if(#ok, ok[1], "none"), " uy mod 8=", uy, " class ", cls));
  print(tag, " lines ", #L, " live ", live, " dead ", dead, " mismatches ", bad);
}
chk("families.txt", "FAM"); chk("near.txt", "NEAR");
print("live.txt: ", readstr("live.txt"));
quit
