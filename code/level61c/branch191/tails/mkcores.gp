\\ mkcores.gp : prefix WF (file: one line, the 59 primes of W as a GP vector), UF (file: one u per line), OUT.
\\ Writes the cores vecsort(W u {u}), one per line (the format of stage0/near179.txt), and checks every u (prime, not in W, not 179).
{ my(W = eval(readstr(WF)[1]), U = readvec(UF), SW, h = eval(getenv("H"))); if(#W != 59, error("W")); SW = Set(W);
  if(setsearch(SW, h) || #setminus(Set(primes([2, h - 1])), SW) > 0, error("W must contain every prime below h and not h"));
  for(i = 1, #U, my(u = U[i]); if(!isprime(u) || setsearch(SW, u) || u == h || u < h, error(Str("bad u ", u))); write(OUT, vecsort(concat(W, [u]))));
  print("cores ", #U); }
quit;
