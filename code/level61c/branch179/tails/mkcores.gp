\\ mkcores.gp : prefix WF (file: one line, the 59 primes of W as a GP vector), UF (file: one u per line), OUT.
\\ Writes the cores vecsort(W u {u}), one per line (the format of stage0/near179.txt), and checks every u (prime, not in W, not 179).
{ my(W = eval(readstr(WF)[1]), U = readvec(UF), SW); if(#W != 59, error("W")); SW = Set(W);
  for(i = 1, #U, my(u = U[i]); if(!isprime(u) || setsearch(SW, u) || u == 179, error(Str("bad u ", u))); write(OUT, vecsort(concat(W, [u]))));
  print("cores ", #U); }
quit;
