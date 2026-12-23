\\ mkcores.gp: cores W u {u} (60 primes, sorted) for the sieve survivors u <= TS of the family FAM (2 or 3); usage: prefix 'FAM=2; TS=30000000; IN="..."; OUT="..."; STEP=574; OFFS=0;' (STEP>0: every STEP-th survivor only)
sm = primes(39); w1 = select(p -> p >= 179 && p <= 281, primes([179, 281]));
W = if(FAM == 2, concat(sm, apply(p -> if(p == 281, 283, p), w1)), concat(sm, apply(p -> if(p == 277, 283, p), w1)));
{ my(L = readvec(IN), k = 0, n = 0);
  for(i = 1, #L, if(L[i] > TS, break); n++;
    if(STEP == 0 || (n % STEP) == OFFS, write(OUT, vecsort(concat(W, L[i]))); k++));
  print("family ", FAM, ": survivors u <= ", TS, ": ", n, "; cores written: ", k); }
quit;
