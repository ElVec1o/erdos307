# gateE: mod-8 law as band-scan filter (check seat)
Source: prop:mod8(c) (analytic.tex 389), lem:l61local(c). Hypotheses: two-cycle, 2 in P, |U| odd.
O = member without 2; |O| even; S(O) = 2 mod 8 (S(b)=2+4*omega(k), omega(k)=|P|-1 even since |P|=|U|-|Q| odd).
Opposite sides (Z+u | (W\Z)+y): 2 in Z: |Z| even, S(Z) = S(W)-2+y mod 4. 2 not in Z: |Z| odd, S(Z) = 2-u mod 4. (1,3) tails: only parity usable.
Same side (tails together): 2 in Z: |Z| odd, S(Z) = S(W)-2 mod 8. 2 not in Z: |Z| even, S(Z) = 2-(u+y) mod 4.
Tested (GP, 121585 odd squarefree k<=3e5): m m' = S(m) mod 8, (2k)' = k(1+2S(k)) mod 16, 2k(2k)' = 2+4S(k) mod 8: 0 failures.
