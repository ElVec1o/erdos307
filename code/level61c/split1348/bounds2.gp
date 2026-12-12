\\ bounds2.gp (split1348): z lower bound in the two-large-primes case.  U = W u {u, z}, W = 59 primes <= 3000, u > 3000.
\\ Identity (any U, z in P): N(Q) = D(A) z, N(A) z + D(A) = D(Q), A = P \ {z}, so z = (D(Q) - D(A))/N(A), N(A) < 2.01 D(A).
\\ C1 (u in Q): A subset of W, D(A) <= Amax = 2 * (11 largest primes <= 3000), D(Q) = D(W) u / D(A) >= P59 * 3001 / D(A).
\\ C2 (u in P): A = F0 u {u}, D(F0) <= Fmax = 2 * (10 largest primes <= 3000), D(Q) = D(W)/D(F0) >= P59/Fmax, D(A) = D(F0) u,
\\    and u < z:  z > (P59/Fmax - Fmax z)/(2.01 Fmax z), i.e. 2.01 Fmax z^2 + Fmax z > P59/Fmax.
pr = primes([2,3000]); P59 = vecprod(primes(59));
Amax = 2*vecprod(pr[#pr-10..#pr]); Fmax = 2*vecprod(pr[#pr-9..#pr]);
zc1 = (P59*3001/Amax - Amax)/(201/100*Amax);
\\ C2: smallest z with 2.01 Fmax z^2 + Fmax z >= P59/Fmax
zc2 = floor(sqrt(P59/Fmax^2/(201/100))) - 2; while(201/100*Fmax*zc2^2 + Fmax*zc2 >= P59/Fmax, zc2--);
print("C1: z >= ", floor(zc1)*1., "   C2: z > ", zc2*1., " (log ", log(zc2), ")");
ZB = 10^19; print("ZB = 10^19 <= both: ", ZB <= zc1 && ZB <= zc2);
quit;
