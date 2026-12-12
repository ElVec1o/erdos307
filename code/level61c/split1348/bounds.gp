\\ bounds.gp (split1348): exact size bounds for the split 13+48 at level 61 (|P| = 13, |Q| = 48, 2 in P).
\\ (a) z = max P: D(Q) = N(P) < 13 z^12 and D(Q) >= product of the 48 smallest odd primes.
P48 = vecprod(primes(49)[2..49]);
Z0 = 1; while(13*Z0^12 < P48, Z0 *= 2); lo = Z0/2; hi = Z0; while(hi-lo>1, m=(lo+hi)\2; if(13*m^12 < P48, lo=m, hi=m)); Z0 = hi;
print("Z0 = ", Z0, "  (13 (Z0-1)^12 < P48 <= 13 Z0^12: ", 13*(Z0-1)^12 < P48 && P48 <= 13*Z0^12, ")  so z >= Z0");
\\ (b) mass: at most two primes of U exceed 3000: S(58 smallest primes) + 3/3001 < 2
T = n -> sum(i=1,n,1/prime(i));
print("T58 + 3/3001 < 2: ", T(58) + 3/3001 < 2, "   T58 = ", T(58)*1.);
\\ (c) one tail (U = W u {z}, W = 60 primes <= 3000): z = (D(W)/D(A) - D(A))/N(A), |A| = 12, N(A) = D(A) sigma(A) < 2.01 D(A)
\\     (sigma(A) < S(W) <= T60 < 2.01), D(W) >= P60 (product of the first 60 primes), D(A) <= Amax = 2 * (11 largest primes <= 3000).
pr = primes([2,3000]); Amax = 2*vecprod(pr[#pr-10..#pr]); P60 = vecprod(primes(60));
print("T60 = ", T(60)*1., "  < 2.01: ", T(60) < 201/100);
Z1 = floor((P60/Amax - Amax)/(201/100*Amax));
print("Z1 = floor((P60/Amax - Amax)/(2.01 Amax)) = ", Z1, "  log(Z1) = ", log(Z1));
\\ write the integer Z1 for the Rust program
write("Z1.txt", Z1);
\\ slack: W contains the 39 primes <= 167; X = W minus them, 21 primes in (167,3000], sigma(X) > 2 - 1/Z1 - T(39)
e0 = 2 - T(39); top21 = sum(i=40,60,1/prime(i));
print("e0 = 2 - T(39) = ", e0*1., "  top21 = ", top21*1., "  slack top21 - e0 = ", (top21-e0)*1.);
quit;
