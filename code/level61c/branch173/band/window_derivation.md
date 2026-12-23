# Window of the h=173 band scan (derivation, appendix style)

Labels: PROVED = algebra written out here; CHECKED = exact GP arithmetic (scripts win.gp, chk.gp, alg.gp in this folder); MEASURED = read from files.

## 0. Setting and notation
W: a set of 59 primes, S = S(W) = sum 1/p > 2. Split W = Z | Z'. a = sigma(Z), b = sigma(Z'), a+b = S.
D = prod Z, N = sum_{p in Z} D/p (so a = N/D); D', N' likewise for Z' (b = N'/D'). Delta = DD' - NN', eps = 1 - ab = Delta/(DD'), rho = D'/D.
Two primes u, y not in W, both > T* (T* = 3e7). U = W u {u,y} = P u Q disjoint, sigma(P) sigma(Q) = 1, rigidity N(P) = D(Q), N(Q) = D(P) (D(X) = prod X, N(X) = sum D(X)/p).
Write r1 < r2 for the roots of x^2 - S x + 1 (real as S > 2), d = r2 - r1 = sqrt(S^2-4), r1 r2 = 1, r1 + r2 = S.
Key identity: eps = 1 - a(S-a) = (a - r1)(a - r2). So eps > 0 iff a < r1 or a > r2, and for a < r1: eps = (r1-a)(r2-a). [PROVED]

## 1. The three cases
Convention for case (i): u is the tail joined to Z, y the tail joined to Z' (this is the labelling for which the task's formulas y = (ND'+D^2)/Delta, u = (N'D+D'^2)/Delta hold: the tail on Z' gets the N-formula). [CHECKED, alg.gp]

(i) Opposite sides. P = Z u {u}, Q = Z' u {y}. sigma(P) sigma(Q) = (a+1/u)(b+1/y) = 1.
  Single-equation consequence (no rigidity needed): eps = a/y + b/u + 1/(uy).          (1)
  Rigidity: N(P) = N u + D = D(Q) = D' y and N(Q) = N' y + D' = D(P) = D u. This is a linear system in (u,y) of determinant -Delta; solving:
  (u = tail on Z, y = tail on Z'; the formulas below are the solution)
     u*eps = b + rho,   y*eps = a + 1/rho.                                              (2)   [PROVED; numerically CHECKED]
  (1) and (2) are consistent: dividing (1) by eps and inserting (2), the identity reduces to (b+rho)(a+1/rho) - b(a+1/rho) - a(b+rho) = 1 - ab = eps.
  Bound: u, y > T* in (1): eps < (a+b)/T* + 1/T*^2 = (S + 1/T*)/T*.                     (3a) [PROVED]
  (Also (2) gives the sharper, split-dependent eps < (b+rho)/T* and eps < (a+1/rho)/T*; the scan's "rho-aware" stage B uses this.)
  Which side is which does not matter for (3a): the reversed assignment is (i) with Z, Z' renamed.

(ii) Same side A: both tails with Z. P = Z u {u,y}, Q = Z'. (a + 1/u + 1/y) b = 1.
  Rigidity: N(Q) = N' = D(P) = D u y  => uy = N'/D = b rho (so D | N'); N(P) = N u y + D(u+y) = D' => u+y = (D' - N N'/D)/D = Delta/D^2 = eps rho.
  So u, y are the roots of t^2 - eps rho t + b rho = 0.                                    (4A) [PROVED; CHECKED]
  With tau = 1/u + 1/y = (u+y)/(uy) = eps/b: eps = b tau, tau < 2/T*.                     (5A)
  Exact determination of b: b(S - b + tau) = 1, i.e. b is a root of x^2 - (S+tau)x + 1, b in {r1(S+tau), r2(S+tau)}, with r2(S') = (S' + sqrt(S'^2-4))/2 increasing in S'.
  Hence eps = b tau <= tau r2(S+tau) < (2/T*) r2(S + 2/T*).                                (3b) [PROVED]
  (Only tau enters monotonically: both tau and r2(S+tau) increase with tau, and tau < 2/T* strictly since u != y.)

(iii) Same side B (mirror): both tails with Z'. (a)(b + 1/u + 1/y) = 1, uy = N/D' = a/rho, u+y = Delta/D'^2 = eps/rho, eps = a tau, a in {r1(S+tau), r2(S+tau)}:
     eps < (2/T*) r2(S+2/T*).                                                              (3c) [PROVED; CHECKED]
  If the scan normalises sigma(Z) < sigma(Z') (a < r1), then in B a = r1(S+tau) < r1, giving the smaller eps < 2 r1/T* ~ 1.98/T*; in A, b = r2(S+tau).

## 2. Common constant
Let c(S) = 2 r2(S + 2/T*) = 2 r2' . Claim: for S > 2, T* >= 1/d... precisely if 1/T* < d, then S + 1/T* < c(S), so (3a) <= (3b) = (3c) <= c(S)/T* .
Proof: c(S) > 2 r2(S) = S + d (since 2 r2 = S + d) and d > 1/T*. [PROVED]
So in every case, for u,y > T*:  0 < eps < c(S)/T*.                                       (6)
Further, r2' <= r2/(1 - tau/d) with tau = 2/T* (convexity: r2(S+tau) <= r2 + tau r2/d ... ), so c(S) <= 2 r2 /(1 - 2/(d T*)): this is the form quoted in COVERAGE.md (with d = sqrt(S^2-4) = r2 - r1). [CHECKED numerically; analytic proof of the inequality not written out here, but the exact c(S) is used instead]

## 3. Numbers (exact rational S; 60-digit reals) [CHECKED, win.gp]
Families (line 1 of band/in2/W2_*.txt, W3_*.txt, all 128 files; 59 distinct primes, max 283):
  W2 = {primes <= 283} \ {173, 281},   W3 = {primes <= 283} \ {173, 277}.
|            | W2                 | W3                 |
| S - 2      | 1.03373534e-4      | 5.19840920e-5      |
| d = sqrt(S^2-4) | 0.0203348180  | 0.0144200926       |
| r1, r2     | 0.98988427778, 1.01021909576 | 0.99281594575, 1.00723603834 |
| (3a) S+1/T* | 2.0001034         | 2.0000520          |
| 2 r2(S)    | 2.0204381915       | 2.0144720767       |
| c(S)=2 r2(S+2/T*) (exact, (3b),(3c)) | 2.0204448144 | 2.0144813870 |
| 2 r2/(1-2/(d T*)) | 2.0204448154 | 2.0144813900 |
| COVERAGE constant | 2.02045 (>= c(S): yes, margin 5.2e-7) | 2.01449 (>= c(S): yes, margin 8.6e-7) |
| 2.0206 - c(S) | 1.55e-4         | 6.12e-3            |
So the constants 2.02045 and 2.01449 in COVERAGE.md are the same-side bound (cases ii/iii), NOT the opposite-side one; they are valid (rounded up from exact c(S)), and the formula 2 r2/(1-2/(d T*)) with d = sqrt(S^2-4) is an upper bound for c(S) [equal to 1e-9 relative].
The opposite-side bound S + 1/T* is ~2.0001 for both families, smaller than c(S) by d - 1/T* ~ 0.0203 (W2), 0.0144 (W3).

## 4. One window for all cases and both families
Claim: eps < 2.0206/T* is necessary for any solution with u, y > T*, in each of (i), (ii), (iii), for W2 and for W3. PROVED: by (3a),(3b),(3c) and section 2, eps < c(S)/T* with c(W2) = 2.0204448..., c(W3) = 2.0144814..., both < 2.0206. No counterexample; cases (i) are strictly inside the window. For W3 the window is looser than needed by 6e-3 (0.3%), for W2 by 1.55e-4 (0.008%).
Direction: a necessary condition. A completion (u, y > T*) implies eps(Z) < c/T* for the split induced by the solution. A scan that enumerates EVERY split with 0 < eps < c'/T* for some c' >= c(S) therefore covers all completions; a larger window is safe (only costs time), a smaller one is unsound. The window is therefore valid only as an upper bound on eps; and "no hit in the window" proves "no solution with u, y > T*" for that W.

## 5. Window as a subset-sum band
eps = (r1 - x)(r2 - x) for x = sigma(Z) < r1 (equivalently Z' with x > r2; unordered split, so one normalises sigma(Z) < sigma(Z')). eps < c/T* iff x > x_lo := (S - sqrt(S^2 - 4 + 4c/T*))/2, so the band is x in (x_lo, r1), of absolute width ~ c/(d T*) (3.31e-6 for W2, 4.67e-6 for W3 at c = 2.0206), i.e. sigma(Z) lies within relative width ~eps/ab-ish = c/(T*) of 1/sigma(Z'): ab = 1 - eps with eps < c/T* = 6.74e-8 means sigma(Z) in (1/b)(1 - c/T*, 1). The scan enumerates subset sums x of W (split n1 | n2 = 19 | 20 primes, meet in the middle, plus 2-adic/class filters) falling in this band. [Band edges: MEASURED below.]
MEASURED/CHECKED against the 128 production inputs band/in2 (64 per family): in each family all 64 files carry the identical window; xlo/2^100 equals floor of x_req for c = 2.0206 (eps(xlo) T* = 2.0206000000000000000000001731 (W2), 2.0206000000000000000000000420 (W3), so xlo is within 0.36 resp. 0.12 units of 2^-100 BELOW the exact edge: conservative), xhi = floor(r1 2^100), r1, r2, sigma lines equal floor(r1 2^100), floor(r2 2^100), floor/nearest(S 2^100) (W2: sigma line 2535432241978980298429658999476, W3: 2535367098121933997600927331852; not re-derived to the last digit, only r1, r2 and the xlo edge were).

## 6. Verdicts
1. Eq. (1), (3a) opposite window: PROVED (uses only sigma(P)sigma(Q) = 1).
2. Eq. (2) u eps = b + rho, y eps = a + 1/rho: PROVED from rigidity (needs N(P)=D(Q), N(Q)=D(P)); CHECKED on a numerical instance. Tail labelling: u joins Z (u = (N'D+D'^2)/Delta), y joins Z' (y = (ND'+D^2)/Delta); the task statement's "(u with Z', y with Z)" is the reverse naming — formulas hold as stated if u is the tail joined to Z, i.e. with the tail joined to Z' called y. Either naming is a symmetry.
3. Same side A: uy = b rho, u+y = eps rho: PROVED from rigidity; mirror B: uy = a/rho, u+y = eps/rho: PROVED; both CHECKED numerically.
4. eps = tau*b exactly, b = a root of x^2-(S+tau)x+1, hence eps < (2/T*) r2(S+2/T*): PROVED. The COVERAGE.md form "2 r2/(1-2/(dT*)), d = sqrt(S^2-4)" is a valid upper bound for it: CHECKED numerically (equal to 1e-9), analytic inequality r2(S+tau) <= r2/(1-tau/d) NOT proved here (not needed).
   ASSUMPTION worth stating in the document: in case A the large b = r2(S+tau) branch occurs (tails on the smaller-sigma side); the bound uses the larger root so no assumption on which side is which is required.
5. Constants 2.02045 (W2), 2.01449 (W3): VALID (>= exact c(S) by 5.2e-7, 8.6e-7); the rounding 2.0206 is valid with margins 1.55e-4, 6.1e-3. Nothing too tight.
6. Single window 2.0206/T* valid for (i),(ii),(iii) and both families: PROVED/CHECKED.
7. Hypotheses used: S > 2 (real roots); u, y distinct primes > T* (strict); u,y not in W (so tails are extra terms); T* < 1/d ... precisely 1/T* < d (true: d = 0.0203, 0.0144, 1/T* = 3.3e-8) for the comparison of case (i) with (ii)/(iii) (not needed for the window since (3a) <= window anyway).
8. Edge not covered by the window text: a split with x in (floor(r1 2^100)/2^100, r1) i.e. eps < ~1e-25, which the integer-scaled scan (xhi = floor r1) excludes, and the finite precision of 1/p in 2^-100 units. eps = Delta/(DD') could in principle be smaller than 1e-25 (DD' ~ 10^100+), so the claim "all splits with eps < window are scanned" needs either an exactness argument for the scan's handling of eps ~ 0 or a separate argument (e.g. eps = 0 impossible since S irrational-ish...; eps < 1e-25 means ab = 1 - eps, sigma(P) sigma(Q) near 1 with only 2 tails: u eps = b + rho >= rho and y eps >= ... forces u > 1e25 rho; for rho not tiny this gives enormous tails; the scan's 'NOFLOAT' exact re-verification is the only guard). Status: OPEN/UNVERIFIED here; flag in COVERAGE.md weak points. (I did not read bandscan8.rs for how it treats x within 2^-100 of r1.)
