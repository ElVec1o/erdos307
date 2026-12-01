# Part of level 61 by forced completion (talk, 50 minutes)

Subject: Proposition `prop:level61cores`. Written from the paper alone, then checked against it.

## Setting

Erdős Problem #307 asks for finite sets of primes P, Q with (sum of 1/p over P) × (sum of 1/q over Q) = 1. Write a and b for
the two products, n' for the arithmetic derivative of a squarefree n (the sum of n/p over p dividing n), and σ(n) = n'/n. A
solution is a pair with a' = b and b' = a. Known inputs: gcd(a, b) = 1 (rigidity), σ(a) + σ(b) > 2, and every solution uses at
least 61 primes. This talk concerns solutions with exactly 61 primes. The existence question is open.

Name the solution so that the largest prime q of ab divides a, and write a = qd, b = e. The integer d is the core; d = 1 is
impossible. Put t = d/d', k = 60 − ω(d). Let A_1 < A_2 < ... be the primes dividing neither d nor d', S_m the sum of the
reciprocals of A_1, ..., A_m, and E_m their product. (Here q is a prime, unrelated to the set Q.)

## A motivating example

Take d = 858 = 2·3·11·13, so d' = 859 and k = 56. The primes 5, 7, 17, ..., 73 are forced to divide e. Write e = Rr with r the
largest prime of e: then R has 55 primes, and r is determined by R. The search lists 18,187,771 such R; 45 need an exact check;
in each the forced r is not an integer. So no 61-prime solution has core 858.

## The idea

Fix all primes except q and the largest prime r of the other side. The two cycle equations are linear in q and r, so both are
explicit quotients in the other primes. One chooses the core d, lists the admissible R, whose reciprocal sum must lie in a
short interval, computes r, and keeps R only if r is an integer. The reduction is due in its main lines to I. O. Bado (private
communication); the enumeration over families of cores is the author's.

## The result and the outline

Proposition. Let F1 be the squarefree d > 1 with all prime factors at most 61 and at most 10 prime factors, and F2 the
squarefree d with 1 < d < 2^58 and all prime factors at most 47. No solution with 61 primes has its core in F1 or F2.

1. e = d + qd'; the primes of e divide neither d nor d'; e has k primes; σ(e) = t − d²/(d'e). Every prime l ≤ 73 not dividing
   d divides e, because 61 primes omitting such an l have reciprocal sum below 2. Hence no such l divides d'.
2. Mass: with t_k = t − d²/(d'E_k) one needs S_k ≥ t_k. If S_{k−2} + 2/C < t_k for some C ≥ A_{k−2}, at most one prime of e is
   at least C.
3. r is forced by R (the lemma below), and t − 1/m < σ(R) < t, where m is the largest prime of R.
4. A computer lists every such R and checks that r is never an integer.

## One lemma in full

Lemma. Let r be the largest prime of e, R = e/r, and Δ = dR − d'R'. Then rΔ = d'R + d², qΔ = R² + dR', and
t − σ(R) = (1 + d²/(d'R))/r. If moreover d²/(d'R) < 1/m, then t − σ(R) < 1/m.

Proof. Since e = Rr with r a prime not dividing R, e' = R'r + R. The equation b' = a reads qd = R'r + R, and a' = b, with
a' = d + qd', reads Rr = d + qd'. From the second, q = (Rr − d)/d'. Substituting in the first gives
d(Rr − d) = d'(R'r + R), that is r(dR − d'R') = d'R + d². This is the first identity. Next multiply qd = R'r + R by Δ and use
it: qdΔ = R'(d'R + d²) + R(dR − d'R') = d²R' + dR². Divide by d. Now Δ = Rd'(d/d' − R'/R) = Rd'(t − σ(R)), and dividing the
first identity by rRd' gives t − σ(R) = (1 + d²/(d'R))/r, which is positive, so σ(R) < t. Finally r and m are distinct primes
with r > m, so r ≥ m + 1; if d²/(d'R) < 1/m then t − σ(R) < (1 + 1/m)/(m + 1) = 1/m. ∎

## What is computer-assisted, and how it was checked

For each core the program discards it if a prime l ≤ 73 not dividing d divides d', or if S_k < t_k (tested with a safety margin
of 10^-25 in place of the tiny correction in t_k). Otherwise it chooses C just above 2/(t − S_{k−2}) and verifies
A_{k−2} ≤ C; no core fails this. Then R consists of the forced primes and primes chosen in (73, C), found by depth-first search
in integer arithmetic with unit 2^-100. Reciprocals are rounded down; pruning and listing use a slack of 1000 units, more than
the rounding error, so no R in the window is lost.

For a listed R the program computes x, the reciprocal of the computed value of t − σ(R). If x ≤ 10^9, then for any solution x
lies within 10^-9 of r. It flags every R at the boundary of the window, every R with x > 10^9, and every R whose x is within
10^-6 of an integer. Each flagged R is tested in exact integer arithmetic (PARI/GP) for whether (d'R + d²)/Δ is an integer.

| | F1 | F2 |
|---|---|---|
| cores | 199,139 | 32,765 |
| discarded (forced prime divides d') | 132,730 | 20,372 |
| discarded (mass) | 56,520 | 10,607 |
| enumerated | 9,889 | 1,786 |
| sets R | 41,150,588,575 | 7,821,295,377 |
| flagged | 82,877 | 15,810 |

The families overlap, so the columns are not to be added. No flagged set gives an integer r. For d = 858, 1722 and 770 the
number of sets with largest prime at most 311 was recounted directly in PARI/GP and agrees with an instrumented copy of the
search. There is no test on a known solution, because none is known. For unflagged sets the argument is the error bound.

## What is not proved

Level 61 is not closed. Nothing is said about cores outside F1 and F2: those with a prime above 61, those with more than ten
primes and a prime above 47, and the two products of more than ten primes at most 47 that are at least 2^58. The proof is not
formalised. The method as it stands does not reach the remaining cores.

## Open questions

Can the families be enlarged enough to matter, or do the other cores need a different argument? Can the enumeration or its
error argument be formalised? Others have stated that at level 61 every prime up to 139 lies in P or Q (we reproduced this up to
109 only and do not use it): does a larger forced range shrink the search usefully?
