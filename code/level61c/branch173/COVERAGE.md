# h = 173: coverage note (2026-12-23; computer-assisted; read by an independent reader twice, no hole; see section 9 for status)

Purpose: one place that states WHICH configurations of a |U| = 61 solution with smallest missing prime 173 each computation covers, with the evidence and the status of each link. It consolidates STATE.md and gates A-E. Labels: PROVED (document), COMPUTED (a run, gated), CLAIM (stated here, still to be confirmed against code or text), OPEN.

## 0. Setting
U = P u Q, |U| = 61, P and Q disjoint (Rigidity theorem, erdos307-core.tex, "Disjointness": a common prime r would divide D_P and N_P = D_Q while gcd(N_P, D_P) = 1) [PROVED]. h = 173 = smallest prime not in U, so U contains the 39 primes <= 167 and omits 173.
y = max U; core M = U \ {y} (60 primes); S(M) = sum of 1/p over M; the relation sigma(P) sigma(Q) = 1 forces S(M) + 1/y > 2 (paper prop:l61n149 proof) [PROVED in the document]. u = max M, W = M \ {u} (59 primes, containing the 39 primes <= 167).
T* = 3e7. All claims below are for this branch only.

## 1. Case split on the core M (gates/gateC.md, rewritten)
| Case | Condition | Covered by | Status |
|---|---|---|---|
| 1 | S(M) <= 2 - 1e-8, so y < 1e8 | height bound prop:l61height | PROVED modulo that proposition (computer-assisted) |
| 2 | 2 - 1e-8 < S(M) < 2, u <= 6400 | the 71 cores sub/subcritical_71.txt; wheel173 to 2.4e10 > max ymax 2.33e10, survivors 0 | COMPUTED. Independent count with pool to 3e6 gave 77 (gateA): the 6 extra are: five with n1(W) = 3 mod 4 (die by prop:onemodfour) and (..,283,18059) = GAP 1 |
| 2b | the GAP 1 core W18057 u {18059} (2 - S = 5.67e-9, ymax 1.76e8 > 1e8) | gap/gap1_core.txt, wheel to 2e8, survivors 0 | COMPUTED |
| 3a | S(M) > 2, all primes of M <= 6400 | generic list: 2,327,599 cores (nearh173_count.rs; counts for B = 400 .. 6400 saturate: 949,989 / 2,239,906 / 2,308,265 / 2,321,391 / 2,327,599). Tail y <= 2e12 by wheel173 (survivors 0), y > 2e12 by mitm173 (generic/log.txt "stage C done": 107 + 99 blocks, FULL 0) | COMPUTED; list re-derived independently (gateA, sets equal, no duplicates, 20,000 sampled lines exact S > 2); mitm173 = branch167 mitm_fast on 3000 generic cores (gateD) |
| 3b | S(M) > 2, u = max M > 6400 | then d = 2 - S(W) < 1.5625e-4 (or S(W) > 2); ALL such W enumerated by gateC (pool 2e5, 13 sets): three with S(W) > 2 (W1, W2, W3), five with d < 1e-4, two with 1e-4 <= d < 1.5625e-4 | see 4, 5, 6 |
| 4 | W in {W1, W2, W3} (S(W) > 2), u, y free primes not in W | mod-4 law prop:onemodfour: W1 (n1 = 27) has no completion; W2, W3 (n1 = 26) force u, y = 3 mod 4. Then min(u,y) <= T*: step 1; both > T*: band scan | PROVED (law) + COMPUTED |
| 5 | near-critical W, 2 - 1e-4 < S(W) < 2 | five sets (1/d = 58051, 14573, 10664, 35785, 18057): three have n1 = 3 mod 4 and die; the two live (10664, 18057) give 1641 cores W u {u}, u = 3 mod 4, S > 2 (nc/): wheel y <= 2e12 survivors 0, mitm 100 blocks done ("NC DONE" 21:39) | COMPUTED; "not independently gated" except through the gated tools |
| 6 | the d = 1.4854e-4 set (1/d = 6732.006, max 293, n1 = 28; GAP 2) | 398 cores W u {u}, u = 1 mod 4, 179 <= u <= 6733, S > 2 (gap/gap2_cores.txt): wheel survivors 0 (88 s), join y > 2e12 done ("GAP DONE" 22:31). The set with 1/d = 7133 has n1 = 27 and dies by the mod-4 law | COMPUTED |

The ten truncated loops of nearh173_count at B = 6400 are exactly the ten W of case 3b (3 with S > 2, 7 with d > 0 and 1/d > 6400: 58051, 14573, 10664, 35785, 6732, 18057, 7133) [CHECKED 2026-12-23: loop mapping by Sonnet seat, containment re-checked by an independent enumeration (close1)].

## 2. Step 1 for W2, W3 (min(u, y) <= T*)
Statement S1 [CHECKED in code 2026-12-23 by the independent reader: wheel173.rs lines 202-271 do not assume y > u; mitm173 derives y from splits of the 60-core with no upper cap]: for every prime u <= T*, u = 3 mod 4, u not in W, the core W u {u} has every completion y (any size, y not in W u {u}) either closed or enumerated, by: (a) u-sieve and witness filters (wit_deep: 1,939,154 kills, sampled check 8,086 of 8,086 confirmed; rs_run closes cores by exact local roots, rs_verify re-verifies); (b) wheel173: y <= 2e12 by direct enumeration; (c) mitm173: y > 2e12 by enumeration of the SPLITS of the 60-core (y is derived from the split, so there is no upper cap on y in (c)).
Why the roles of the two tails do not matter: the tails u, y are an unordered pair; if min(u, y) <= T* then the smaller one plays "u" in a core W u {u}, and the other is the free tail y; wheel173/mitm173 do not assume y > u [CLAIM: gateC says "to be confirmed in code"; if y < u is allowed, y < max W is covered by the generic list since all primes <= 6400 there].
Inputs: 574,824 survivor cores (u = 3 mod 4, u <= 3e7, surviving the u-sieve to 1e8); of these 459,916 open after stage A, all run through wheel173 and mitm (FULL 0). Sample (998), small (537) and scale (19,822) sub-runs are part of the 574,824 or disjoint from it as documented in STATE.md "HOW TO RESUME" [bookkeeping: CLAIM].
Weak points to be read by the reader: the u-sieve (usieve.rs) was validated against brute force only up to 1e5 (STATE.md), not up to 1e8; the generic and subcritical counts come from one program (nearh173_count.rs) plus the independent count of gateA; primality in rs_run/rs_verify is PARI isprime only (no portable certificates for h = 173).

## 3. Band scan (u, y > T*)
Window: both tails > T* forces eps = 1 - sigma(Z) sigma(W \ Z) < (S + 1/T*)/T* (opposite sides) and eps < 2 r2/(1 - 2/(d T*))/T* (same side), giving constants 2.02045/T* (W2), 2.01449/T* (W3), rounded up to 2.0206/T* (Sonnet check on paper, 2026-12-22; later exact algebra check 2026-12-23: u eps = b + rho, y eps = a + 1/rho). Scan: bandscan8 (gated against bandscan5/7 and plants), 128 jobs (64 per family, stride 4096 slices), finished 05:21; 479,159 NOFLOAT dumps re-verified exactly in GP (449,375 opposite, 15,560 same-side A, 14,224 same-side B): 0 hits, 0 SURV [COMPUTED].
Weak points: the window derivation is in seat notes and a Sonnet paper check, not in the document; the scan filters (2-adic conditions, class table, residue filter) were gated by dump-subset checks and independent GP flag checks but not proved in the document; the same-side tests rely on D | N' (A) and D' | N (B).

## 4. What is NOT claimed
Not claimed: any branch h >= 179; a formal (Lean) proof; independence from PARI isprime. Items listed as open on 2026-12-23 morning (rs_verify on the remaining chunks, independent reader, loop mapping, nc/gap containment, window derivation, band-edge sliver) are all closed: see sections 7-8 and STATE.md. Remaining caveats: see CLOSURE_DRAFT.md.
No closure statement for h = 173 until: rs_verify finishes on the remaining 40 certificate chunks (running, gates/run_verify_rest.sh); an independent reader has gone through sections 1-3; the ten truncated loops are mapped (seat running). No release, no paper change, nothing pushed.

## 5. Checklist for the independent reader
1. Is every |U| = 61 configuration with smallest missing prime 173 in exactly one row of section 1 (or excluded by a cited PROVED statement)?
2. S1: confirm in wheel173.rs/mitm173.rs that y is not assumed larger than u, and that the mitm has no cap on y.
3. Are the 1/d thresholds (1e-4, 1.5625e-4, 2 - 1e-8) consistent with B = 6400 and with the height bound 1e8?
4. Are the three T* regions (u <= T*, y free; u, y > T*) exhaustive?

## 6. The ten truncated loops, mapped (seat, 2026-12-23; instrumented copy /private/tmp/claude-501/s/877942808461/scratchpad/loops10/c.rs reproduces 2,327,599 cores and "truncated loops: 10"; all ten events are at depth 20, k = 1: each is a full 59-set W whose 60th prime u runs off the candidate list at B = 6400)
| # | W (free primes after 173) | 2 - S(W) | 1/(2-S(W)) | Covered by |
|---|---|---|---|---|
| 1 | ..269,271,277,281 | -1.2852e-4 | - | W1: dies by mod-4 law (n1 = 27) |
| 2 | ..269,271,277,283 | -1.0337e-4 | - | W2: step 1 + band scan |
| 3 | ..269,271,277,293 | 1.7226e-5 | 58051 | n1 = 27: dies by mod-4 law |
| 4 | ..269,271,281,283 | -5.1984e-5 | - | W3: step 1 + band scan |
| 5 | ..269,271,281,293 | 6.8616e-5 | 14573 | n1 = 27: dies by mod-4 law |
| 6 | ..269,271,283,293 | 9.3765e-5 | 10664 | live: nc/ (cores u = 3 mod 4, S > 2) |
| 7 | ..269,277,281,283 | 2.7945e-5 | 35785 | n1 = 27: dies by mod-4 law |
| 8 | ..269,277,281,293 | 1.4854e-4 | 6732.006 | live: gap/gap2_cores.txt (GAP 2) |
| 9 | ..271,277,281,283 | 5.5380e-5 | 18057 | live: nc/ (+ GAP 1 core u = 18059 by wheel to 2e8) |
| 10 | ..263 omitted variant (251,257,269,271,277,281,283) | 1.4019e-4 | 7133 | n1 = 27: dies by mod-4 law |
So the log phrase "truncated loops 10 = the infinite W1/W2/W3 u > B" is imprecise: 3 loops are the infinite S > 2 families and 7 are finite subcritical tails (u < 1/(2-S), all above 6400) cut by B. The seat did not itself check how each of the 7 is covered; the "Covered by" column is from gateC.md (five W with d < 1e-4, plus the 6732 and 7133 sets) and still has to be confirmed by the independent reader (nc/ must contain every core with 6400 < u < 1/d for the two live sets, gap2 all 398 for 6732).

## 7. Repairs after the independent reader (2026-12-23)
**7.1 Mass lemma (makes the pool bound 2e5 irrelevant).** Let W = (39 primes <= 167) u X with X a set of 20 primes >= 179. Sum 1/p over the 39 small primes = 1.91162; sum 1/p over the 19 smallest primes >= 179 is 0.08495 (so 1.99657 in all), and the 20 smallest give 2.00013 (GP, reader). If S(W) > 2 - 1/6400 then sum over X > 0.08822. Removing the largest element w of X leaves 19 primes with reciprocal sum <= 0.08495, so 1/w > 0.00327 and w <= 305. Hence every W of case 3b has max prime <= 305 (the 13 sets have max <= 307 by exact enumeration; the reader's DFS over [179, 3000] gives the same 13 sets). PROVED (elementary) + CHECKED (GP).
**7.2 The mod-4 step, stated in full.** prop:onemodfour: n1(U) = 2 mod 4 where n1 counts the primes = 1 mod 4 in U (for 2 in U, |U| odd). Here U = W u {u, y}, so n1(U) = n1(W) + e with e = #{tails = 1 mod 4} in {0,1,2}. Then n1(W) = 27 gives n1(U) in {27,28,29}, never 2 mod 4: the family dies (W1 and rows 3, 5, 7, 10 of section 6). n1(W) = 26 forces e = 0 (u, y = 3 mod 4: W2, W3). n1(W) = 28 forces e = 2 (u, y = 1 mod 4: the 6732 set). n1(W) = 25 would force e = 1. [PROVED given prop:onemodfour; the case table is elementary.]
**7.3 Bookkeeping of cores (done by sorted comparison, scripts /private/tmp/claude-501/s/877942808461/scratchpad/book/fam.awk).** full/all_cores.txt (574,824 lines) is, as a set of (family, u), IDENTICAL to {survivors u <= 3e7 of sieve/surv_W2_T1e8.txt and surv_W3_T1e8.txt}: W2 287,493 + W3 287,331, all u = 3 mod 4, no duplicates. sample/sample1000_cores.txt (998) and small/cores_small.txt (537) are subsets of all_cores.txt, disjoint from each other, no NOFAM lines. So the full run's input already contains the sample and small cores (their separate runs are redundant, not missing). Stage A counts: 574,824 = 114,908 (cert) + 459,916 (open); stage C files 200,000 + 200,000 + 59,916 = 459,916 (gateB, STATE). CHECKED. Still not checked line by line: that the stage-C files equal the open list as a set (counts only).
**7.4 u-sieve at scale (CHECKED):** gates/usieve_check.out, usieve_check2.out: 3,000 sampled killed u in (1e5,3e7]: 2,694 had an independently found witness <= 3e6, the other 306 all had one in (3e6,1e8] (306 of 306); 800 sampled survivors: none has a witness <= 3e6.
**7.3b** The stage-C files full/mc_0 + mc_1 + mc_2 are, after sorting, byte-identical (md5 5ddddc82...) to the concatenation of full/rs/*.open (459,916 distinct lines): the join was run on exactly the open cores. CHECKED. (The generic/mc_0, mc_1 files were not compared the same way.)

## 8. Window derivation (added 2026-12-23)
Full derivation, constants and scripts: band/window_derivation.md (Sonnet seat win1, algebra only; scripts win.gp, chk.gp, alg.gp in the seat folder). Result: one window eps < 2.0206/T* is valid for opposite sides, same-side A and same-side B, for W2 and W3 (exact same-side bounds 2.0204448 and 2.0144814; opposite bound 2.0001034/2.0000520; 2.0206 exceeds all). PROVED (opposite: eps = b/t1 + a/t2 + 1/(t1 t2) from sigma(P)sigma(Q)=1; same side: eps = tau*b with tau = 1/u+1/y < 2/T*). Same-side formula in section 3 is justified numerically only; the derivation does not need it.
CLOSED 2026-12-23: the sliver (xhi/2^100, r1), eps below ~1.6e-32, was not scanned by the production run. Closed by (a) rescan of the window [xhi-60, xhi] with the same binary (NOFILTER=1, 128 jobs, 2,097,152 blocks, 0 window entries, 0 nonpos) and (b) an independent meet-in-the-middle (band/edge1/mitm.rs, split 15|22|22, scale 2^110): W2 0 hits (74,741,564,664 pairs), W3 0 hits (75,178,871,394 pairs). MEASURED; floor-sum bound (computed sum within 59 units below true sigma) argued by hand.

## 9. Status (2026-12-23 evening)
Final independent read (Sonnet): READY WITH CAVEATS; no hole in the case split, no wrong number. Caveats: witness kills (1,939,154) sample-checked only; u-sieve single implementation (scale check by sampling); window and filter soundness in notes, not in the paper; single implementations of wheel173/mitm173/nearh173_count/bandscan8. A Fable seat is bringing these to the h <= 167 standard (second route for all witness kills, second u-sieve, paper section draft): see branch173/final/. The md5 3ddb7e5e6d8d4e8a689abdfa2742443b quoted for the generic list is that of the SORTED list (generic_cores.txt itself has md5 75954334...); gateD item 4 (sha256 mismatch of generic_cores.txt and all_cores.txt, regenerated) is superseded by the later bookkeeping (section 7.3).

## 10. Strengthening (2026-12-23 night; files in final/)
- Witness kills: second route (final/wit2.rs, independent Rust) confirms 1,939,154 of 1,939,154 kills, 0 survivors killed (CHECKED; reviewed by a Sonnet seat: certificate = paper step (ii), 200+200 negative controls behave, mutants detected).
- u-sieve: second implementation (final/usieve2.rs) reproduces the survivor sets to 1e8 exactly (W2 891,884; W3 891,421); every killed u <= 3e7 re-verified directly (641,554 / 641,716). CHECKED, reviewed.
- Subcritical: independent enumeration (final/subcrit.rs) = 77 = 71 + 6; ten sets with u > 6400. CHECKED, reviewed.
- Float screen of bandscan8: rigorous bound tol_true = 1.4e-15 s + 2e-30/eps^2 vs code 1e-14 s + 1e-28/eps^2 (PROVED to first order in the same-side near-degenerate case; Sonnet seat tol1, 764,000 opposite hits, max |err|/tol = 0.072).
- Mass lemma: proof bound w < 305.45; consequence w <= 293 (next prime 307). The statement 'the 13 sets have max <= 307' is loose; true maximum 293.
- Open small items: 31,441 (COVERAGE, line 1917 of erdos307.tex) vs 31,442 (line 2904) count of families: UNCLEAR, to trace; paper_changes.md must handle the Lean label mapping of cor:l61n167 (lean/Check.lean, lean/COVERAGE.md, six L61*.lean files) or keep the label and add a new one; typo 0.0032739 -> 0.0032737 in the .tex section.
- RESOLVED 2026-12-23 (release prep): (1) 31,441 vs 31,442 is not a defect: 31,441 is the number of 59-sets with S(W) > 2 left by the law modulo 4 (cfbound/fam_alive.txt, 12,276 + 6,466 + 12,699); the k = 12 side computation uses a window S(W) > 2 - 2^-30 - 1/Z_12, which contains one more set (49,962 instead of 49,961, 31,442 after the law). From 179 on: 31,441 - 2 = 31,439. (2) Label: cor:l61n167 is kept unchanged (its statement stays true and is what the side-count section uses); the new statement is cor:l61n173, proved from cor:l61n167 and prop:l61n173. (3) Mass lemma: the exact sums are 1.9116240570 + 0.0849457476 = 1.9965698046 (GP), 2 - 1/6400 - 1e-8 - 1.9965698046 = 0.0032739354, w < 305.44; the paper text now uses the rounded 1.996571, giving 0.003272 and w < 305.7; either way w <= 293. The 19 smallest primes above 173 are 179..277 (the draft said 271).
