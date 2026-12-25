# branch 179 verification (seat run 2026-12-25 12:2x-; read-only on generic/ and tails/ data; no Python; nice 19)

Labels: CHECKED = recount/independent re-run agrees; MEASURED = observed number; PROVED is NOT claimed (needs a clean review round and the paper statement).

## 1. Independent recount from raw files -- CHECKED (76 PASS, 0 FAIL)
Command: `nice -n 19 ./verify179_recount.sh > verify179_recount.out` (bash/awk/md5; ignores q/done). Wall 42-62 s. Output md5 in verify179_recount.out (file itself).
Script md5 b0cd18547a32bd666cc0409b0cc54762.
- generic_cores 3,871,701 lines; sorted md5 bfbf3eb382346c7dabcfdb0c64e06f5e = STATE.md; 65 chunks rs/NN.{s1,cert,open}: cert+open = s1 in every chunk, every rs.log 'DONE ... HIT 0'.
- wit_deep survivors total 680,799 = sum of s1 lines; open total 557,088 = open_all (no duplicates, all in generic_cores, = cat rs/*.open).
- wheel: 32/32 groups 'DONE L 2e12 ... survivors 0'; group core counts sum to 557,088.
- generic mitm: plans mcA_0 101, mcA_1 96, mcR_0 83 blocks; every b###.line present with BLOCK k ... full 0 (280 lines); equals the BLOCK line in its call_*.out (tq/tl/wall stripped); every call file (13+12+11 = 36) holds exactly its 8 blocks (as a SET: in call_48 and call_56 of mcA_0 the lines are in order 49 48 51 50 ..., a harmless ordering from the older multithread path; no gap or overlap) and a FULL 0 line. mcA_0+mcA_1+mcR_0 = 557,088 cores, sorted md5 equal to open_all. 'full' field nonzero in 0 lines. times.log has ALL DONE.
- tails step 1: 8 live families + nc, per group chunks' lines = cores.txt.n = sv.log surv (F1 40206, F4 39333, F5 38758, F7 39311, F9 38886, F10 78867, F12 39940, F13 40287; nc 1843), cert+open = s1, rs HIT 0, wheel survivors 0 on every open chunk; open total 290,668 = mf_0+mf_1+mf_2 (100000+100000+90668), concatenation md5 8a6bd706070d7a9d9dd780adcbd0ba0a equal to mitm/open_all.
- tails mitm: plans mf_0 100, mf_1 101, mf_2 97 blocks; every k###.out has exactly one BLOCK line with full 0 and 'FULL 0'; 13+13+13 call files, block sets exact.
- tails middle: every chunk wheel 'survivors 0' (or no open cores), core totals F1 36604 ... equal cores.txt.n.
- band: 8 families x 64 offsets, every o_k.in 7 lines with stride line '64 k 0', .res RESULT, .ex 'hits 0 surv 0'; 8 edge.res with 64 RESULT and edge.ex 'hits 0 surv 0'; zero SURV/SAMESURV/HIT lines.
- subcritical: 99 cores, 32 groups, survivors 0, max ymax 23743919841 < 2.4e10.
- Hash fields: BLOCK hash values are per-block distinct 64-bit digests (many distinct values, 0000... for tiny blocks); no reference values exist in the repo to compare against, so they were only checked present and, via the sed-stripped line equality, identical between b###.line and call_*.out. NOT independently recomputed (that would need re-running the mitm).

## 2. rs_verify on the generic side -- CHECKED (65 of 65 chunks VERIFIED, 0 problems)
Same rs_verify.gp as h=173 (md5 5fe0895b76929182a79856359a12527e), per chunk FILE=rs/NN.s1 CERT=rs/NN.cert OPEN=rs/NN.open, GP nbthreads 1, two runners (chunks 0-32 and 33-64), started 12:27, wall 77m30s and 81m33s. Output: rs_verify.out (all 65 lines VERIFIED, no PROBLEM line). Totals from rs_verify.out (md5 ef16d21b05de07b6de4872a10e547ab9): cores 680,799, closed 123,711 (witness 0, roots only), open 557,088 = 680,799 - 123,711, matching the recount.

## 3. Law mod 4 on the 37 families -- CHECKED (0 mismatches)
Command: `cd tails; gp -q verify179_mod4.gp > verify179_mod4.out` (script md5 f09b06cabdc6f7ab422974630af2ce39). Rebuilds W = {p <= 173} u F (59 distinct primes), recomputes n1 = #(p = 1 mod 4), requires n1 + e = 2 (mod 4) (lem:l61mod4tails; Lean lean/Erdos307/L61Mod4Tails.lean, compiled per its header), and u*y = 5/prod(odd W) mod 8 for the class; compares with families.txt / near.txt.
- S > 2 families (13): n1 = 28 (class (1,1)): F1,4,5,7,9,12,13; n1 = 29 (class (1,3)): F10; n1 = 27 (dead): F2,3,6,8,11. LIVE = 8 (1 4 5 7 9 10 12 13 = live.txt), DEAD 5.
- Near S < 2 families (24): 15 live, 9 dead (n1 = 27 dead).
- The 8 live S>2 families are the infinite ones (no mass bound on the tails, window c(S)/T* band scan and middle needed); the near families have u < 1/(2-S), finite (3102..56257 for S>2 sets is 1/|2-S| = the scale).
Caveat: the mod-4 law itself is taken from the paper/Lean; this check verifies the application to the lists, not the law.

## Verdict
Coverage recount CHECKED, mod-4 CHECKED. Branch 179 can be labelled CHECKED (computer-assisted, not formalised) (rs_verify 65/65 clean). PROVED not claimed: needs the review round, a human read of the case split (tails README) and the gate/plants evidence (STATE.md Cgate 20/20, plants 32/32), none redone here.

## 4. Sliver check (release seat, 2026-12-25) -- CHECKED (one GP computation, exact rationals)
The case 2 - 1e-8 < S(M) < 2 with u > 6400 (S(W) < 2, 1/(2 - S(W)) < u) is neither in the 99 cores of stage0/near179.txt (candidates up to 6400) nor in nc (which takes 6400 < u < 1/(2 - S(W))). `tails/sliver179.gp` lists it: 26 primes over the 24 near sets (output `tails/sliver179.out`). 24 belong to sets with n1(W) = 27 (dead by lem:l61mod4tails); u = 24071 has n1(W) = 28 but u = 3 mod 4 (the lemma needs both free primes = 1 mod 4); u = 17971 has n1(W) = 26 and y < 1/(2 - S(M)) < 1.69e8, excluded by prop:l61height1e10 (no solution with max U <= 1e10). No wheel run was needed. This closes a case the queue did not cover.
