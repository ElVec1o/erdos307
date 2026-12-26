# branch 181 verification (seat run 2026-12-26; read-only on generic/ and tails/ data; no Python; nice 19)

Labels: CHECKED = recount/independent re-run agrees; MEASURED = observed number; PROVED is NOT claimed.  Status of this file: items 1, 3, 4 done; item 2 (rs_verify) IN PROGRESS (see the end).

Scripts (parameterised by H.conf / stage0 / plan files; reusable for h = 191+): `verify_recount.sh`, `verify_rs_run.sh A B OUT`, `verify_rs_summary.sh`, `verify_chain.sh`, `tails/verify_mod4.gp`, `tails/sliver.gp`.
md5: verify_recount.sh ebc828efa011f6719c07bdb8b6d37f38; verify_rs_run.sh 45e7b0c7030600e7b5ed0aeebd60759e; verify_rs_summary.sh fa71f4f65c3cdd1e8cb6c8fd83cf4b93; tails/sliver.gp 9642d94550fe7e8d58542ec19bf60525; rs_verify.gp 5fe0895b76929182a79856359a12527e (same as h = 179, 173).

## 1. Independent recount from raw files (q/done not used) -- CHECKED
Command: `nice -n 19 ./verify_recount.sh > verify_recount.out` (first run saved as verify_recount.firstrun.out, md5 3b272f34c108ee9aeed7c9588483a4d6; wall about 25 min under machine load 25).
First run: 143 PASS, 1 FAIL.  The FAIL is a mislabelled test, not a data fault: `generic/sorted.md5` (written by qunits.sh prep, line 63) is the md5 of generic_cores.txt in FILE ORDER (= stage0 SUPMD5 b22177540335a3680f5ec9e794eca88b, PASS); the file is not sorted (sort -c: disorder at line 109), and its LC_ALL=C sorted md5 is 6e3e329f58706cbe0c571fc7a3c25a66 (MEASURED).  The script was changed to compare sorted.md5 with the file-order md5 and to print the sorted md5.  A full re-run of the fixed script is chained after the rs_verify run (verify_chain.sh writes verify_recount.out); expect 144 PASS, 0 FAIL.
What the 143 PASS lines cover (h = 181):
- generic: 4,537,145 cores (= stage0 NSUP), every line 60 primes, md5 = SUPMD5; 76 chunks rs/NN.{s1,cert,open}: cert + open = s1 each, every rs.log DONE and HIT 0; s1 total 767,180 = wit_deep survivors, cert 138,594, open 628,586 = open_all (no duplicates, all in generic_cores, = cat rs/*.open) = STATE Cprep line.
- wheel: 32/32 groups `DONE L 2000000000000 ... survivors 0`, each loaded 628,586, group core counts sum to 628,586 (partition).
- generic mitm: plans mcA_00/01/02 = 104/98/96 blocks (= STATE Cprep), every b###.line holds one BLOCK line with full 0, identical (tq/tl/wall stripped) to its call_*.out line, each call file has exactly its 8 blocks and FULL 0; 298 blocks, 38 call files, 279 distinct hash fields, 0 nonzero full fields; the three files hold 628,586 cores, union = open_all (sorted md5 equal); times.log ALL DONE.
- tails step 1: 12 live families + nc, per chunk cert+open = s1, rs HIT 0, wheel survivors 0 (or no open cores); chunk lines = cores.txt.n and md5 file = cores.txt.md5; sv.log surv = cores; open total 420,703 = mf_0..mf_4 = STATE T1Cprep, concatenation equal to mitm/open_all.
- tails mitm: plans mf_0..4 = 104/104/100/104/53 blocks (= STATE), every k###.out one BLOCK line full 0 and FULL 0, call files exact, header 'cores in file' = file lines; 425 distinct hash fields, 0 nonzero full.
- tails middle (12 families): every chunk wheel survivors 0, cert+open = s1, rs HIT 0, chunk totals = cores.txt.n.
- band: 12 families x 64 offsets (.in 7 lines with stride line `64 k 0`, .res RESULT, .ex `hits 0 surv 0`), 12 edge.res with 64 RESULT and edge.ex `hits 0 surv 0`, zero SURV/SAMESURV/HIT lines.
- subcritical: 125 cores (= stage0 NNEAR), 32 groups, survivors 0, wheel limit 21,928,882,514 (< 2.4e10 of h = 179, > 1e10).  tails/DONE present.
Not independently recomputed: the BLOCK hash values (would need re-running mitm_tail); only presence and equality b###.line vs call file.

## 2. rs_verify on the generic side -- IN PROGRESS (not yet CHECKED)
Same rs_verify.gp as h = 173 / 179, per chunk FILE=rs/NN.s1 CERT=rs/NN.cert OPEN=rs/NN.open, GP nbthreads 1, nice 19, two runners (chunks 0-37 -> rsvA.out, 38-75 -> rsvB.out): `./verify_rs_run.sh 0 37 rsvA.out` and `./verify_rs_run.sh 38 75 rsvB.out`.  The machine was at load 25-29 (other jobs): each runner got about 14% of a core, so the h = 179 figure (about 80 min) does not apply; at the observed rate it needs several hours.  `verify_chain.sh` (started 05:53, runs unattended) waits for both runners, re-runs chunk 00 if its line is missing (the first runner output had no chunk 00 line, cause not found), writes rs_verify.out and rs_verify.summary (`./verify_rs_summary.sh`), then re-runs verify_recount.sh.  Done when verify_chain.done exists.  Expected: 76 of 76 VERIFIED, 0 PROBLEM, totals cores 767,180, closed 138,594, open 628,586.

## 3. Law mod 4 on the families -- CHECKED (0 mismatches)
Command: `cd tails; H=181 gp -q verify_mod4.gp > verify_mod4.out` (script md5 09ca5a6574ac59712705e1648e2513fd before a header-comment edit; output md5 2b1c8b8eed6bc6f4e6c7e2f6aed91821).  Rebuilds W = {p <= 179} u F (59 distinct primes), recomputes n1, requires n1 + e = 2 mod 4, and uy = 5/prod(odd W) mod 8, compares with families.txt / near.txt.
- S > 2 families: 21 = 12 live + 9 dead (live = 2 3 6 8 10 11 14 15 16 18 20 21 = live.txt): class (3,3) ten (F2,3,6,8,11,14,15,16,18,21), (1,1) F10, (1,3) F20; dead F1,4,5,7,9,12,13,17,19.
- near S < 2 families: 30 = 18 live + 12 dead.  Caveat: the law itself is taken from the paper/Lean (L61Mod4Tails.lean); this checks its application to the lists.

## 4. Sliver at h = 181 -- CHECKED (exact rationals), closed, none OPEN
Case: u > CANDB = 6400, 2 - 1e-8 < S(M) < 2 (M = W u {u}, W a near set), which is neither in the 125 subcritical cores (u <= 6400) nor in nc (6400 < u < 1/(2 - S(W))).  `tails/sliver.gp` (H=181 CANDB=6400 gp -q sliver.gp > sliver.out, output md5 1a02c56198981d2032a447efd41049c6) enumerates it with exact comparisons: 43 cores over the 30 near sets (sets 1-3 and others; see sliver.out).
- 24 closed by the mod-4 law: with u mod 4 fixed no residue of y mod 4 gives n1(W) + e = 2 mod 4 (lem:l61mod4tails);
- 19 closed by height: ymax = floor(1/(2 - S(M))) <= 1e10 (largest 2,692,953,577 over all 43), excluded by prop:l61height1e10 (no solution with |U| = 61 and max U <= 1e10);
- 0 by the mod-8 refinement alone, 0 OPEN.  No wheel run needed.
Caveat: cores with u > 6400 and 2 - S(M) >= 1e-8 are not in this list; they are assumed covered by the queue as at h = 179 (not re-derived here).

## Verdict
Recount CHECKED (one mislabelled test fixed, re-run chained), mod-4 CHECKED, sliver CLOSED.  rs_verify pending.  Branch 181 can be labelled CHECKED (computer-assisted, not formalised) once rs_verify.summary shows 76 of 76; PROVED not claimed.
