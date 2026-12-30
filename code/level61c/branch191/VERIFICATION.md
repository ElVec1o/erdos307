# branch 191 verification (2026-12-30/31; read-only on generic/ and tails/ data; no Python; nice 5-19)

Labels: CHECKED = recount / independent re-run agrees; MEASURED = observed number; PROVED is NOT claimed (computer-assisted, not formalised).

Scripts (parameterised by H.conf / stage0 / plan files; reusable for h = 193+): `verify_recount.sh`, `verify_rs_run2.sh OUT NICE chunk...`, `verify_rs_summary.sh`, `tails/verify_mod4.gp`, `tails/sliver.gp`.
md5: verify_recount.sh 49c7f9199f20cf1e0a9c3a22e0af0b6e; verify_rs_run2.sh f5a1add1e16044322cdcc518e523e551; verify_rs_summary.sh c302102fb2f6e949ed8f44cbbe2a5c53; tails/sliver.gp 9642d94550fe7e8d58542ec19bf60525; tails/verify_mod4.gp 09ca5a6574ac59712705e1648e2513fd; rs_verify.gp 5fe0895b76929182a79856359a12527e (same as h = 173, 179, 181).

## 1. Independent recount from raw files (q/done not used) -- CHECKED
`nice -n 19 ./verify_recount.sh > verify_recount.out` (md5 f9cc8f3d2319b84b963d1febfa5948fe): 167 PASS, 0 FAIL.  It covers: stage0 H and CORE_N; 9,454,471 generic cores (= NSUP, md5 6ee0ecfae111387f88f5155951a32df0, every line 60 primes); wit_deep survivors 1,679,815 = sum of the chunk files; open_all 957,976 cores (no duplicates, none outside generic_cores, = cat rs/*.open); the synj ranges end at 8,000,000,000,000; mitm plans mcA_00..03 = 106/102/97/96 blocks (401) with call files and 'cores in file' = file lines (239,494 each; total 957,976); the frozen T* table = tstar_table.src, 61 live families; tails step-1 core counts per family; 64 exact band offsets with `hits 0 surv 0` for each of the 61 families; subcritical 244 cores, survivors 0.
Not independently recomputed: the BLOCK hash values (would need re-running mitm_tail); only presence and equality of b###.line vs call files.

## 2. rs_verify on the generic side -- CHECKED
Same rs_verify.gp as for 173/179/181, per chunk FILE=rs/NN.s1 CERT=rs/NN.cert OPEN=rs/NN.open, one GP thread: `./verify_rs_run2.sh rsvA.out 5 0..31`, `rsvB.out` (32..63), `rsvC.out` (64..94) (the first launch at nice 19 was starved by machine load and was restarted; chunks verified before the restart were kept).  One chunk takes 142 s on a quiet core (MEASURED), about 3.7 core-hours for 95.
`./verify_rs_summary.sh rs_verify.out` (rs_verify.out = sorted union of rsvA/B/C.out, md5 936f9817aef2828a791878aa7ed427d0): chunks VERIFIED 95 of 95; chunks with problems 0; PROBLEM lines 0; cores 1,679,815, closed 303,790, open 1,376,025.
g1_verify ran inside the queue units: all 95 `generic/rs/*.g1v.log` report `bad 0`; 418,049 certificates (MEASURED).

## 3. Law mod 4 on the families -- CHECKED (0 mismatches)
`cd tails; H=191 gp -q verify_mod4.gp > verify_mod4.out` (output md5 a1327f2550bdb2cb127be11600f6bd58).  S > 2 families: 104 lines = 61 live + 43 dead (all dead sets have n1 = 27), 0 mismatches.  Near sets S < 2: 113 lines = 68 live + 45 dead, 0 mismatches.  Caveat: the law itself is taken from the paper (lem:l61mod4tails, Lean file L61Mod4Tails.lean); this checks its application to the lists.

## 4. Sliver at h = 191 -- CHECKED (exact rationals), closed, none OPEN
`cd tails; H=191 CANDB=6400 gp -q sliver.gp > sliver.out` (output md5 d6c2f433d3f055da24c3cd26ed07d0ec): 277 cores over the 113 near sets (86 sets have none): 232 closed by the mod-4 law, 45 closed by height (ymax <= 1e10, prop:l61height1e10), 0 by mod 8 alone, 0 OPEN; largest ymax 45,743,940,563 (closed by mod 4).

## 5. Gates before the run (tiny sizes) -- see gates/gates.log, gates_wide.log
synj2 plants 60/60 at L = 3e6 on 300 cores; plants at base 8e12 20/20 on wide and narrow cores; brute-force identity, resume after kill -9, mutants 7-9.  mitm_tail vs mitm_fast (branch 167) identical at L = 2e12 (300 generic cores, blocks 3 and 12, plants 20/20; STATE.md Cgate); at the production L = 8e12 mitm_tail was gated by plants only (20/20, plan 109 blocks), no second engine at that value.  mitm_g2h1 vs mitm_tail (H1 = 0) identical, H1 = 1 == old join + mod-8 predicate (n8/hash8), plants 20/20 (Tgate).

## 6. Machinery changes found by the full-scale run (all fixed before the final results; recorded for 193+)
- prep: `split -a 2` allows 100 chunks; CHK 60000 gave 158 -> CHK default now 100000 and prep checks the count first.
- synj2.rs: a sieving prime p > 65,536 at base 0 has its first multiple p^2/2 beyond the u32 offset range; the assert is replaced by a clamp (no hit in that block).  Output identical to the old binary at 4e9 (3000 cores) and identical for blocks 2^32 vs 2^28 at 2e10 with the clamp active.
- tails_units.sh t_gate: DONEF lines exist only for files with at least one hit; a sampled block with none now compares (0, 0) after checking both DONE lines say `exact 0 FULL 0`.
Not gated before the run: synj2 with a sieving prime above 65,536 (the first case is the full-scale unit Bs_00).

## 7. Cost (MEASURED)
Sum of the 'done X in Ns' lines of q/log.txt over 2031 of the 2033 units: 672,690 s = 186.9 unit-wall hours (machine shared with other jobs; CPU time not recorded).  The plan estimate was 166.5 core-hours.  Elapsed wall time was about 82 hours including about 12 hours idle (the prep failure, three alarms, a 4-hour disk pause).

## Verdict
Recount CHECKED (167/0), rs_verify CHECKED (95/95), g1_verify CHECKED (95/95), mod-4 CHECKED (0 mismatches), sliver CLOSED.  Branch 191 is CHECKED (computer-assisted, not formalised); PROVED is not claimed.  Weak points stated in the paper: one implementation of the syndrome join, the mitm and the band scan at full scale; the remainder tree and the root search rest on PARI/GP isprime for cofactors; the y > 8e12 half has only a plant gate at 8e12.
