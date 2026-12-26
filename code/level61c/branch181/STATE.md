# branch181 state (2026-12-25).  Pipeline PREPARED and GATED at h = 181; the full run has NOT been started.  Labels: COMPUTER-CHECKED / MEASURED / ESTIMATE; nothing PROVED.
Launch: `./launch.sh 2` (README.md).  Config: H.conf (H = 181).  Stage 0 done: stage0/COUNT = `H=181 CORE_N=60 CANDB=6400 NSUP=4537145 NNEAR=125 TRUNC=51 SUPMD5=b22177540335a3680f5ec9e794eca88b`.
tails/{families,near,live}.txt + tails/w/ adopted by a hand-run Tprep (13:14); tails data directories (s1, mid, band) were deleted after the tests: the queue regenerates them.

## Gate results at h = 181 (tiny sizes; scratch outputs in the session scratchpad; all COMPUTER-CHECKED)
- Loud stops: mixed sizes (60+5 primes), core without 179, core containing 181, 61-prime line, empty file, BRANCH_H unset, CORE_N = 61 -> panic naming file/line (wheel, mitm_tail); usieve with the wrong h, famcount with h = 179, nearh_count with CORE_N = 61 -> panic; prep with H_OVERRIDE=191 -> "stage0/COUNT is for another H".  No silent skip.
- Plants (mitm_tail run, 20 each): found 20 of 20 on 300 generic open cores (nopf), on 29,911 generic open cores, on 1,622 tails cores with big primes (nopf; pf wide).  wheel plant (L = 3e6, 20): 20 found, 0 other / invalid survivors, on 29,911 generic and on 1,622 tails cores.  mitm_tail ct (random masks vs the table conditions): OK on both; `test`: PFTEST and PFTEST2 0 mismatches.
- Cgate through the real queue: mitm_tail = ../branch167/mitm_fast BLOCK lines equal (blocks 3, 12, 300 cores), plants 20 of 20.
- Band scan plants (gate_plants, all 12 live families x 2 V-parts x 2 seeds): 48/48 found without filters (PN=1), 0/48 false hits for the shifted window (M1) and the shifted offset (M2); production filters pass 4/48 of these class-blind plants (expected: they are not class-correct).
- Class-correct plants (gate_class_plants, 12 families, 4 seeds): mode 0 (all lemma conditions) 48/48 P=1 PN=1 M1=0; mode 1 (class broken) 12/12 dropped; mode 2 (residue broken at p <= 59) 12/12 dropped; mode 3 (residue broken at p > 59) 12/12 kept (by design).  No false negative.
- Filters on/off (gate_filters_onoff, K = 2, offsets 0:5 and 33:20): ON lines 0, ON-not-in-OFF 0; every OFF-only line (38 and 37) violates exactly one stated necessary condition, NONE 0.
- Mini queue (6049-core sample of the real stage0 file, real qworker/qctl/qunits): prep, A_00, Afin, B_00..31 (survivors 0), Cgate, Cprep, C_mcA_00_00..11 (95 blocks, FULL 0), Cfin: 50 of 50 units.  Pause (finishes its unit, waits), kill + start (claims reaped, blocks resumed), failing unit (retry twice, then q/ALARM, workers stop), clear-alarm: all behaved as in branch179.  The tails units were exercised by hand (hu.sh in the scratchpad): Tprep (13 s), Tsv x13, T1A + T1B on chunk F2/000 (35 s + 48 s, 1622 open of 2000), T1C (8 blocks, 1622 cores), TB offset 0 of 12 families, TE_F2 (95 s, edge hits 0 surv 0), mod-4 check (0 mismatches).  NOT exercised: Tsub, TM, T1Cprep (all T1A needed), Tfin, and the queue's dynamic tails unit list with real units.
- Family counts at h = 181: fam.gp (exact) = famcount (fixed point, no w-bound): 21 with S > 2 (12 live), 30 near (18 live); stage0 truncated loops 51 = 21 + 30.

## Defects found and fixed while cloning (each one would have been silent or wrong at h = 181)
- fam.gp enumerated C(n, KF) subsets with forsubset (4.8e5 at h = 181, 4 min and still running at h = 191): replaced by a pruned DFS (0.04 s; identical files at h = 181).
- nearh_count: "2 - 1/x" line overflowed (u128) because 59-sets with S > 2 exist at h = 181: fixed.
- mitm_tail / wheel loaders skipped non-matching lines silently and defaulted BRANCH_H = 157: now strict, no default.
- GP units had no nbthreads limit in the generic G(): set to 1.

## Measurements at full size (MEASURED unless marked)
Stage A: 4 spread chunks of the real file (60,000 cores): 53, 64, 63 and ~60 s; open 6504, 7752, 8516, 7139 (12.5%): expect about 565k open cores (h = 179: 557k).  Plan of the 29,911-core sample: 94 blocks.  Block 24: 57 s, RSS 0.82 GB at 29.9k cores; 14.7 s, 0.57 GB at 1,622 tails cores.  Wheel group 0: 25 s for 885 cores.  Band offset 0 per family (s): F2 27, F3 34, F6 41, F8 43, F10 54, F11 57, F14 63, F15 69, F16 82, F18 83, F20 441, F21 about 223 (a rerun was cut off); RSS 1.13 GB.
Total ESTIMATE for the h = 181 run: about 52 core-hours (range 40-70), table in README.md; RAM peak about 2 GB per mitm_tail (extrapolated at full size, NOT measured), one at a time.

## Branches h = 181 .. 281 (21 primes in [181, 293]; 283 and 293 have K <= 0: no free prime, degenerate)
Columns: h | K free primes in a core | |F| | S > 2 cores (millions, count-only stage 0) | subcritical cores | S > 2 families | live | near families | stage0 TRUNC vs families + near | cost ESTIMATE core-h = 2.4 x (cores in millions) + 3.3 x live (calibrated on h = 181 only; ignores that per-core cost varies with K)
| h | K | KF | S>2 cores (M) | subcrit | fam S>2 | live | near | TRUNC check | est. core-h |
|---|---|---|---|---|---|---|---|---|---|
| 181 | 19 | 18 | 4.54 | 125 | 21 | 12 | 30 | agree | 50 |
| 191 | 18 | 17 | 9.45 | 244 | 104 | 61 | 113 | agree | 224 |
| 193 | 17 | 16 | 10.75 | 278 | 134 | 77 | 145 | agree | 280 |
| 197 | 16 | 15 | 13.80 | 361 | 221 | 134 | 223 | agree | 475 |
| 199 | 15 | 14 | 15.41 | 330 | 279 | 170 | 277 | agree | 598 |
| 211 | 14 | 13 | 29.71 | 705 | 940 | 592 | 804 | DIFF 2 | 2025 |
| 223 | 13 | 12 | 49.77 | 1226 | 2509 | 1603 | 1908 | DIFF 1 | 5409 |
| 227 | 12 | 11 | 53.11 | 1208 | 3298 | 2124 | 2382 | DIFF 2 | 7137 |
| 229 | 11 | 10 | 50.46 | 1132 | 3685 | 2342 | 2588 | DIFF 4 | 7850 |
| 233 | 10 | 9 | 49.94 | 1113 | 4574 | 2913 | 3064 | DIFF 1 | 9733 |
| 239 | 9 | 8 | 49.31 | 1040 | 6023 | 3890 | 3776 | DIFF 3 | 12955 |
| 241 | 8 | 7 | 39.54 | 840 | 6057 | 3874 | 3601 | DIFF 2 | 12879 |
| 251 | 7 | 6 | 35.00 | 638 | 7811 | 4956 | 4090 | DIFF 2 | 16439 |
| 257 | 6 | 5 | 22.37 | 382 | 6821 | 4301 | 3178 | DIFF 1 | 14247 |
| 263 | 5 | 4 | 11.17 | 187 | 4610 | 2751 | 1830 | DIFF 2 | 9105 |
| 269 | 4 | 3 | 3.96 | 56 | 2173 | 1297 | 721 | agree | 4290 |
| 271 | 3 | 2 | 0.85 | 11 | 605 | 294 | 166 | agree | 972 |
| 277 | 2 | 1 | 0.09 | 2 | 79 | 40 | 16 | agree | 132 |
| 281 | 1 | 0 | 0.00 | 0 | n/a | n/a | n/a | TRUNC 1 | ~0 |

Reading: the generic part grows about 11-fold from h = 181 to the peak (h = 229, 50M cores), the number of live two-tail families from 12 to thousands (h >= 223): the tails part would need a new design, not more cores.  Counts for h >= 211 are MEASURED but the TRUNC check differs by 1-4 there (not investigated); all cost figures are ESTIMATE.

## Notes appended by hand-run units (history)
- 2026-12-25 13:14 h181 tails: Tprep: families recounted (GP exact and famcount): 21 with S > 2 (12 live), 30 near (18 live); stage0 truncated loops 51 agree; binaries built
- 2026-12-25 13:14 h181 tails: Tsv_F2: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39275; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35659
- 2026-12-25 13:15 h181 tails: Tsv_F3: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39603; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35458
- 2026-12-25 13:15 h181 tails: Tsv_F6: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39995; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35968
- 2026-12-25 13:15 h181 tails: Tsv_F8: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39302; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35199
- 2026-12-25 13:15 h181 tails: Tsv_F10: step-1 DONE cls 1 T 6000000 u in [191, 3000030] cand 108256 surv 39690; middle DONE cls 1 T 6000000 u in [3000031, 6000000] cand 98047 surv 35949
- 2026-12-25 13:15 h181 tails: Tsv_F11: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39475; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35731
- 2026-12-25 13:15 h181 tails: Tsv_F14: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 38260; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 34672
- 2026-12-25 13:15 h181 tails: Tsv_F15: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39777; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35874
- 2026-12-25 13:15 h181 tails: Tsv_F16: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39644; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35770
- 2026-12-25 13:15 h181 tails: Tsv_F18: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39041; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 34959
- 2026-12-25 13:16 h181 tails: Tsv_F20: step-1 DONE cls 0 T 6000000 u in [191, 3000030] cand 216758 surv 78964; middle DONE cls 0 T 6000000 u in [3000031, 6000000] cand 196031 surv 71476
- 2026-12-25 13:16 h181 tails: Tsv_F21: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 38774; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 34974
- 2026-12-25 13:16 h181 tails: Tsv_nc: 6259 near-critical cores (u > 6400)
- 2026-12-25 13:57 h181 tails: Tprep: families recounted (GP exact and famcount): 21 with S > 2 (12 live), 30 near (18 live); stage0 truncated loops 51 agree; binaries built
- 2026-12-25 13:57 h181 tails: Tsv_F2: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39275; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35659
- 2026-12-25 13:57 h181 prep: generic cores 4537145, 76 chunks of 60000, md5 of the stage0 file (unsorted; = stage0/COUNT) b22177540335a3680f5ec9e794eca88b
- 2026-12-25 13:57 h181 tails: Tsv_F3: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39603; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35458
- 2026-12-25 13:57 h181 tails: Tsv_F6: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39995; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35968
- 2026-12-25 13:57 h181 tails: Tsv_F8: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39302; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35199
- 2026-12-25 14:41 h181 tails: Tsv_F10: step-1 DONE cls 1 T 6000000 u in [191, 3000030] cand 108256 surv 39690; middle DONE cls 1 T 6000000 u in [3000031, 6000000] cand 98047 surv 35949
- 2026-12-25 14:41 h181 tails: Tsv_F11: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39475; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35731
- 2026-12-25 14:41 h181 tails: Tsv_F14: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 38260; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 34672
- 2026-12-25 14:41 h181 tails: Tsv_F15: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39777; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35874
- 2026-12-25 14:41 h181 tails: Tsv_F16: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39644; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 35770
- 2026-12-25 14:41 h181 tails: Tsv_F18: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 39041; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 34959
- 2026-12-25 14:41 h181 tails: Tsv_F20: step-1 DONE cls 0 T 6000000 u in [191, 3000030] cand 216758 surv 78964; middle DONE cls 0 T 6000000 u in [3000031, 6000000] cand 196031 surv 71476
- 2026-12-25 14:41 h181 tails: Tsv_F21: step-1 DONE cls 3 T 6000000 u in [191, 3000030] cand 108500 surv 38774; middle DONE cls 3 T 6000000 u in [3000031, 6000000] cand 97984 surv 34974
- 2026-12-25 14:42 h181 tails: Tsv_nc: 6259 near-critical cores (u > 6400)
- 2026-12-25 14:44 h181 stage A done: open 628586 of 4537145; after wit_deep 767180
- 2026-12-25 15:50 h181 Cgate passed: mitm_tail = mitm_fast at KL=41 on 300 generic cores (blocks 3, 12), plants 20 of 20
- 2026-12-25 15:52 h181 Cprep: open 628586 cores in 3 file(s) of at most 300000, KL 41, blocks 104 98 96 
- 2026-12-25 17:13 h181 tails: T1Cprep: 420703 open step-1 cores (all groups) in 5 files, blocks 104 104 100 104 53 
- 2026-12-26 01:09 h181 generic part DONE: stage C all blocks FULL 0; wheel groups survivors 0 (32 of 32)
- 2026-12-26 05:05 h181 tails: tails DONE: step 1, middle, band, edge, near-critical, subcritical all passed
