# branch181: the parameterised pipeline for |U| = 61, branch h (h = 181 now; the same folder for h = 191 .. 281)

Branch h: |U| = 61, every prime below h is in U, h is not in U; cores = 60-sets M (U minus its largest prime y).  Derived from branch179 (finished, verified);
nothing here is a result.  Labels: COMPUTER-CHECKED on the listed inputs / MEASURED / ESTIMATE; nothing is PROVED.  Prepared 2026-12-25, **not run at full scale**.

## Launch (one command)
    cd code/level61c/branch181 && ./launch.sh 2        # builds, builds stage 0 if missing (~1 min), sets q/NICE=19 q/CLASSMAX_mitm=1 q/CLASSMAX_band=1, starts 2 workers
Control: `./qctl.sh status | pause | resume | stop | kill | workers N | clear-alarm`; files `q/PAUSE`, `q/STOP`, `q/ALARM`, `q/NICE`, `q/CLASSMAX_*`, `q/MITM_HOLD` as in branch179.
A failed unit is retried twice, then `q/ALARM` stops all workers.  Every unit writes `.part` files and renames; a killed unit is redone from its last finished block (generic C and T1C: per-block checkpoints).
RSS guard `guard_rss.sh` (10 GB, `LIMIT_KB`) is started by `qctl.sh start`.  `q/H` pins a q/ directory to one h (refuses to mix).

## What is parameterised (one file: `H.conf`)
`H` (no default anywhere), `CORE_N = 60`, `CANDB = 6400`.  `hconf.sh` (sourced by every script) runs `derive.gp` and exports PREV (prime before h), NSM = pi(h-1), K = 60 - NSM free primes, KF = 59 - NSM = |F|, HNEXT, KL = 41 (the first 41 primes of the sequence are in every core once h >= 181; engine limit KL <= 41), BRANCH_H, CORE_N.
`H_OVERRIDE=h` replaces H for tests (loud warning).  To move to the next branch: copy the folder (data directories are per h), edit `H=` in H.conf, `./launch.sh`.
- `nearh_count.rs` (stage 0): K, `n - 1`, `n` in the floor margins, candidate bound from CANDB, tail slice, `NOSUP=1` count-only mode; h range 181..281 asserted.
- `mitm_tail.rs`, `wheel.rs`: BRANCH_H and CORE_N = 60 are REQUIRED (no default 157); **strict loader**: every non-empty line must have exactly 60 ascending primes, contain the prime before h and not h, and the file must be non-empty, else panic with the line number (branch179 silently skipped other lines).  `mitm_tail` replaces mitm173 / mitm_opt / mitm_fast (engine of the h = 179 tails and generic parts; checked: ../common/m62/CHECK.md); `m62` is only for |U| = 62.
- `qunits.sh`: core count, md5, chunk count (generic/NCH), file split (GEN_MF = 300000 cores per mitm file) computed by `prep` / `Cprep` from `stage0/COUNT`; no 3871701, no NCH = 65, no KL39 branch (every core contains the 41 primes below h).  The prep unit stops if H / CORE_N / CANDB / line count / md5 of stage0 differ.  Cgate: mitm_tail against the independent older engine ../branch167/mitm_fast (BLOCK lines equal) + 20 plants.
- `tails/`: fam.gp (pruned DFS), mkband/mkplant/mkcores/exact/cmp_dumps/verify_mod4 read H from the environment; usieve.rs / famcount.rs read BRANCH_H; units use bin/, HNEXT, CANDB, KL; Tprep adopts families/near/live on the first run and must reproduce them later; Tprep checks stage0 `TRUNC` = #S>2 families + #near families (two independent counts: GP exact and famcount).
- Not ported: `verify179_recount.sh` and the other branch179 VERIFICATION scripts (constants 3871701, 65, 32 inside); port them after the run.

## Stage 0 at h = 181 (done, MEASURED)
`./stage0.sh`: 57 s one core (4 s count-only), 1.2 GB disk, md5 b22177540335a3680f5ec9e794eca88b.  S(M) > 2 cores 4,537,145 (branch179: 3,871,701); subcritical cores 125 (179: 99); 51 truncated loops = 21 families with S(W) > 2 + 30 with 2 - 1/6400 < S(W) < 2.
Families (fam.gp = famcount, set by set; verify_mod4: 0 mismatches): S > 2: 21, of which 12 live (mod-4 class: ten (3,3), one (1,1) = F10, one mixed = F20) and 9 dead; near: 30, 18 live.  live.txt = `2 3 6 8 10 11 14 15 16 18 20 21`.  (179: 13 / 8 live, 24 near / 15 live.)

## Gates at h = 181 (tiny sizes; COMPUTER-CHECKED)
See STATE.md for the numbers: planted solutions found 20/20 (wheel x2 inputs, mitm_tail on generic and on tails cores), band plants 48/48 (NOFILTER, no false positive at shifted window / shifted offset 48/48), class-correct plants 48/48 kept, 24/24 class and residue mutants dropped, 12/12 p > 59 mutants kept (by design), filters on/off 0 violations (2 offsets), mixed / wrong-size / wrong-branch / 61-prime inputs stop loudly.  Mini queue (6049-core sample): prep, A, Afin, B x32, Cgate, Cprep, C x12 run through the real queue; pause, kill / restart, retry x2 then ALARM exercised.

## Estimate for the whole h = 181 run (ESTIMATE from MEASURED pieces; core-hours, one core each)
| part | basis | core-h |
| A (wit_deep + rs, 76 chunks of 60000) | 53-64 s per chunk, measured on 4 spread chunks (open 12.5%: 565k open cores expected, 179: 557k) | 1.3 |
| B (wheel, 32 groups, y <= 2e12) | group 0 on 29.9k cores 25 s, x 18.9 | 4.2 |
| C (mitm_tail, 2 files of ~283k cores, ~96 blocks each) | block 24: 57 s at 30k cores, 97 s at 278k (h = 179 figure) | 5.2 |
| T1A + T1B (264 chunks of 2000) | 35 s + 48 s per chunk measured | 6.1 |
| T1C (about 420k open step-1 cores, 5 files of 1e5, ~104 blocks) | ~72 s per block (interpolated) | 10.4 |
| TM middle (about 234 chunks) | T1A 35 s + short wheel | 2.9 |
| TB band (12 families x 64 offsets) + TE edge | offset 0 per family 27-83 s (F20 mixed class 441 s, F21 about 223 s); sum x 64 | ~21.9 |
| Tsv, Tsub, Tprep | seconds to minutes | <0.2 |
| **total** | | **about 52 (range 40-70)** |
RAM (MEASURED): mitm_tail 0.82 GB at 30k cores (block 24), 0.57 GB at 1.6k tails cores, 1.9 GB at 278k cores in branch179; band 1.13 GB; wheel 44 MB; GP units < 0.3 GB.  RAM at the full-size h = 181 files is NOT measured (extrapolated ~2 GB); one mitm at a time keeps the run under 4 GB.
With 3 cores about 17-18 h wall; with 8 workers about 7 h.

## The branches h = 181 .. 281 (21 primes in [181, 293]; K <= 0 for 283, 293: degenerate, not supported)
Counts below MEASURED by `nearh_count` (NOSUP) and `fam.gp`; core-hour column is an ESTIMATE = 2.4 x (S > 2 cores in millions) + 3.3 x (live S > 2 families), calibrated on h = 181 only.
See the table at the end of STATE.md.
Warning (MEASURED counts, ESTIMATE cost): the number of live families grows from 12 (h = 181) to 61 (191), 592 (211), thousands from 223 on, and the S > 2 core count doubles at 191: the tails part, not the generic part, dominates and the per-family unit design (about 3 core-h per family) is not feasible far beyond h = 199.  From h = 211 on stage 0 TRUNC differs from (fam.gp + near) by 1-4 (Tprep would stop loudly there); not investigated.
