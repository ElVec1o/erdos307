# branch191: FINISHED 2026-12-30 19:18 (2033 of 2033 units); verified, see VERIFICATION.md
Result (CHECKED, computer-assisted, not formalised): no solution with |U| = 61 omits 191; every solution contains every prime up to 191.
The text below is the pre-launch note and is historical.

# branch191 READY (rewritten 2026-12-27 21:15 after wide cores + queue-mini work): built, gated at tiny size, NOT launched

## CURRENT STATUS (supersedes the older A-D blocker list further down)
BLOCKERS: none known.  A launch still needs your decision; disk 15 GB free on 2026-12-27 (check).
- A. T1S u16 blocker: FIXED (synj2 u32 cores, bound 2^32; gates_wide.sh 27/27; T1S_00..03 ran through the queue in the tails mini, 4/4).
- B. mini tails chain: DONE through Tfin (queue, no manual marks): Tprep, Tsv, T1A 11, T1Cprep, Tgate, T1S 4, T1C 6 (cap TEST_TMAXBLK 8 blocks per pass, 3 passes), TB_F1 4, TE_F1, Tsub, Tfin (runs 3-6).  The injected one-shot T1C retry was CONFIRMED by hand on the finished mini (T1C_p00_001 failed try 1, retried, done) and in run 5 it hit T1Cprep (loud failure, retried); gates.sh line: see G.
- C. verify_recount.sh on the mini: 40 PASS, 0 FAIL (run 6).  Found by it: g2_check used global o/b/e/nf and the final mv renamed the wrong files, so every T1C output stayed call_N.out.part while the unit was marked done (a retry or reap would have deleted the results): FIXED (local variables), CHECKED by verify (call files present).
- D. 'after ALARM every worker exited': not a bug: workers finish the unit they run (band unit ~20 min in the mini).  gates.sh polls live pids; gates_alarm.sh (generic-only mini) PASS 3/3 (workers exited after 6 s, pause drained).
- E. T1Cprep planning failure was silent (plan output swallowed); now loud (exit code + last 15 engine lines) in tails T1Cprep and generic Cprep.  Cause then: MAXSRC (sources = cores x windows must be < 2^20; 155 sources per core at LCUT 1e9 in the mini, 2 per core at 8e12).
- F. G2 passes are now sized from the actual source count (SRC_CAP = 80% of 2^20 = 838,860; each file planned alone, pass = files while sum <= cap and <= TAILS_GRP; a single file above the cap stops loudly; generic Cprep checks each file against the same cap): gates_srccap.sh PASS 8/8 (gates/gates_srccap.log).  PRODUCTION NOTE (ESTIMATE): at 8e12 a core has 2 sources, so 5 files of 1e5 cores = 1.0e6 sources would EXCEED the cap 838,860: expect passes of 4 files (the sizing makes it automatic; T1C pass count and cost in qlist assume 5 per pass and will be slightly low).
- G. FINAL (run 8, 2026-12-28 01:08): gates.sh PASS 46 FAIL 1, gates_srccap 8/8.  The one FAIL was a wrong predicate: it grepped the wrapper text in the unit retry log, but that text goes to the call's .err; the retry itself happened (T1C_p00_000 failed try 1, retried, done; FAULT_ONCE consumed).  Predicate fixed (gates.sh line 67) and re-evaluated on the finished gfull8 mini: passes (no full rerun), so ALL GATES PASS and the one-shot T1C retry is confirmed end to end.  Others: gates_wide 27/27, gates_alarm 3/3, verify_recount 40/0, g2h1 15/15, s3 25/25.
- Speed/RSS of synj2 u32 vs u16: same (62-65 ns/prime); RSS +40 MB per 300k cores.
- Stale supervisor pid 86632: was an idle mini supervisor under scratchpad/g191 (queue finished); killed.  Its guard_rss.sh (pid 53433) left.

## OLDER NOTES (history; the failure list A-D and 'Gate results' below are OUTDATED, see CURRENT STATUS above)
## UPDATE 2026-12-27 15:5x (wide cores; supersedes failures A and D below; B, C still OPEN until the background run ends)
- A. BLOCKER REMOVED (CHECKED at tiny size).  synj2.rs now stores every core prime as u32 (one code path; the u16 path is gone, the pre-edit source and binary are in the session scratchpad, not in the folder).  Bound: every core prime < 2^32 (asserted at load, loud).  Justification (PROVED by inspection, then gated): leg / core_c multiply two residues < p < 2^32 in u64 (< 2^64); pow_mod / is_prime use u128; y <= LCUT = 8e12 is u64; key stage uses only key primes < h (tabs, u32) and reaches core primes only by binary search and leg(y, p) with p as u64.  Real need: u <= U1_F <= 1.0e7 (tails), generic <= 6400.  New option dumpc=N (prints y8 and the 59 Legendre signs, for the independent GP check).  New mutants (cfg mutant): 7 truncate to u16, 8 wrong cast of p in core_c, 9 u32 overflow in the product.
- Speed/RSS vs the u16 binary (MEASURED, load 10): 3000 cores L 6e8 62-65 vs 62-64 ns/prime (same); 300,000 cores peak RSS 0.05 -> 0.09 GB (key hash identical); about +100 MB at 760k cores (ESTIMATE).  qlist.out unchanged (T1S cost model pi(LCUT) x 75 ns still applies).
- gates_wide.sh (log gates/gates_wide.log): PASS 27 FAIL 0 (CHECKED): 300 wide cores (u near 1e7, 4e6, 2^31, 2^32; max 4294674647) core_c/core_y8 == independent GP kronecker on the exact product (300/300); plants 19-30/same on each of 4 wide groups and 52/52 on all; brute-force identity per group; wide-core resume byte-identical after kill -9, pi(1e9)-40 = 50847494, tiling 5e7+1e8; narrow cores byte-identical old u16 vs new u32 (stdout and out= file); old binary rejects wide cores (blocker reproduced); 4294967291 accepted, 2^32 refused; mutants 7, 8, 9 caught (8 and 9 only visible on wide cores: control PASS); gates_wide_8e12.sh: plants at base 8e12 (L 8.0003e12) 30/30 on wide and on narrow cores.  Original build191/synj gate set with the new binary (scratch copy): 19 PASS, 2 FAIL (mutants 4 and 6 at L = 3e6, identical to the ORIGINAL log: one segment only; the same mutants are caught by the 1e8 lines, PASS).
- Eighth gates.sh FAIL ('after ALARM every worker exited') EXPLAINED, not a bug: after ALARM the supervisor exits at once but each worker finishes the unit it is RUNNING and then exits; in the mini that unit is a band unit TB_F1_x of about 20 min at load 10 (fixed 20 s sleep, later 600 s, both too short; the run at 15:49 showed 1 live worker after 617 s, supervisor dead, i.e. the design).  gates.sh now polls live pids (600 s); gates_alarm.sh (generic-only mini, TAILS_OFF=1, waits up to 40 min) is the clean test: NOT YET RUN at the time of writing.
- Mini with tails: gates.sh edited (TAILS_MF 5000, GRP 3: one G2 pass of about 34 T1C units instead of 8 passes = 290; one-shot T1C fault armed only after Tgate is done, so it hits a T1C unit).  Full fresh run STARTED 15:33 (pid 20438, scratch scratchpad/gfull, log gates/gates.log, nice 10, 2 workers); band units TB_F1_0..3 take about 20 min each in series, so the chain needs about 2 h.  Result unknown when this was written: read the SUMMARY line of gates/gates.log and the tails lines (T1S_*, T1C_*, TB, TE, Tsub, Tfin, retry line, verify_recount).  Until it ends with T1S done through the queue, T1S counts as UNTESTED in the queue (engine itself CHECKED on wide cores).
- Stale pid 86632 (qctl.sh sup of an old mini under scratchpad/g191/mini/branch191t, queue finished, idle, respawning empty workers): not branch191; killed 15:3x (clearly ours, idle).  Its guard_rss.sh pid 53433 left alone.

Backup of the pre-integration folder (scripts, .rs, .gp, bin, tails gp files): ../branch191.pre_integration/ (old READY in READY.md.old).  Revert = copy back.

## What changed in this integration (labels: CHECKED = gate passed at tiny size; MEASURED = counters; ESTIMATE; GUESS)
- S3 per-family T* (CHECKED at tiny size): tails/tstar.sh, tails/mkband.s3.gp, tails/tstar_table.src (frozen as tails/tstar_table.txt at Tprep; absent table = old global plan), tails_units.sh (stamps tails/s1/F<K>/TSTAR, tails/band/F<K>/TSTAR, Tfin re-derives every band window), qlist.sh (step-1 factor f1), verify_recount.sh (per-family stamps and U1_F), plant gates at T_F.  TABLE IS CAPPED: F101-F104 at T = 1.2e7 (U1 6003603), uncapped rows in tails/t_table.uncapped.txt (the model wants 1.4e7, 1.45e7, 1.9e7, 2e7).  Band plan total 83.3 core-h with the cap (77.8 uncapped, 102.3 global T*).
- G2 + H1 (CHECKED at tiny size, gates_g2h1.sh): bin/mitm_g2h1 (= build191/g2h1/mitm_g2h1.rs, byte-identical, common.rs identical) runs the TAILS T1C units on passes of up to TAILS_GRP = 5 files of 1e5 open cores (one list per pass, < 2^20 sources), H1 = 1 default.  New unit Tgate (engine identity: g2h1 H1=0 == mitm_tail on 2 blocks; H1=1 == old join + mod-8 predicate via AUDIT hash8; plants 20/20).  TAILS_AUDIT=1 adds AUDIT=1 to all T1C units (hash8 == hash required).  Per-call checks (g2_check): DONE FULL 0, no FULL lines, ENDBLK set, BF x files, DONEF x files, FILEINFO selected == cores, MEM line H1 on.  TAILS_BPU default 4 (a G2 block is about 5 files of work).
- GENERIC C units stay on mitm_tail (decision): generic cores are query-bound (H1 gains only tq -21%, about 1 core-h), 3 files = 2 passes would save one list, and mitm_tail keeps the INDEPENDENT Cgate against ../branch167/mitm_fast; mitm_g2h1 is gated against mitm_tail in Tgate instead.
- KL stays 41 (TAILS_KL knob): the measured gains (g2h1 README) are at KL 41; KL 42-43 is only gated in gonogo, not re-run.  RSS model at KL 41: about 0.7 GB list + 0.15 + 1.7 KB x cores (5e5 cores -> about 2-2.5 GB, ESTIMATE; peak measured 755-832 MB at 5,000 cores).  guard_rss.sh limit 8 GB per engine process (was 10) and now watches mitm_g2h1.
- Test knobs (unset in the real run): TEST_LIVE, TEST_MAXBLK, TEST_SMALL, CGATE_MIN/N, TAILS_OFF, TAILS_MF/GRP/CH/BPU overrides, TGATE_N/MIN.  launch.sh does not set them.

## Exact launch command (when you decide; nothing was started)
    cd /Users/vico/Documents/elvec1o/ERDOS/307/erdos307-1.0/code/level61c/branch191 && ./launch.sh 6      # then ./qctl.sh workers 9 when the machine is quiet
Disk: about 5 GB outputs + 2.5 GB stage0; disk had 15 GB free on 2026-12-27 (97% full): check before launching.  Stage 0 is DONE (NSUP 9,454,471, md5 6ee0ecfae111387f88f5155951a32df0).

## Unit total and wall (ESTIMATE; qlist.sh, gates/qlist.out)
```
== branch191 planned units (ESTIMATE; NSUP 9454471, chunks 158, open generic ~762219 in 3 file(s), LCUT 8000000000000) ==
class     units     core-h longest unit
gp         1558       24.3      0.07 h
synj        128       12.3      0.10 h
mitm        178       54.3      0.32 h
band        453       85.2      0.29 h
sieve        62        1.5      0.02 h
light         8        0.2      0.05 h
TOTAL                177.8 core-h   (band part 83.3 from the family fit, 392 band units, largest family 8.2)
critical path (chain, longest units, no queueing): generic 0.61 h, tails 0.49 h, band longest unit 0.29 h
wall = total / lanes:  6 effective lanes 29.6 h (1.2 d); 9 lanes at 0.88 speed 22.4 h (0.9 d)
x2 slip case (past estimates ran about 2x low):  6 lanes 59.3 h (2.5 d); 9 lanes 44.9 h (1.9 d)
S3 step-1 factor f1 = 1.0314 (1 = global T* = 6e6); G2+H1 on tails: 17 files in 4 pass(es), T1C 33.0 core-h (old join, no G2: 56.3; H1 -10 x f1 and G2 -1.0 per saved list are ESTIMATES from build191/g2h1)
units listed: 2334 (A 158, Bs 64, C 72, T1A 1400, T1S 64, T1C 104 in 4 pass(es), band 392)
```
Previous plan (S4 only, global T*, no G2/H1): 217.8 core-h, 36.3 h at 6 lanes (72.6 h x2 slip), 27.5 h at 9 lanes (55.0 h x2 slip).  Now: see above (S3 -17.5 on band, +step-1 factor f1 on T1A/Tsv/T1C, H1 -10, G2 -1 per saved list).  The S3 saving is the cap-reduced one (F104 not at 2e7); G2/H1 numbers are the g2h1 README ESTIMATES applied to tails only.

## Unresolved (do not hide)
1. F104 band offset at T* = 2e7 MEASURED 2026-12-27 (probe_f104/RESULTS.txt): offset 31 = 0.0633 core-h CPU (x64 = 4.05) vs 0.0918 at 1.2e7 (5.9) vs 0.257 at 6e6; saving of lifting the cap about 1.8 core-h for F104 against about +3 core-h of step 1 (survivors x1.61 at U1 1e7): the cap 1.2e7 stays (ESTIMATE).  Tsv_F104 at U1 1e7 measured: 47 s.
2. G2 saturated regime (1e5-core files, 5-file passes at KL 41) and RSS at 5e5 cores NOT measured; list cost per pass is estimated at 1.0 core-h per file saved.  First passes: watch tails/mitm/out_p*/times.log (rss field) and the retry log.
3. Not measured at full size (from before): synj2 RSS/speed with about 760k cores; mitm_tail at LIM 8e12 on a full file; open fraction after G1b (assumed 8%); G1b tree time at X = 1e8 on 8,400-core chunks; Cgate / Tgate at full size.
4. Quiet-machine benches: all timings in this folder were taken at load 13-16; absolute times are noisy, only counters are exact.
5. Paper text: S3 table + c(S, T_F), U1_F (replace 2.0206/T* sentence, 3,000,901, rows 5-7), H1 one sentence citing prop:onemodfour (w = 60), S4/U1.  Not written.  Both S3 and S4 depend on prop:l61height1e10 (max U > 1e10).
6. verify_recount.sh: run on the mini folder (result below), NEVER at full size (no data).  rs_verify / verify_chain2 ported only.
7. T1 = 2 for every sampled core (g2h1 open point): H1=2 not used; H1=1 is general.

## Gate results (fresh scratch directories, nice 10, <= 2 workers; logs gates/gates.log, gates/gates_g2h1.log, gates/gates_s3.log, gates/gates_plants_TF.log)
Fresh-scratch run of gates.sh (2026-12-27 15:00, log gates/gates.log): PASS 39, FAIL 8; mkcores 400 and 'open set identical' now PASS (the earlier FAILs were scratch reuse).  Also PASS: gates_g2h1.sh 15/15 (H1 == old join + mod8_ok, G2 3-file pass == 3 singles, plants 20/20 at H1=0 and 1, 7 mutants caught), gates_s3.sh 25/25 (gates/gates_s3.log), plant gates at T_F for K=1 (T 3.5e6), 25, 40 (gates/gates_plants_TF.log: class-correct plants mode 0 P=1 PN=1 M1=0, modes 1-2 P=0, mode 3 P=1; old gate_plants PN=1 M1=0 M2=0; P=0 there is expected for non-class plants).
Mini queue with tails units ENABLED (TEST_LIVE=1: family F1, T 3.5e6, U1 1750307; 14,068 open cores, 8 G2 passes of 2 files): through the queue and checked: Tprep (table frozen, 61 rows), Tsv_F1, Tsv_nc, T1A x10, T1Cprep (passes), Tgate (PASS: H1=0 == mitm_tail, H1=1 == AUDIT hash8, plants 20/20), TB_F1_0/1, T1C_p00 x11 (g2_check passed; 0.8 GB peak at 2000 cores).  First pause test was a harness race (units still draining); now waits for q/claim to empty.

## FAILURES AND BLOCKERS FOUND (not hidden)
A. BLOCKER (pre-existing, not from this integration): T1S units (synj2 on tails open cores) stop at once: synj2.rs load_cores stores primes as u16 and asserts < 65536, but tails cores contain u up to U1_F (1.75e6 .. 6e6).  T1S_NN would fail 3 times and ALARM in the real run.  Needs synj2 with u32 cores (or a different stage for tails y <= LCUT) and its own gates BEFORE launch.  In the mini I touched q/done/T1S_* to get past it, so T1S is UNTESTED for tails.
B. Mini run NOT completed: T1C 11 of about 290 units, TB_F1_2/3, TE_F1, Tsub, Tfin not run (1.5 h more); pause/kill/restart/retry were exercised with the generic units only (injected synj2 fault: 3 tries then ALARM: PASS; 'after ALARM every worker exited' FAILED once in the fresh run, load 14, probably a slow exit under 20 s sleep, not investigated); the one-shot T1C fault was never fired (wrapper not reached), so tails retry is UNCONFIRMED.
C. verify_recount.sh on the mini: not run (queue unfinished).  g2_check/verify parsers were corrected after the first mini T1C: BF/DONEF lines exist only for files with hits, FILEINFO is on stderr.
D. gates.sh summary of the fresh run is 8 FAIL: all downstream of A (alarm, T1S/T1C/TE/Tsub/Tfin not done) plus the worker-exit timing.  Stray: an old mini supervisor of an earlier session (scratchpad/g191/mini/branch191t, pid 86632) is still alive; not touched.
