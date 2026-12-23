# bandscan20 gate record (chain seat 5 of 5, 2026-12-23, scratch build, not in the repo, NOT reviewed)

Folder: /private/tmp/claude-501/s/877942808461/scratchpad/chain/ch20/
Deliverables: bandscan20.rs (sha256 9a37ac6a5d530d54...), bandscan20 (rustc 1.96 -C opt-level=3 -C target-cpu=native, 451248ee221ff4ef...),
bandscan20d (same source, --cfg diag: prints the bandscan19 values of every counter, b226a113a271b816...), bandscan20_pgo (optional, PGO, 7f8294d06ca8d6d6...).
The source is assembled by asm.sh from ../ch19/bandscan19.rs (line ranges) + fragments f_*.txt (f_top, f_build, f_forbchk, f_free1/2, f_s1assert,
f_bm, f_pff, f_cl2, f_consts, f_perv, f_body = f_body_ff head/tail + f_mid, walk.sed, fin.sed): 107 lines of bandscan19 removed or changed, 151 added (diff).
Scripts: gate20.sh, sw20.sh, split.sh, lineage.sh, flags.sh, pgo.sh, all.sh, run1.sh, rounds.sh.  Logs: g/gate20_{diag,prod,pgo}.log, g/switch20.log,
g/lineage20.log, g/split20.out, g/flags20.out, g/rss20.log, g/exp1..5.log.  No Python.  Repo untouched.

## RESULT: GAIN.  Scan per slice 1.22x (W2) / 1.26x (W3) over bandscan19 at 20/22; RSS 702 -> 541 MB; "19 23" now fits in 911 MB
Per slice in an 8-slice process (total / 8): W2 2.12 -> 1.73e9 cycles (0.60 -> 0.49 s), W3 2.62 -> 2.11e9 (0.75 -> 0.605 s).
Instructions fell only 2-3% (scan 6.89 -> 6.74e9 per W2 slice): the gain is branch mispredictions removed (scan IPC 3.4 -> 4.3), not instructions.

## What bandscan20 changes (all exact; switches in brackets)
1. Bitmap-word stage in its own function wstage (inline(never), about 46 instructions per word instead of 95 with spills): cbm / pbm merged in one
   array bm (72 words per 64 entries), formulas of u, u2 unchanged.  It writes the S2 indices of the set bits of u (list fa) and u2 (list f2)
   with KU = 10 resp. 2 branch-free slots per word, then a loop for the rest.  KU matters: 4 / 6 / 8 / 10 / 12 / 16 slots = 16.9 / 15.6 / 14.8 /
   (13.9-14.0 with float-first for 8 and 10) / 14.4 / 14.9e9 cycles per 8 slices: a `while u != 0` exit mispredicts once per word (17.0M words per slice).
2. Float-first [NOFF=1 off; off with PREDROP, NODIR, PRECHK]: the opposite-only candidates go to the bandscan16 pre-test (ftest, unchanged)
   BEFORE the exact 16-prime test; the 16-prime test is applied only to lanes the pre-test does not drop (kept or counted in big only if they
   pass).  36.4M float steps instead of 25.4M, but 72.8M 16-prime tests removed: -6% cycles (14.9 -> 14.0e9 per 8 slices W2, 17.8 -> 16.9 W3).
   It was slower in seat 1 and in my first try (+9%) only because the index list was built by a mispredicting loop.
3. Walk: 4 branch-free steps before each exact kp2 loop [NOBS=1 off]: -7% (15.1 -> 14.0e9 per 8 slices).  kp2 is sorted, so the count of
   kp2[j-1..j-4] > t is the number of steps the loop would take, capped at 4; the exact loops continue from there.
4. Per pair: forbidden residues in NEON (vfq = (p - (q1 + qv) mod p) masked at 0; startup check against forb2 on 300000 random pairs),
   vdup constants hoisted out of the scan, float constants built only when a list is nonempty; dead tables deleted (ta, tbv, tcv, tdv, la..ld,
   xa1.., a2, b2, c2b, d2b, lmt).  Diagnostic popcounts for PF in / SAMEPF in removed (cfg diag keeps them); FLAGGED is exact (list lengths).
5. Memory [NOTRIM=1 off]: build() merges the three lists in place from the back (no half-size generations), s2.k / m / l / pc / s8 are freed after
   setup (walk tie check, stage B classes, PRECHK and audit read k, mask, l from kl2).  Freeing s2.l one step earlier made RSS WORSE (+16 B per
   entry: macOS reuses the freed block for kp2 and p2 needs a fresh one), so the order of frees is the measured one.
Not adopted (MEASURED): g2^2 stored (b20cg: 3.011 vs 3.054e9, inside noise, instructions equal, changes a float formula: dropped); wstage
inlined (equal); 16-prime loop with KU = 6 / 8 slots on the old layout (equal); lto=fat / codegen-units=1 / panic=abort (below).
Not built: pairing the odd float steps across pairs (at most 2.6M half steps of 36.4M, <= 1.5% of scan instructions, needs per-lane constants).

## Gate (CHECKED)
bandscan20d (diag build): byte-identical after the fu1 normalisation, ALL lines including every diagnostic counter, to the stored references
(bandscan8 / b8x outputs of fu2/g) on slice_W2, slice_W3, alt_W2, alt_W3 at 19/20, 20/22, 22/22 (12 of 12) and plants pl1-4 (1 SURV each),
ps1-3, ps5 (0), ps4 (1) with NOFILTER=1.  bandscan20 and bandscan20_pgo (production builds): identical on the same 12 + 9 after norm2.
RELAXATION USED, production build only (norm2 in gate20.sh): (a) the line "PF k .. in .. out .. rate" (in = 0 not counted, out = 0 not counted
under float-first); (b) "SAMEPF in" (0, not counted); (c) FILTER skipped and opp_ok: candidates dropped by the pre-test that would have failed
the 16-prime test are counted in opp_ok instead of skipped; the SUM skipped + opp_ok is compared and is equal.  Everything else is byte-identical:
RESULT (hits, floatpass, modq, nofloat, big, nonpos, same counts), PRESAME, SAMEPF out, sa_ok, sb_ok, every NOFLOAT / SURV / SAMESURV line, FLAGGED.
Switches, bandscan20d (all lines) and bandscan20 (norm2) against bandscan19 under the same env, slice_W2 and slice_W3 at 20/22, all EQUAL:
NOTILE=1, NOWTAB=1, NODIR=1, NOBIG=1, BIGCHK=1 (488989 / 698834 tested, 0 violations, also with NOFF=1; alt_W2 489524, 0), NOFF=1, NOBS=1,
NOTRIM=1, PREDROP=1 TSTAR=2e7, TB=64, TG=7 TB=100000.  W2 only: PRECHK=1 (50780748 tested, 0 violations, vecmismatch 0), NOFAST=1,
PREDROP=2 TSTAR=2e7 (clsviol 0).  NOTILE=1 on alt_W3.  CHK8 does not exist in bandscan19 / 20.
8-slice inputs m8_W2, m8_W3, m8x22_W2 (22/22), m8s1923_W2 and splits 19/22, 21/22, 20/23 (W2), 21/23 (W3): EQUAL to bandscan19.
"19 23": bandscan20d is byte-identical (all lines) to the stored 20/22 references on slice_W2, slice_W3, alt_W2, alt_W3.
Not gated: production window file, sampmod != 0 (old loop, untouched; lists then built by the old merge), 0 < maxp < max.  The plants run with
NOFILTER (no bitmap stage), so wstage and float-first are covered by the slices only (their NOFLOAT / SURV lines go through the kept lanes).

## Lineage (MEASURED, one back-to-back round, same machine state, one core, nice 19, load 9.2-9.7, Apple M4; incl. setup; g/lineage20.log)
| version | split | W2 user s | W2 cycles e9 | W2 instr e9 | W3 user s | W3 cycles e9 | W3 instr e9 | RSS MB |
|---|---|---|---|---|---|---|---|---|
| bandscan5 | 19/20 | 18.9 (earlier) | - | - | about 24 (earlier) | - | - | - |
| bandscan6 | 19/20 | 10.36 | 35.82 | 123.0 | 13.96 | 48.27 | 166.8 | 232 |
| bandscan8 | 19/20 | 3.33 | 11.27 | 50.4 | 3.72 | 12.94 | 65.7 | 246 |
| bandscan14 | 20/22 | 1.55 | 5.61 | 16.38 | 1.87 | 6.68 | 19.37 | 630 |
| bandscan15 | 20/22 | 1.12 | 4.09 | 12.19 | 1.33 | 4.79 | 14.06 | 705 |
| bandscan16 | 20/22 | 1.01 | 3.71 | 11.84 | 1.15 | 4.17 | 13.51 | 705 |
| bandscan19 | 20/22 | 0.92 | 3.36 | 11.95 | 1.02 | 3.74 | 13.66 | 701 |
| bandscan20 | 20/22 | 0.75 | 2.79 | 11.35 | 0.90 | 3.24 | 12.92 | 541 |
| bandscan20 | 19/23 | 0.95 | 3.47 | 13.24 | 0.99 | 3.70 | 14.78 | 911 |
(The file band/bandscan5 on disk is no longer bandscan5: it runs in 3.06 / 3.81 s with the instruction count of bandscan8, so its row is the
earlier measurement.)  Single slice, 8 rounds, bandscan20 (sorted cycles e9): W2 20/22 2.75-3.00 (median 2.89), W3 3.13-3.38 (3.24);
19/23 W2 3.32-3.52 (3.38), W3 3.63-4.06 (3.85).  bandscan20 vs bandscan19 single slice: -17% / -13% cycles.
Production style, 8 consecutive slices in one process (total; per slice = total / 8):
| version | split | W2 total cycles e9 / user s | W2 per slice | W3 total | W3 per slice | RSS MB |
|---|---|---|---|---|---|---|
| bandscan16 | 20/22 | 20.33 / 5.90 | 2.54e9 / 0.74 s | 23.92 / 6.87 | 2.99e9 / 0.86 s | 706 |
| bandscan19 | 20/22 | 16.92 / 4.80 | 2.12e9 / 0.60 s | 20.92 / 6.03 | 2.62e9 / 0.75 s | 709 |
| bandscan20 | 20/22 | 13.84 / 3.93 (3 more rounds 13.88-14.20) | 1.73e9 / 0.49 s | 16.87 / 4.84 | 2.11e9 / 0.605 s | 541 |
| bandscan20 | 19/23 | 13.02 / 3.65 (3 more rounds 13.27-13.31) | 1.63e9 / 0.46 s | not run | - | 911 |
| bandscan20_pgo | 20/22 | 13.50-13.84 | 1.71e9 | 16.40-16.41 (earlier build) | 2.05e9 | 541 |
Marginal slice (8-slice minus 1-slice, over 7), W2: bandscan19 1.94e9, bandscan20 20/22 1.59e9 (1.22x), 19/23 1.41e9; W3: 2.45 -> 1.95e9 (1.26x).

## Split (MEASURED): "19 23" against "20 22", same V, same slices, identical output
RSS 911 MB against 541 MB (bandscan19: 1363 against 702); setup 0.58 s against 0.33 s per process; marginal slice -11% (1.41 against 1.59e9);
8 slices per process -5% (13.27-13.31 against 13.88-14.20e9, 3 rounds); single slice +17% (setup).  HEURISTIC (extrapolated, not run): at 64
slices per process 92 against 103e9 cycles, -10%.  DOCUMENTED DEFAULT: "19 23" for production processes of 8 or more slices (4 workers =
3.6 GB); "20 22" for single-slice runs or when memory is short.  The mechanism is unchanged: input line 2.

## Compiler (MEASURED, 8-slice W2, 3 rounds, cycles e9; all outputs identical)
-C opt-level=3 -C target-cpu=native (delivered) 13.96-14.56; -O -C target-cpu=native 13.94-14.37; no target-cpu 14.05-14.47; + codegen-units=1
14.00-14.33; + lto=fat + codegen-units=1 + panic=abort 13.88-15.10 (W3 16.93-17.27 against 16.78-16.94): nothing.  PGO: llvm-profdata exists
(/Library/Developer/CommandLineTools/usr/bin, Apple LLVM 21, reads the rustc LLVM 22 profile); profile = slice_W2 + slice_W3 at 20/22 (pgo.sh):
13.37-13.88 (W3 16.40-16.41), about -2.5%; delivered as bandscan20_pgo, gated (norm2) on the 12 inputs + plants.

## For the Sonnet reviewer (soundness-relevant changes since the reviewed bandscan14)
1. bandscan15 (never reviewed): the bitmaps give supersets (u, u2) of the entries with flag bits; every set bit still gets the exact 16-prime
   test.  Check wstage formulas against f_bm (bm layout, POFF, q < p asserts) and the claim "bits 1, 2 of pb need a bit of sa | sb".
2. bandscan16, certain-big rule (note at pbig) and its audit BIGCHK; the fused ftest forms (startup self-check) and the merged range test (dhe0).
3. bandscan19 tiling: per-V state (i, jhi, jlo, jmid), "jhi < bfloor" deferral.
4. bandscan20 float-first (f_pff.txt note; pair loop "if pff"): a candidate dropped before the 16-prime test; kept / big lanes re-tested (t0, t1);
   BIGCHK lanes; the duplicate lane when the list is odd; cfg diag recount (nfail).
5. bandscan20 walk bstep (4 branch-free steps, needs kp2 nondecreasing) and the tie check through k2at (kl2.w0, 36 low bits of w1).
6. bandscan20 build(): in-place backward merge, tie order (old before shifted), write index never ahead of an unread element.
7. bandscan20 NEON forb (vminq_u8(s, s - p) needs both residues < p <= 59) and za from the lane of h1 | hv; frees of s2.k / m / l (old loop
   for sampmod != 0 still reads them: frees are skipped when full).
8. wstage slots: a slot of an exhausted word writes one u32 at fa[na] / f2[n2] without advancing (buffers have 72 spare entries).

## What is left
1. The scan is now 6.7e9 instructions at IPC 4.3 (1.59e9 cycles per W2 slice).  Largest blocks: wstage 17.0M words x about 120 (compress slots),
   float steps 36.4M x about 39, walk 19.8M pairs (14.6M of them with an empty window).
2. Next subatom: the compress (10 slots per word for 4.3 set bits): a row-dependent slot count, or a flattened bit stream without the
   load-in-the-loop dependency.  Then the 14.6M empty-window pairs (walk only): a per-V bound on i that skips the tails.
3. Odd-step pairing across pairs: <= 1.5%.  g2^2: nothing.
4. Setup is 0.33 s (20/22) / 0.58 s (19/23) per process: run as many slices per process as the job layout allows.
5. bandscan20 is NOT reviewed.  Production should run the plain build; keep bandscan20d for audits (same source, --cfg diag).
