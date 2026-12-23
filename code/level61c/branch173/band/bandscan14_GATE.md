# bandscan14 gate record (2026-12-23, scratch build, not in the repo)

Files (all under /private/tmp/claude-501/s/877942808461/scratchpad/fu1/):
bandscan14.rs, bandscan14 (rustc -O -C target-cpu=native), bandscan14_A.rs (stage A only, before stage B code),
gate.sh (gate driver), pdchk.gp (exact-rational check of dropped hits), b8x (bandscan8 with the n2l assert raised to 2^24;
source /private/tmp/claude-501/s/877942808461/scratchpad/mc_f2/b8x.rs, diff to bandscan8.rs is that one line),
in2022/ and in22/ (the four gate inputs with line 2 = "20 22" resp. "22 22"), g/ (all normalised outputs, stderr, logs).

Normalisation (same as the bandscan6/7/8 gates): drop BUILD/SETUP lines, strip " secs .. hits/s ..", sort; compare with cmp.

## Stage flags
- default: stage A (fusion). NOFAST=1 switches the NEON pre-test off (bandscan12 behaviour). PRECHK=1 = bandscan10 audit.
- PREDROP=0 (default) stage B off; PREDROP=1 stage B on; PREDROP=2 stage B audit (nothing dropped; every hit that
  PREDROP=1 would drop is marked, checked against the slack rules, tallied; PDSMOD=k prints a 1/k sample plus ALL
  same-side-flagged drops as "PDS mask m fl f"). TSTAR (default 3e7) must match the window (asserted to 2%).
- split (stage D) is the input line 2 only: "20 22" instead of "19 20". No code switch.

## Stage A: fusion of bandscan10 (NEON pre-test) and bandscan12 (bytewise S2 prefilter + prefetch)  -- EXACT (CHECKED)
Command: ./gate.sh ./bandscan14 final      (reference: the installed band/bandscan8, same inputs)
  slice_W2 EQUAL (23 lines)  slice_W3 EQUAL (34)  alt_W2 EQUAL (26)  alt_W3 EQUAL (43)
  plants NOFILTER=1: pl1..pl4 EQUAL (1 SURV each), ps1,ps2,ps3,ps5 EQUAL (0 SURV), ps4 EQUAL (1 SURV)
  slice_W2 RESULT: blocks 256 hits 759139142 floatpass 145 modq 0 nofloat 19 big 510126 (identical to bandscan8)
  FLAGGED (entries reaching the exact 16-prime test): W2 81208899 of 759139142 hits, W3 114501366
PRECHK=1 (bandscan10's own audit, fused binary):
  19/20 slice_W2: tested 50793902 rejected 50281173 violations 0 vecmismatch 0
  20/22 slice_W3: tested 71635215 rejected 70910279 violations 0 vecmismatch 0

## Stage D (done before B at the coordinator's request): rebalanced split  -- EXACT (CHECKED against b8x on the same input)
The slice (stride 4096 of V) is a different set of Z when |V| changes, so the reference is bandscan8-with-raised-assert
(b8x) on the SAME rebalanced input; b8x on the 19/20 inputs is bandscan8.
Command: NOPLANT=1 IN=in2022 ./gate.sh ./bandscan14 Boff2022 ./b8x b8x2022     (20/22/17, 32 blocks per slice)
  slice_W2 EQUAL (31 lines)  slice_W3 EQUAL (48)  alt_W2 EQUAL (25)  alt_W3 EQUAL (42)
Command: NOPLANT=1 IN=in22 ./gate.sh ./bandscan14 Boff22 ./b8x b8x22           (22/22/15, 8 blocks per slice)
  slice_W2 EQUAL (31)  slice_W3 EQUAL (35)  alt_W2 EQUAL (39)  alt_W3 EQUAL (35)
Production window (in2/W3_0.txt, T*=3e7, line 2 = "20 22", line 5 = "4096 11 0"): bandscan14 == b8x.
Plants are 4-prime toy inputs and do not depend on the split (gated under stage A).
Split scan on slice_W2 (one run each, user s / RSS): 19/20 2.78 / 288 MB; 20/22 1.89 / 702 MB; 21/22 1.92 / 843 MB;
22/22 1.91 / 1074 MB; 22/21 2.06 / 741 MB; 21/21 2.06 / 544 MB.  20/22/17 is as fast as 22/22/15 with less memory.

## Stage B: rho-aware window (class level), flag default OFF  -- EXACT as an implementation of the drop rule (CHECKED);
## its USE still needs the coverage statement "step 1 covers every solution with a tail <= T*" (not settled here)
Rule implemented: hit dropped iff x < xcut (eps > 1.04(1+1e-5)/T*) and its S2 class c = floor(ln D2 / 2) is not special
for t = floor(4 ln D1) + floor(4 ln DV); "special" = the ln rho interval of the class meets one of three keep bands
(opposite: ln rho in (ln(1.04-bmax), -ln(1.04-amax)); same A: [lna-0.01, ln(T*^2/(1.04-bmax))+0.01]; same B mirror).
Audit PREDROP=2 evaluates for EVERY dropped hit the coordinator's slack rules (eps_lo/hi = eps -/+ 1e-14, factors 1e-9,
condition (iii) with 1e-9 M + 1e-13 T rho) for each mode flagged on the hit: clsviol must be 0.
Command (per input t): PREDROP=2 TSTAR=2e7 PDSMOD=1500 ./bandscan14 < in2022/$t.txt ; then gp pdchk.gp (exact rationals:
opposite min(u,y) <= T*; same side: no real root, or larger reciprocal root >= 1/T*).  Log: g/audit2022.log.
The gate inputs have the window of T* = 2.0139e7 (2.0206/eps(xlo)), hence TSTAR=2e7 there; production in2/ is 3e7.

| input (20/22) | hits | PREDROP | clsviol | PDS checked in GP (bad) | of which same-side | stdout(audit) == A | dump lines A minus B |
|---|---|---|---|---|---|---|---|
| slice_W2 | 759169698 | 19151833 | 0 | 16084 (0) | 3289 | yes | 0 |
| slice_W3 | 1070584548 | 27572652 | 0 | 23335 (0) | 4880 | yes | 0 |
| alt_W2 | 759232421 | 19131940 | 0 | 16101 (0) | 3325 | yes | 0 |
| alt_W3 | 1070514482 | 27520769 | 0 | 23157 (0) | 4735 | yes | 0 |
| in2/W3_0 slice, T*=3e7 | 718849166 | 19012759 | 0 | 16010 (0) | 3336 | - | 0 |
(22/22 inputs, earlier build, TSTAR=2e7: slice_W2 PREDROP 19376604 clsviol 0, 27784 PDS 0 bad; slice_W3 27776620, 39686 PDS 0 bad.)
Total exact GP checks: 162,157 dropped hits, 0 bad; largest smaller-opposite-tail / T* seen 0.975.

Counter identity (A = B-on + audit delta), slice_W2 20/22:
  opp_ok 50780748 = 31632204 + 19148544;  sa_ok 2847 = 1506 + 1341;  sb_ok 989 = 516 + 473;  PRESAME 7999 = 4710 + 3289;
  floatpass 139 = 132 + 7;  sameA(disc) 2837 = 1496 + 1341;  sameB(disc) 973 = 500 + 473;  PF out 50780748 = 31632204 + byflag[1];
  skipped 708385114 = 727535472 - 19151833 + 1475;  hits, nofloat, big, nonpos, modq, SURV/NOFLOAT lines unchanged.
  The same identities hold on slice_W3, alt_W2, alt_W3 (numbers in g/audit2022.log).
(ii) flag off: output identical to stage A (the Boff gates above are the final binary).
Visited (flagged) entries: W2 81197470 -> 50822194 (-37.4%), W3 114517757 -> 70836828 (-38.1%).
The ideal per-hit rule would drop about 49%; the class granularity (ln D2 step 2) costs the rest.

## Stage C: not built.  See report (expected gain a few percent after B; scan is pair-bound, not hit-bound).

## Timings: see the table at the end (filled from g/tim.txt).

## Final binary (after the setup change: chunked f64 products, stage-B tables built only when PREDROP != 0)
Re-gated in full: ./gate.sh ./bandscan14 final2 (4 inputs EQUAL to bandscan8, 9 plants EQUAL);
20/22 and 22/22: 8 inputs EQUAL to b8x; PREDROP=1 output on the four 20/22 inputs identical to the audited B-on output;
PRECHK 20/22 slice_W2: tested 50780748 rejected 50267841 violations 0 vecmismatch 0; PREDROP=2 alt_W3: 27520769 clsviol 0.
Setup (BUILD+tables) user time at 20/22: 0.30-0.40 s (was 0.49 s), included in every figure below.

## Timings (MEASURED; one core, nice -n 19, user seconds per slice 1/4096 INCLUDING setup; load average 18.5-20.3
## throughout (uptime per round in g/tim2.txt); min of 3 alternating rounds, all three values in brackets)
| stage | input split | W2 s/slice | W3 s/slice | visited (flagged) W2 / W3 | RSS | gate |
|---|---|---|---|---|---|---|
| bandscan8 (reference) | 19/20/20 | 4.07 [4.07 4.48 4.43] | 4.42 [5.78 4.49 4.42] | 759139142 / 1070.6M (all window hits) | ~290 MB | - |
| A fusion | 19/20/20 | 2.64 [3.13 2.64 3.10] | 2.80 [3.52 3.06 2.80] | 81208899 / 114501366 | 290 MB | EXACT: 4 inputs + 9 plants |
| A + D split | 20/22/17 | 1.80 [2.03 1.80 2.08] | 2.09 [2.69 2.09 2.27] | 81197470 / 114517757 | 631 MB (661 MB before setup change) | EXACT vs b8x: 4 inputs |
| A + D split | 22/22/15 | 1.67 [1.67 1.86 1.81] (earlier build) | 2.25 [2.51 2.25 2.27] | 81185115 / 114461652 | 965-1074 MB | EXACT vs b8x: 4 inputs |
| A + D + B (PREDROP=1) | 20/22/17 | 1.76 [2.01 1.76 1.91] | 2.28 [2.48 2.28 2.32] | 50822194 / 70836828 | ~640 MB | rule audit clean; coverage statement open; default OFF |
| C | - | not built | - | - | - | - |
4 workers: 20/22/17 about 2.6 GB total, 22/22/15 about 4 GB total.
Stage B: 37-38% fewer visited entries, but no time gain resolvable above the +-15% run-to-run noise at this load.
