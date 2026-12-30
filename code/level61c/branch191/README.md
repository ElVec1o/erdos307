# branch191: h = 191, |U| = 61, plan A (built 2026-12-27, NOT launched)
Clone of branch181 (parameterised pipeline) with the proven plan-A pieces of build191/PLAN.md.  Nothing here is a result about #307.  Labels: PROVED / CHECKED / MEASURED / ESTIMATE / GUESS.  See READY.md for status and the launch command.

## Differences from branch181 (and where each comes from)
| piece | change | label |
|---|---|---|
| config | `H.conf` H=191 + plan-A parameters (LCUT 8e12, TSTAR 6e6, U1 3000901, USIEVE_T 1e9, G1X 1e8, NB_SYNJ 64, BPU 4), all overridable by environment (tests); `hconf.sh` also stops if the folder is not named `branch<H>` | built |
| stage B (generic and tails step 1) | wheel (y <= 2e12) replaced by `synj2` (build191/synj, CHECKED), 64 equal y-ranges tiling [1, LCUT], `Bfin` / `verify_recount.sh` check the tiling, core count and survivors 0 | CHECKED engine, ported |
| LCUT | mitm_tail LIM = LCUT = 8e12 for generic and tails (G3) | engine CHECKED at 8e12 only at tiny size here |
| stage C | one mitm_tail process per unit over BPU blocks with NT threads (live `q/THREADS_mitm`, default 2) instead of one call per block (NT never worked: split191 MEASURED) | built |
| S2 | `usieve_prod` (build191/usieve_g1, CHECKED), T = 1e9 | |
| S4 | U1 = 3000901 asserted by Tprep as ceil(1/(2/T* - 1e-10)); no middle sieve, no TM units, no middle wheel (S4_proof.md PROVED, S4_check.md CLEAN; depends only on prop:l61height1e10) | |
| G1b | remainder tree (g1.gp, X = 1e8) after rs on generic open cores, certificates re-checked by g1_verify.gp inside the unit | CHECKED engine |
| wit_deep | kept on generic, dropped on tails (kills 0 there, MEASURED at 181; identity re-checked at tiny size in gates.sh) | |
| queue | unit order = priority: Tprep, sieves, band units longest family first (tails/bandplan.txt), then the generic chain, tails step 1; class caps are LIVE files; retry twice then ALARM; RSS guard 10 GB (guard_rss.sh) + synj2 `rss=` cap | |
| band | unit size from the cost fit (<= 0.3 core-h per unit, power of 2 of the 64 offsets); family 104 (16.4 core-h) = 64 units | MEASURED fit |

## Files
`launch.sh` (do not run yet), `qctl.sh`, `qworker.sh`, `qunits.sh`, `tails/tails_units.sh`, `qlist.sh` (planned unit list with estimated core-h), `gates.sh` (tiny gates, log in gates/), `verify_recount.sh` (rewritten for the new units), `verify_rs_run2.sh`, `verify_chain2.sh` (ported), `tails/verify_mod4.gp`, `tails/sliver.gp` (H from the environment, unchanged), `stage0/` (built, 2.5 GB), `tails/` (Tprep done: families, near, live, bandplan).
Live files in q/: NICE, CLASSMAX_{mitm,band,synj,gp,sieve}, THREADS_mitm, TARGET_WORKERS, PAUSE, STOP, ALARM, MITM_HOLD.
