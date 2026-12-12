# split1348 (v1.78.2): no member of exactly 13 primes at level 61

Computer-assisted proof of the case k = 13 of `prop:l61sides` (paper, Section "Level 61"): no solution with
|U| = 61 has a member P with exactly 13 primes (equivalently, no split 13+48). With the cases 5 <= k <= 12 and the
bounds for 2, 3, 4 primes, `cor:l61sizes`: each member has between 14 and 47 primes. Uses `cor:l61n167`
(computer-assisted, v1.78.1) throughout and `prop:onemodfour` (law modulo 4) in part (2). Not formalised. Does not use
Y. Qiao's statements (his notes claim at least 11 primes per side), his kit or data.

## Reduction (proved in the paper)
Notation: D(X) = product, N(X) = D(X) S(X), S(X) = sum of reciprocals; A = P \ {z}, z = max P, x = S(A).
- 2 is in P (parity, `lem:l61local`(c)). z >= Z_13 = 19,594,951: 13 (Z_13-1)^12 < D_48 <= 13 Z_13^12, D_48 the
  product of the 48 smallest odd primes (`bounds.gp`, exact). At most two primes of U exceed 3000 (T_58 + 3/3001 < 2).
- (1) One large prime: W = U \ {z} (60 primes <= 3000, all primes <= 167 among them). z = (D(W)/D(A) - D(A))/N(A)
  gives z >= Z' = 145,731,529,570,418,782,092,008,454,346,699,721,821 (~e^87.87; `bounds.gp` writes `Z1.txt`), so
  S(W) > 2 - 1/Z'. Identity: x (S(W) - x) = 1 - D(A)^2/D(W). If S(W) > 2, x is within D(A)^2/sqrt(F^2 - 4D^2) of a root
  r of Y^2 - S(W) Y + 1 (F = N(W), D = D(W)). With M_W >= D(A) (Lagrangian bound, f64) and the exact premise
  sqrt(F^2 - 4D^2) >= (2^20 + 2) M_W^4, Legendre's theorem makes x = N(A)/D(A) a convergent of r with q <= M_W and
  next partial quotient >= 2^20 ("flagged"); every flagged convergent gets the exact test (q even, squarefree, 12
  primes of W, p = N(q), z = (D/q - q)/p integral, then N(P) = D(Q), N(Q) = D(P)). If the premise fails but
  sqrt(...) > 2 M_W^4 ("weak"), every convergent with q <= M_W is tested; otherwise UNRESOLVED (never happened).
  The law modulo 4 is not used here.
- (2) Two large primes: W = U \ {u, z} (59 primes <= 3000 containing all primes <= 167), u > 3000. `bounds2.gp`:
  z >= 1.56e39 (u in Q), z > 2.09e21 (u in P, using u < z); the programs use ZB = 10^19. Law mod 4 with z's class
  free: t_W + [u = 3 mod 4] = 1 or 2 mod 4 (t_W = number of primes = 3 mod 4 in W), so t_W = 3 is out.
  - Part CF, u in (3000, U1 = 2e6], either side: the identity of (1) only uses that z is the one prime outside
    W' = W u {u} (A may contain u), so (1) runs on W' with ZB for Z'.
  - Part L, u > U1: families with S(W) > 2 - 1/U1 - 1/ZB and t_W != 3. C1 (u in Q): window listing of
    A = {2} + 11 odd primes of W (window (ii) of split1249 with (a, b) = (ZB, U1)); for odd p in A,
    1/u = p - S(W \ A) (mod p^2) (`lem:l61local`(a), members exchanged; z does not enter): killed if 0 mod p, else u
    is fixed modulo prod p^2 > 2^83, so u <= 2^60 forces one u* (Garner), killed unless u* <= 2^60 matches every
    residue; candidates in the window for u > 2^60 and any pass go to the exact `int_ii`. C2 (u in P): window (iii)
    with (a, b) = (U1, ZB) over F0 = P \ {u, z} = {2} + 10 odd; Q = W \ F0 has no tail; cascade S(Q) = p (mod p^2) at
    every odd p in F0; a pass goes to the exact `int_iii`.

## Result (verify.sh and verify_two.sh: COMPLETE)
```
(1)  families 416435613 (recount 416435613); strong=416435613 weak=0 conv=39385721152 steps=40218592378 flagged=52261
     min_margin=11.5824 max_lnM=58.8310                                                                  COMPLETE
(2)  Part CF: u=148503 pairs=2852033824 (recount 2852033824); strong=1838393638 weak=1013640186 conv=299927022530
     flagged=108021438914 min_margin=0.0000
     Part L : families=31481 (fam2 31481); C1 cand=356641306859 narrow=0 crt_pass=0 exact=0  C2 cand=65098462099
     cascade_pass=0                                                                                      COMPLETE
```
- (1): exact-test stages of the 52,261 flagged convergents: 34,713 q odd, 16,713 not squarefree over W, 835 omega != 12,
  0 further. min S(W) - 2 = 4.4e-12 (all S(W) > 2; special 0, unresolved 0).
- (2) Part CF: 108,021,438,914 convergents tested (flagged in strong pairs, all with q <= M in weak pairs): 72,722,814,483
  q odd, 33,849,471,218 not squarefree over W', 1,449,153,203 omega != 12, 10 with p != N(q), 0 further. unres 0,
  special 0, fallback 0. Weak pairs are about 35% (they grow with u); for them every convergent is tested, so weak costs
  time, not rigour.
- `min_margin=0.0000` in Part CF is a rounded diagnostic: the minimum over strong pairs of
  ln s - ln(2^20 + 2) - 4 ln M, printed with 4 decimals. "Strong" is decided in exact BigUint arithmetic
  (s >= (2^20 + 2) M^4), so the margin is >= 0 by construction; 0.0000 means a value below 5e-5, not a failure.
- (2) Part L: C1 no candidate in the window for u > 2^60 (narrow 0), none killed by p | residue (kill0 0), no u-CRT
  pass, no exact test; C2 no cascade pass.
- Runs: (1) 2026-12-12 05:14-06:10 +07, 40 jobs on 2 workers, 6,602 s CPU (1.8 core-h), peak RSS 2.6 MB per job.
  (2) 07:00:34-21:41:10 +07, 2,000 jobs on 4 workers, sum of per-job times 210,490 s (58.5 h; processes at about 70%
  CPU on a loaded machine), peak RSS 131 MB, memguard caps 3 GB / 700 MB, 0 kills. Every binary at nice 19.

## Reproduce
```
cd cf1 && cargo build --release && cd .. && cp cf1/target/release/cf1 cf2_bin && cp cf2_bin cf1_bin
gp -q bounds.gp; gp -q bounds2.gp          # Z_13, Z' (writes Z1.txt), the z bounds of (2)
./run_all.sh                                # (1): 40 jobs, ~1 h wall on 2 threads
./run_two.sh                                # (2): 2,000 jobs, ~15 h wall on 4 threads (NW=4), ~58 worker-hours (wall time of the 4 workers; CPU time is lower on a loaded machine)
./verify.sh; ./verify_two.sh                # each prints COMPLETE
```
Both scripts are resumable (`touch prod/STOP` or `prod2/STOP`; running jobs write STOPPED and are redone). The
shipped per-job outputs suffice for the verify scripts; they rerun only the cheap recounts (`cf1 count`, `paircount`,
`fam2`), so a binary must be built first. `cf1_bin` (used for (1)) was built from an earlier state of the same crate;
the current source (`cf2_bin`, used for (2)) reruns gate59 identically and reproduces job 0/40 of (1) with the
identical DONE line, all counters and the hash (`dev/regate/`).

## Files
- `cf1/` (Rust crate: `main.rs` CF engine, one-prime production, enumeration, recounts, self-tests; `two.rs` Part CF/L,
  u-CRT, cascade; `fam.rs` window listing from split1249). Modes include `job`, `cfjob`, `ljob`, `count`, `paircount`,
  `fam2`, `gate59`, `selftest`, `xcheck`, `weakcmp`, `singlecmp`, `findcmp`, `ucrtcmp`, `lxcheck`.
- `bounds.gp`, `bounds2.gp`, `Z1.txt` (copies in `cf1/`), `xcheck.gp` (one prime, independent GP CF), `xcheck2.gp`
  (residues mod p^2, u-CRT and cascade decisions in GP; input `dev/rdump.txt`).
- `run_all.sh`, `run_two.sh`, `verify.sh`, `verify_two.sh`, `memguard.sh` (copy of split1249's; polls RSS, kills above
  the cap, prints `MEMGUARD peak_kb=...`), `run_all.log`, `run_two.log`.
- `prod/`: `job_0.out` ... `job_39.out`, `gate59.log`, `memguard.log`, `verify.log`. `prod2/`: `cf_0.out` ... `cf_999.out`,
  `l_0.out` ... `l_999.out` (one DONE line each), `memguard.log`. The home-directory prefix in `prod/gate59.log` and the
  two `memguard.log` files was replaced by `<home>` after the run.
- `dev/` (validation): `gate59.log` and `regate/` (the engine reproduces `cfbound/e4b.gp`: 276,375 / 1,087 / 0 on the
  31,441 families; regate with the final binary); `selftest.log` (1.6M partial quotients vs all-bigint reference;
  10,000 planted (W, A) flagged exactly once, 1,786 large-quotient steps; brute force on small analogues, 2,308,656
  subsets, all 530 Legendre cases listed); `tree.log`, `count.log` (416,435,613 by exact enumeration and by an
  independent f64 recount); `xcheck.log` (GP, 300 families, 29,182 convergents, 0 mismatches); `weakcmp.log`,
  `singlecmp.log` (strong vs test-all; one expansion vs two); `count59.log`, `twotail.log` (Part CF feasibility);
  `paircount.log` (pairs, min distance to the threshold 6.4e-14); `fam2.log` (**stale**: run with U1 = 1e6 before the
  final U1 = 2e6, hence 31,535 rather than 31,481; verify_two.sh reruns fam2); `findcmp.log` (fast lister vs
  reference on 6 families x 4 regimes); `ucrtcmp.log` (1e6 random + 1,490 planted, 0 mismatches); `xcheck2.log` (3,000
  samples, 0 mismatches, all rejections); `lxcheck.log`, `lxcheck_2e7.log` (independent f64 lister, below);
  `lbench*.log`, `listbench*.log`, `slice/`, `slice2/`, `job0_997.*`, `sample_dump.*` (timing and samples).

Not shipped (`.gitignore`): `cf1_bin`, `cf2_bin`, `cf1/target/`, `dev/families2.txt` (15.6 MB, written by
`cf1 fam2 dev/families2.txt`), `prod/claims/`, `prod2/claims/`.

## SHA-256 (as run)
```
efbe93d280c0a25f88d7a0a910566566ca88e19054a88c4c6992e4d2e72413cd  cf1_bin (not shipped)
92c84d34b9069e9391d0d06fecd05785a030d185594fc8316347545f298c59fc  cf2_bin (not shipped; = cf1/target/release/cf1)
7bd1001cf5e36c8fd6ac1390e2be08843ae408261007c8544d69c7efb147fa21  cf1/src/fam.rs
56d22dbdc5eee7f2e315a01b568655c88eab2c7309fc2e5cf0226cf0af312ed4  cf1/src/main.rs
c34aa9e63e05fac41bc9305020f3862b305de11932de324c39f8ac9b11a7fe20  cf1/src/two.rs
b06a587b955b1923ec94d1ab50314bde2e486e0a0e4798ebda656a45cc02269b  cf1/Cargo.toml
caa9aedebcdc6c09ec3d6d45db9c2ade3f2786ac79b203619b555f0e1f3334fc  cf1/Cargo.lock
dc095bec071b8866e7a303a99838766cb3e5f1b04f1cef9c210f7d9ca10b21f0  run_all.sh
9892696c0d1a3acc6955b7e987dc9c897d668994a8d17c71f50b0f1377308ca1  run_two.sh
fdcc1c134f2ffa58d771a51df559868d613c30a714f594dad949cf78d120d5c2  verify.sh
c9034c0a619a63befe1b8d8c533be11b8964db1331b42d652824dd9922ab953a  verify_two.sh
575a17db086bc103fead9b44e961d884e0a15af50de843acc5dd0e480ad27537  memguard.sh
ffdbeffabd991b444bb0c146370009fe17f91c5b2304e4ceb73d68aeb79dcf41  bounds.gp
95d531a45f265789e39630da4bf28838f6329459e87f8af6a0973cdd9dc71f53  bounds2.gp
87d49faa3b29ac29c2de3d66e1862562a41154518ae3d58dc58a63a12b79f844  xcheck.gp
4169ddb5a19eaaf5d26ce73ef399e54b96e7344184860d2f28e8978396546d31  xcheck2.gp
4a69ced7fb838477f9fd331ec503a4b9bcb84775fb0557cb0a8b3f83f6e6ce4e  Z1.txt
```

## Limits
Computer-assisted: exhaustive Rust programs in exact integer arithmetic, using `cor:l61n167` and the mod-4 law.
Floating point is used only for the bound M_W, with margin 1e-6 in the logarithm (and 1e-9 on the lower bound for
S(A \ {2})), and to choose the padded listing windows of Part L. The window lister was cross-checked against an
independent lister on a few families at smaller windows, and no end-to-end planted instance exists for u > 2e6.
In detail:
- The independent f64 lister (from split1249) agreed on 3 (family, regime) pairs at B = 1e9 (about 5e3 candidates
  each; the 4th was stopped by memguard at 1.6 GB, not a mismatch), and on family 0 in both regimes at B = 2e7
  (243,118 and 48,693 candidates, equal hashes; the next family was stopped by memguard at 1.0 GB, cap not raised).
  That is agreement at up to about 2.4e5 candidates, not at production size (about 1e7 candidates per family).
- `xcheck2` saw only rejections (0 u-CRT passes, 0 cascade passes): the accepting side of the C2 cascade was never
  exercised positively; the u-CRT accepting side is covered by the 485 planted passes of `ucrtcmp`.
- The exact tests of Part L (`int_ii`, `int_iii`) and the lister come from split1249; no candidate reached them here.
  The exact convergent test was reached up to its fourth stage (10 convergents of Part CF, p != N(q)) and never beyond.
- One implementation of the production path; the case was not independently re-implemented. An independent reading
  (AI-assisted, private) re-derived the case split, the bounds and the congruences, re-checked the logs and counts,
  and found no defect.
- There is no test on a true solution, because none is known.
