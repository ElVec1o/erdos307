# split1249 (v1.78.2): no member of exactly 12 primes at level 61

Computer-assisted proof of the case k = 12 of `prop:l61sides` (paper, Section "Level 61"): no solution with
|U| = 61 has a member P with exactly 12 primes (equivalently, no split 12+49). Case A uses `cor:l61n167`
(computer-assisted, v1.78.1); cases B and C use `prop:onemodfour` (law modulo 4) and the bound z >= 96,737,070.
Not formalised. It does not use Y. Qiao's statement that 12+49 is impossible, nor his replay kit or data.

## Reduction (proved in the paper)
- 2 is in Q (parity, `lem:l61local`(c)). z = max P >= ZB = 96,737,070: if z < ZB, N(P) < 12 (ZB-1)^11 < 2*3*...*227
  <= D(Q) = N(P) (GP, `bounds.gp`; false at ZB + 1).
- At most two primes of U exceed 3000; z is one, u the other if any. Cases (exhaustive):
  A: no u, or u in Q with u <= 2^30. B: u in Q, u > 2^30. C: u in P (u >= 3001).
- A (z-CRT): an item is (A_in, X), A_in the odd primes <= 167 of P \ {z} (11-j of them), X its primes in (167, 3000]
  (j of them). For q in Q0 = {primes <= 167} \ A_in (2 included): either q | N(A) (rejected exactly: w_q = 0 mod q),
  or z = z0 mod M = D(Q0)^2. A Lagrangian bound (`bounds.gp`, `dev/lagr_calls.gp`) gives zmax < M for every item
  (asserted per item: jfail = 0; least margin ln(M/zmax) = 20.98), so z = z0; an item passes only if
  frac(z0/M) <= zmax/M (u64 fixed point, true value in [acc, acc + 39) ulps, kept on the safe side); a pass would go
  to the exact bigint test.
- B: `famx` regime (ii) of `../split1150full/` generalised (11 odd primes, no 1/2 offset, (a, b) = (ZB, 2^30)) over
  the 49,962 families S(W) > 2 - 2^-30 - 1/ZB (one more than the 49,961 with S(W) > 2); exact test `int_ii`.
- C: regime (iii) (10 odd primes, (a, b) = (3001, ZB)) over the 130,626 families S(W) > 2 - 1/3001 - 1/ZB (not
  restricted to contain the primes <= 167); Q has no tail, so the local law sigma(Q) = p (mod p^2) at every p in
  F0 = P \ {u, z} is checked first (exact table arithmetic), then `int_iii`.

## Files
- `s1249/` (Rust crate: `main.rs`, `casea.rs`, `fam.rs`), modes `consts`, `families`, `plan`, `recount`, `work`, `selftest`,
  `plant`, `xcheck`, `cval`, `gate`, `one`; `bounds.gp` (size bound, mass facts, Lagrangian bounds F1-F4).
- `run_all.sh` (2 workers; each `s1249_bin work` under `memguard.sh` with a 3 GB RSS cap, nice 19; units claimed
  by `mkdir prod/claims/<unit>`; resumable; `touch prod/STOP`), `memguard.sh` (polls RSS every 0.5 s, kills above the
  cap, prints `MEMGUARD peak_kb=...`), `verify.sh` (prints COMPLETE; rebuilds families and plan and recounts).
- `dev/` (validation, before production): `selftest.log`, `selftest_final.log` (final binary: T1-T7 passed),
  `bounds.log`, `recount.log` (second count of the items of A per j, identical to the plan), `plant.txt` (planted
  near-solutions: B 669/669, C 85/85), `xcheck_B.txt`, `xcheck_C.txt` (independent f64 listing: 315/315 and 279/279
  agree), `cval_C.txt` (cascade vs bigint sigma(Q) mod p^2 on 27,555 candidates; cascade vs int_iii on 5.8M), and the
  **gate** `gate1150.txt` / `gate_mine_sorted.txt` / `gate1150.time`: the generalised code run with the 11+50
  parameters reproduces 315/315 sampled FAM lines of `../split1150full/` bit for bit.
- `prod/`: `done_lines.txt` (the 2,232 DONE unit lines), `plan.txt`, `plan.log`, `families.log`, `run_all.log`,
  `w0.err`, `w1.err` (`/usr/bin/time -l` and MEMGUARD lines: peaks 72 and 87 MB, killed = 0; the home-directory prefix in their MEMGUARD lines was scrubbed to `<home>` after the run), `verify.log`.

Not shipped (`.gitignore`): `s1249_bin`, `s1249/target/`, `prod/w*.out` (10 + 1.6 MB; their DONE lines are in
`done_lines.txt`), `prod/families_B.txt`, `prod/families_C.txt` (11 + 30 MB, regenerated in 2 s), `prod/claims/`,
`dev/gate_prod_all.txt` (5.4 MB), `memguard_lean.sh` (unrelated to this run). To re-check: build
(`cargo build --release` in `s1249/`, copy the binary to `s1249_bin`), `./run_all.sh 2` (about 100 s wall on 2 threads
in production, 2026-12-12 05:11-05:13 +07), then `./verify.sh`.

## Result (verify.sh: COMPLETE)
- A: 534,537,499 items (j = 0..5: 1,609,478 / 39,483,860 / 170,224,217 / 234,463,327 / 86,765,340 / 1,991,277;
  none for j >= 6); 199,885,756 rejected (w = 0 mod q); 0 passes; jfail 0; min ln(M/zmax) 20.98; 40,951 sampled
  items re-checked by exact bigint CRT, all equal.
- B: 31,442 families, 647,486 candidates, all in the window, all tested exactly: 0 integral (u, z).
- C: 83,550 families, 1,394,536,167 candidates: 0 pass the mod p^2 cascade.

## Limits (from the audit, private)
B and C were not re-derived independently (their regime semantics were checked through the gate, which uses the
11+50 parameters). The exact stages of A and C never fired in production (planted tests only); B ran 647,486 real
exact tests. The j >= 2 item counts and the C family counts have a second count with the same derivation only.
