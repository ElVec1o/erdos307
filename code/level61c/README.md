# level61c (v1.77.9, v1.78.0, v1.78.1, v1.78.2, v1.78.5, v1.78.6, v1.78.7, v1.78.8)

Programs and logs behind Proposition "The branch omitting 173" and Corollary "every prime up to 173" (v1.78.5), and behind Proposition "The branch omitting 151", Remark "Two-tail supports and the law modulo 4"
and Proposition "A slice of the split 11+50" (v1.77.9), and behind Lemma "Root search", Proposition "The branches
omitting a prime from 107 to 167", the Corollary "every prime up to 167" and Proposition "Two identities, and a bound
on two tails on opposite sides" (v1.78.0; branch 167 and the primality certificates of the root search: v1.78.1), all in Section "Level 61" of the paper. Rust and PARI/GP.

- `branch151/`: the programs of `../level61b` with the branch prime set to 151 (`mitm.rs`, `wheel.rs`, `common.rs`,
  `near151.rs`, `wit_deep.gp`, `chk.gp`), the driver `drive.sh`, the completion check `verify.sh` (prints COMPLETE),
  the 37,594 cores left after witnesses (`wit151_deep_survivors.txt.gz`), the run logs (`logs.tar.gz`: 32 wheel shards,
  98 main and 69 exceptional mitm blocks) and the validation logs (`validation/`).
- `split1150/`: `tail6.rs` (depth-first search with exact leaf certificates; hypotheses in its header), the candidate  check `cand.gp` with `mkcand.sh` and its generator `gen.gp`, the driver `run1150.sh` (6 disjoint shards), the DONE line of every shard
  (`done_lines.txt`), and the result `summary.txt`, `candchk.txt` (SURVIVORS=0). The full leaf dumps (about 94 MB)
  are not included; `run1150.sh` regenerates them in about two core-hours.
- `modfour/`: `e5.gp` lists the 49,961 two-tail families with the number of primes 3 mod 4 in W, modulo 4;
  `families_t4.txt.gz` is its output (18,520 marked DEAD).
- `branchtools/` (v1.78.0): shared sources and scripts for the branches "every prime < h in U, h not in U": `nearh.rs`
  (enumeration of the cores with S(M) > 2 and of the cores with 2 - 1e-8 < S(M) < 2) and `wit.rs` (second enumeration
  of the cores with S(M) > 2), `wit_deep.gp`
  (Jacobi symbol and prime witnesses below 10^6), `bgh.gp` (prime witnesses in (10^6, 10^9] by batch gcd) and its
  independent check `bg_chk.gp`, `rs.gp` / `rs_run.gp` (root search) and its independent check `rs_verify.gp`,
  `wheel_fast.rs` and `mitm_fast.rs` (tails up to and beyond 2e12) with the reference programs `wheel.rs`, `mitm.rs`,
  `mk.sh` / `mk163.sh` (create a branch folder), `run_all.sh` (runner), `summary.sh` (counts from the logs), `tpl/`
  (per-branch scripts: `early.sh`, `lane.sh`, `xcheck.sh`, `verify.sh`, `verify_rs.sh`), and
  `validation/near_h79_103.log` (nearh: no core with S(M) > 2 - 1e-8 when the least omitted prime is
  79 ... 103) and `wit_h74_106.log` (wit: no core with S(M) > 2 there). See `branchtools/README.md` for the pipeline.
- `branch107/`, `branch109/`, `branch113/`, `branch127/`, `branch131/`, `branch137/`, `branch139/`, `branch163/`
  (v1.78.0), `branch167/` (v1.78.1): one folder per branch, created by `branchtools/mk.sh` (`mk163.sh` for 163, `mk167.sh` for 167). In each, `./verify.sh` must
  print COMPLETE and `./verify_rs.sh` RS VERIFIED; `../branchtools/summary.sh H` prints the counts of the paper's table.
  `validation/xcheck.log` (113 ... 139, 163 and 167): two mitm blocks and one wheel group redone with the reference programs, identical lines.
  For 163 the prime table of `mitm.rs` / `mitm_fast.rs` goes to 6000 (largest prime in an open core 4397); the
  reference binary of its xcheck is the 6000 build too; the rebuilt `mitm_fast` reproduced block 42 of 139 and the
  plan line of 157 (primes < 3000 only; `validation/gate_mitm_fast.log`).
  For 167 the tables go to 16000 in `mitm.rs`, `mitm_fast.rs` and `nearh.rs` (largest prime in a core 12619); the
  rebuilt `mitm_fast` and `nearh` are gated by `branch167/gate167.sh` (`branch167/validation/gate_*.log`: blocks of 139 and 163, the plan
  lines of 157 and 163, near.log of 163, all identical). See `branch167/README.md`.
- `branch173/` (v1.78.5): the branch omitting 173, Proposition "The branch omitting 173" and Corollary "every prime up to 173". Not a copy of `branchtools`: the first branch with 59-sets of mass above 2, so it has its own programs (wheel, meet-in-the-middle with one prime of the core above the tables, u-sieve, band scan of the splits of W2 and W3 for both tails above 3e7, second routes for the witness step, the u-sieve and the enumeration). Completion: `tar -xzf data.tar.gz && ./verify.sh` (must print COMPLETE); file roles and limits: `branch173/README.md`, `branch173/COVERAGE.md`.
- `branchtools/primecert/` (v1.78.1): primality certificates for the root search. Every root-search certificate of
  the branches 127 ... 167 has small factors below 10^6 and one prime cofactor of 91 to 118 digits: 71,332 cofactors
  in all. `gen.gp` / `gen_all.sh` (UNTRUSTED generator: PARI `primecert`, then Lucas steps) write
  `branch<h>/primecert/pc_<k>.txt`; `pc_lib.gp` is the independent checker (integer and Mod arithmetic only: no
  `isprime`, `ispseudoprime`, `primecert`, `factor`, `sqrt(Mod)`, `znprimroot`; affine curve arithmetic with every
  inversion checked to be of a unit; Lucas steps; trial division below 2^32 with its own sieve; the conditions are in
  its header); `rs_verify_cert.gp` with `verify_rs_cert.sh BRANCHDIR` redoes the `rs_verify.gp` check with primality
  from `pc_lib.gp` only (Euler's criterion, own Tonelli-Shanks, core primes trial-divided). `extract.gp`: the census
  of the certificates. Logs `logs/gen.log` (generator, branches 131 ... 167; 127 in an earlier run, not in this log), `logs/verify_<h>.log` (all RS CERT VERIFIED, problems 0).
  Archives `branch<h>/primecert.tar.gz`: those of 127, 131, 137, 139 (2.6 MB in all) are in git; those of 157, 163,
  167 (20, 34, 50 MB; 104.2 MB in all) are assets of the GitHub release v1.78.1, named `branch<h>_primecert.tar.gz` (rename to `branch<h>/primecert.tar.gz`; the Zenodo record of v1.78.1 holds the source tree only). SHA-256 of all seven in
  `PRIMECERT_SHA256SUMS` (run `shasum -a 256 -c branchtools/primecert/PRIMECERT_SHA256SUMS` from this folder).
  To re-check a branch: `cd branch<h> && tar -xzf data.tar.gz && tar -xzf primecert.tar.gz && cd .. &&
  branchtools/primecert/verify_rs_cert.sh branch<h>` (prints RS CERT VERIFIED; branch 167 about 25 min on one thread).
  Trust base: GP's integer arithmetic (multiply, divide, gcd, modular inverse, powering, `sqrtint`), its reading of
  the files, and the exact `issquare` of the root-search check; the generator runs in the same interpreter but shares
  no primality code with the checker.
- `branchtools/bgh_rt.gp`, `branchtools/mitm_fast_shard.rs` (v1.78.1, NOT used for any result): a remainder-tree
  version of `bgh.gp` (same certificates and open lists on 30,000 cores of 167, `validation/walltime_2026_12_11/bgh_rt_gate.log`)
  and `mitm_fast.rs` with sharding of a block by core index (shard sums equal the logged blocks main 31 and 40 of 157,
  `g157_*.log`). Kept for later branches; any use needs the gates and a completion check for the sharded log format.
- `branch157/` (v1.78.0): the first of these branches, without the batch-gcd step; wheel and 55 main blocks
  (0 ... 53 and 55) by `wheel.rs` / `mitm.rs`, the other 165 blocks by `mitm_fast.rs` after a gate block; main 56, 60
  and exc38 10 redone with `mitm.rs` (`xcheck/`), no wheel cross-check. Completion check
  `./verify_full.sh` (prints COMPLETE); root-search tests in `validation/rs_test.gp`, `rs_test.log`,
  `rs_on_151_survivors.log`.
- `cfbound/` (v1.78.0): `e4.gp` (continued fractions at 320 digits) and `e4b.gp` (exact integer continued fractions)
  with their logs and the list `fam_alive.txt` of the 31,441 families marked alive in `modfour/families_t4.txt.gz`: the computer part of the bound
  max(u,v) <= 12.67 W/Delta_0 (part CF2 of `e4.gp` is not used in the paper). See `cfbound/README.md`.

- `sides/`, `split1150full/`, `split1249/`, `split1348/` (v1.78.2): `prop:l61sides`, no 61-prime solution has a member of exactly
  k primes for 5 <= k <= 13: `sides/` for k = 5, ..., 10 (k = 6 by hand; k = 9 by its own code `src/k9.rs`),
  `split1150full/` for k = 11 (supersedes `split1150/`, which is kept), `split1249/` for k = 12, `split1348/` for k = 13. Each has a README
  (reduction, files, counts, limits), a `verify.sh` that prints COMPLETE, its validation logs and the DONE summaries of
  its production run; the large production outputs are not shipped (`.gitignore`) and are regenerated by the run
  scripts (k = 12 in about 2 minutes, k = 5..10 in minutes, k = 11 in about 6 core-hours, k = 13 in about 2 + 58
  worker-hours (wall time of the workers; CPU time is lower on a loaded machine); for k = 13 the small per-job outputs are shipped, so `verify.sh` and `verify_two.sh` run without a rerun).

Counts (cores with S(M) > 2 / near cores / left after witnesses below 10^6 / after batch gcd / open after the root
search): 107: 1 / 0 / 0; 109: 4 / 0 / 0; 113: 50 / 0 / 4 / 3 / 3; 127: 3,758 / 0 / 558 / 376 / 293;
131: 8,977 / 1 / 1,382 / 918 / 714; 137: 27,819 / 1 / 4,015 / 2,662 / 2,129; 139: 39,113 / 1 / 6,272 / 4,166 / 3,272;
157: 464,338 / 11 / 74,768 / not run / 61,251; 163: 892,890 / 23 / 153,339 / 102,054 / 79,466;
167: 1,335,106 / 25 / 230,850 / 153,637 / 120,124.

Limits: the cores closed by batch gcd or by the root search are covered by their certificates only (since v1.78.1 the
primality of the large cofactors of the root search is proved by certificates checked without any PARI primality
routine, see below; GP's integer arithmetic is trusted); `mitm_fast` and `wheel_fast` were compared with the reference programs on samples only; the
enumeration and the witnesses below 10^6 are checked through their logs and the agreement of two programs. Branch 163
was read separately after its run (no defect; batch-gcd and root-search certificate checks rerun, BG VERIFIED and RS
VERIFIED). Branch 167 (v1.78.1) passes `verify.sh`, `bg_chk.gp` and `verify_rs.sh`; it has not yet had a separate reading.

## Run data of the branch folders
Each `branch<h>/data.tar.gz` (checksums in `DATA_SHA256SUMS`) holds the raw run data that `verify.sh` reads: the
core lists (`near_cores.txt.sup`, `near_cores.txt`, `cores.txt`), the survivor lists, the root-search chunks and
certificates (`rs/`), the batch-gcd certificates (`bg/`), the wheel and mitm logs (`logs/`) and the cross-check logs.
To re-check a branch: `cd branch<h> && tar -xzf data.tar.gz && ./verify.sh` (branch 157: `./verify_full.sh`).
The binaries are not shipped; build them from the `.rs` sources with `rustc -C opt-level=3 -C target-cpu=native`.

- `branch179/` (v1.78.6): the branch omitting 179, Proposition "The branch omitting 179" and Corollary "every prime up to 179". The programs, scripts, the checks (`VERIFICATION.md`: recount from the raw files, `rs_verify` on all 65 chunks, the law modulo 4 on the 37 families) and the small logs are in the tree; the large raw data (generic core list of 1 GB, certificates, chunk files, about 2 GB) are not, and the runs can be repeated with `qctl.sh`. Computer-assisted, not formalised, one implementation of each full-scale program. `tails/sliver179.gp` recomputes the near-critical cores with u above 6400 and 2 - 1e-8 < S(M) < 2.
- `height1e10/` (v1.78.6): Proposition "A height bound at level 61, second form" (largest prime above 1e10): the two join programs (`hgtA2.rs`, `hgtb2.rs`), their lists of the 873 supports passing (L) (`A10.txt`, `B10.txt`, identical), the exact test (`qexact.gp`, `qexact_1e10.log`), run scripts and logs; checksums in `SHA256SUMS`.

- `branch191/` (v1.78.8): the branch omitting 191, Proposition "The branch omitting 191" and Corollary "every prime up to 191". Programs parameterised by `H.conf` (clone of branch181 with a syndrome join `synj2.rs`, per-family sieve bounds, a shared meet-in-the-middle list with a class modulo 8 `mitm_g2h1.rs`, and a remainder tree), scripts, the checks (`VERIFICATION.md`: recount from the raw files, `rs_verify` on all 95 chunks, the law modulo 4 on the 104 + 113 families, the sliver of 277 cores) and the small logs are in the tree; the large raw data (generic core list of 2.5 GB, certificates, chunk files, tails data; about 9 GB) are not, and the runs can be repeated with `qctl.sh`. Computer-assisted, not formalised, one implementation of each full-scale program. Three defects found by the full-scale run are recorded in `VERIFICATION.md` section 6.
- `branch181/` (v1.78.7): the branch omitting 181, Proposition "The branch omitting 181" and Corollary "every prime up to 181". The programs (parameterised by `H.conf`, reusable for later branches), scripts, the checks (`VERIFICATION.md`: recount from the raw files, `rs_verify` on all 76 chunks, the law modulo 4 on the 51 families, the sliver) and the small logs are in the tree; the large raw data (generic core list of 1.2 GB, certificates, chunk files, tails data; about 4 GB) are not, and the runs can be repeated with `qctl.sh`. Computer-assisted, not formalised, one implementation of each full-scale program. `rs_verify.summary` was regenerated with a corrected parse of the open count (628,586; the first script printed 0).
