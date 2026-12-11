# branchtools: shared tools for the level-61 branches 107 ... 167 (v1.78.0, v1.78.1; Proposition prop:l61branches of paper/erdos307.tex)

Branch h: "every prime < h is in U, h is not in U", |U| = 61, for h = 107, 109, 113, 127, 131, 137, 139, 157, 163, 167
(149 and 151 are separate propositions: `../../level61b`, `../branch151`). Folders `../branch107` ...
`../branch139` were created by `./mk.sh H`, `../branch163` by `./mk163.sh`, `../branch167` by `./mk167.sh`; `../branch157` was the first branch, set up
by hand (its `README.md`). Each branch folder holds everything needed for that branch; this folder holds the shared
sources and the runner.

Pipeline per branch (the one of `../branch157`, with a batch-gcd step added and the fast tail programs):
1. `nearh H` (= `near157.rs` with h as an argument; for h = 157 it reproduces `near_cores.txt.sup` of branch157 byte
   for byte, and the counts 172,723 / 224,391 of the paper at 149 / 151) and `wit H H ...` (second enumeration): the
   cores with S(M) > 2, counts must agree; the subcritical cores with 2 - 1e-8 < S < 2 (`near_cores.txt`) come from
   `nearh` alone.
2. wheel on the near cores up to their tail bound (wheel_fast and wheel.rs, same lines).
3. `wit_deep.gp`: Jacobi symbol and prime witnesses below 10^6, by two routes (all cores; survivors of `wit`).
4. `bgh.gp`: prime witnesses in (10^6, 10^9] by batch gcd; one certificate [core, sign, w] per killed core, re-checked
   by `bg_chk.gp` (trial-division primality, divisibility, Euler criterion; partition of the input).
5. `rs_run.gp` with `rs.gp` (root search, Lemma lem:l61root; SECS = 0), certificates re-checked by `rs_verify.gp`;
   the open cores are `cores.txt`.
6. `mitm_fast plan` -> `mitm.conf`; then `lane.sh 0|1`: `wheel_fast` (y <= 2e12, 32 groups), `mitm_fast` (y > 2e12).
7. `xcheck.sh`: two mitm blocks and one wheel group redone with the reference programs (`mitm.rs`, `wheel.rs` of
   branch157 with the branch prime changed: see the diff at the end of each `build.log`); lines must be identical.
8. `verify.sh` prints COMPLETE; `verify_rs.sh` prints RS VERIFIED.

Files here: `mk.sh` (branches 107 ... 139), `mk163.sh` (branch 163, see below), `run_all.sh` (runner: one branch at a
time, two lanes, nice 19; `touch STOP` to stop between units; logs `run_all.log`, `run_all_163.log`), `summary.sh`
(counts from the logs), `tpl/` (scripts copied into each branch), `validation/near_h79_103.log` (nearh: no core with
S > 2 - 1e-8 when the least omitted prime is 79 ... 103) and `validation/wit_h74_106.log` (wit: no core with S > 2
there), `early_all.log` (stages 1-6 of 107 ... 139). `mk167.sh` (v1.78.1) creates `../branch167` with prime tables to 16000 in `mitm.rs`, `mitm_fast.rs`, `nearh.rs` and
`early167.sh` as its `early.sh` (batch gcd in parts of 60,000 cores); log `run_all_167.log`.

v1.78.1 also adds: `primecert/` (primality certificates of the root search and their independent checker
`pc_lib.gp` + `rs_verify_cert.gp`, run by `verify_rs_cert.sh`; see `../README.md`), and two faster variants that
were NOT used for any result: `bgh_rt.gp` (remainder tree; same CERT/OPEN as `bgh.gp` on 30,000 cores of 167) and
`mitm_fast_shard.rs` (`MITM_SHARD`, `MITM_BAND`; shard sums equal two logged blocks of 157); their gate logs are in
`validation/walltime_2026_12_11/`.

Binaries. `mitm_fast` here is the binary of `../branch157` (prime table to 3000; gated there on block main 46) and is
the one used in the branches 107 ... 139. `wheel_fast`, `nearh`, `wit` are built here from `wheel_fast.rs` +
`common157.rs`, `nearh.rs`, `wit.rs`. Branch 163 has cores with primes up to 4421 (open cores up to 4397), so
`mk163.sh` raises the prime table of `mitm.rs` and `mitm_fast.rs` from 3000 to 6000 (four lines each) and rebuilds
both in `../branch163`; the rebuilt `mitm_fast` reproduced block 42 of branch 139 and the plan line of branch 157
(`../branch163/validation/gate_mitm_fast.log`; those use primes below 3000 only). The reference `mitm` of the 163
cross-checks is the 6000 build as well.

2026-12-11: line 1 of `rs.gp` and of `mitm_fast.rs` (here and in every branch folder 107 ... 163) was edited for
release; no code changed. New sha256: rs.gp a478698efb35ae24c428fec44edb4517c284a474062a3c3b63f04f4023c082b3,
mitm_fast.rs 2d6044f631c9be685574812c7905d3d267f5996e357de3fe16894d9bc528ba7c (branch163's 6000 version:
0dec25017eb507a3d6bb6addc6d636fa9b2edb4e85483f6f25d0cef4e53970d4); the binaries are unchanged. Each branch
`build.log` records the old and new values.
