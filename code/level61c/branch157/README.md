# branch157 (v1.78.0; Proposition prop:l61branches of paper/erdos307.tex)

Branch "every prime <= 151 in U, 157 not in U" at |U| = 61: the pipeline of `../branch151` (Proposition "The branch
omitting 151") with the branch prime changed, plus a root-search step between the witnesses and the wheel.

Stages and counts (151 in brackets):
1. `near157.rs`: 464,338 cores with S(M) > 2 [224,391], all certified, none ambiguous, largest prime 2161; every
   59-set of the branch has mass < 2 - 1/2172 (exactly 2 - 1/2171.29...); 11 cores with 2 - 1e-8 < S < 2, tails y < 3.433e9
   (`validation/near157.log`, `near_cores.txt`). `validation/wit.rs` (second enumeration) gives 464,338 too.
2. Near cores: `wheel run near_cores.txt 3.5e9`: 166,480 candidates pass the primes up to 43, none passes all
   (`validation/wheel_near_3.5e9.log`).
3. Witnesses (`wit_deep.gp`, LIM = 10^6, on all 464,338 cores): Jacobi 282,775, prime factor < 10^6 106,795;
   74,768 remain [37,594] (`wit157_deep_survivors.txt.gz`; same list from the 112,071 survivors of `wit.rs`).
4. Root search (`rs.gp`, `rs_run.gp`, SECS = 0 in `rs.conf`): 13,517 cores closed for every tail (A fully factored:
   6,955; B: 6,562; 1,997,325 candidate tails, no double square), 61,251 left open = `cores.txt`.
   Certificates `rs/cert_*.txt`, re-checked by `verify_rs.sh` (`rs_verify.gp`): RS VERIFIED.
5. `wheel.rs` to y <= 2e12 on the 61,251 open cores, then `mitm.rs` beyond (passes in `mitm.conf`: 61,239 cores
   with the first 39 primes of SEQ, 11 with 38, 1 with 37).  Driver `drive.sh`, completion check `verify.sh`.

Root search. For a core M: s^2 = yA + M, t^2 = yB + M, y < M, so s (resp. t) is a square root of M modulo A
(resp. B). With SECS = 0 the step is deterministic: trial division below 10^6 and the cofactor accepted only if it is
a proven prime (isprime); then all roots are listed and each candidate y is tested for the second square. Any failure
leaves the core open. SECS > 0 adds a factorint call limited to SECS seconds (not used here: at about 0.7 s per core
for wheel + mitm, timed factoring costs more than it saves; it remains useful as an independent certificate).

Controls: `validation/rs_test.gp` (brute force, planted double squares, small and at real size),
`validation/rs_on_151_survivors.log` (the 37,594 survivors of branch 151: 6,933 closed, no double square, all
certificates verified; consistent with the wheel/mitm result there), `validation/mitm_test.log` (join against brute
force on 2^30 subsets), `validation/chk.log` (conditions, windows of all 61,251 cores and wheel candidates against GP).

Difference from `../branch151/mitm.rs` other than the branch prime: the table of primes in `gt()` goes to 3000
instead of 1400 (cores of this branch have primes up to 1979; the old bound stopped the program with an index panic).
