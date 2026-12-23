# branch173 (v1.78.5; Proposition prop:l61n173 of paper/erdos307.tex)

Branch "every prime below 173 in U, 173 not in U" at |U| = 61: no solution (computer-assisted, not formalised).
This is the first branch with two primes not bounded by mass: three 59-sets W of mass above 2 exist (W1, W2, W3).
W1 dies by the law modulo 4 (prop:onemodfour); W2 and W3 force both free tails to be 3 mod 4 and are closed by a sieve
on the smaller tail up to T* = 3e7 (step 1) and a scan of all splits of W for both tails above T* (band scan).
Pipeline, notation and the case table: `COVERAGE.md` (read it first); closure statement and caveats: `CLOSURE_DRAFT.md`;
proof text: `final/h173_paper_section.tex` (as inserted in the paper, with unprefixed labels); running log: `STATE.md`.

## Data
Large data files are in `data.tar.gz` (26 MB; SHA-256 in `../DATA_SHA256SUMS`), not in the tree:
`tar -xzf data.tar.gz` extracts, in place: `generic/generic_cores_sorted.txt.gz` (the 2,327,599 cores with S(M) > 2 and
all primes <= 6400, sorted; md5 of the decompressed list 3ddb7e5e6d8d4e8a689abdfa2742443b), `full/all_cores.txt`
(574,824 cores W u {u}), `sieve/surv_W{2,3}_T1e8.txt` (u-sieve survivors to 1e8), `band/out2/` (the 128 band-scan result
files), `final/wit2/` (second route for the witness kills), `nc/cores_nc.txt`, `gap/gap{1_core,2_cores}.txt`,
`sub/subcritical_71.txt`.
Not shipped (regenerable, hours of CPU): the complete generic and full chunk files, the raw root-search certificates
(`rs/`), the stage-C files and the 73 MB sample of killed cores. Compiled programs are not in git: rebuild with `rustc -O`.

## Completion check
`tar -xzf data.tar.gz && ./verify.sh` must print COMPLETE. It re-reads logs and result files and recounts the numbers
(generic list: md5 and 2,327,599 lines; stage B/C logs: survivors 0, FULL 0; 574,824 cores and 459,916 open; sieve
survivors 891,884 / 891,421; second routes: 1,939,154 witness kills confirmed, u-sieve identical, 77 subcritical cores,
generic counts; nc 1,641, gap 398 cores; band scan 128 of 128 jobs, 479,159 dumps rechecked exactly in GP: 449,375
opposite, 15,560 same side A, 14,224 same side B, 0 hits; 45 chunks of root-search certificates VERIFIED). It does NOT
re-run the wheel, the meet-in-the-middle, the band scan or the sieves.

## Programs
- `nearh173_count.rs` (core enumeration, B = 400..6400), `final/subcrit.rs` (independent enumeration), `sub/`.
- `wit_deep.gp`, `final/wit2.rs` (witnesses below 1e6, two routes); `bgh.gp`, `bg_chk.gp` (batch gcd, not used for the
  full run); `rs.gp`, `rs_run.gp`, `rs_verify.gp` (root search with exact local roots, and its checker).
- `wheel173.rs` (tails y <= 2e12), `mitm173.rs` (meet-in-the-middle, y above 2e12; one prime of the core may exceed the
  tables), `wheel_fast.rs`, `wheel173_t.rs` (variants used for nc/gap).
- `sieve/usieve.rs`, `final/usieve2.rs` (u-sieve, two implementations).
- `band/bandscan8.rs` (production band scan; earlier versions bandscan4..7, 14, 20 and their gates are kept),
  `band/edge1/` (the sliver below the scan window: rescan with filters off, and an independent meet-in-the-middle),
  `band/window_derivation.md` (window and constants), `band/exact_*.gp` (exact recheck of the dumps).
- `gates/` (gates A-E: bookkeeping of lists, rs_verify on all chunks, loop mapping, three-way comparison of programs).
- Scripts: `run_*.sh`, `guard_rss.sh` (6 GB RSS guard).

## What is checked, and what is not
See paper, Proposition prop:l61n173 and its list of limits (a)-(g): the wheel, the meet-in-the-middle and the band
scan each have one implementation at full scale (compared with earlier programs and planted solutions on samples);
primality in the root search rests on PARI `isprime` (no explicit certificates, unlike branches 127..167); the
floating-point screen of the band scan is calibrated and bounded to first order; the proof has had one independent
reading. The case table has been checked by an independent reader (no hole) and every count re-derived by a second route
where one is listed in `COVERAGE.md` section 10.
