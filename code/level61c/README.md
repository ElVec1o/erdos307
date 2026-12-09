# level61c (v1.77.9)

Programs and logs behind Proposition "The branch omitting 151", Remark "Two-tail supports and the law modulo 4"
and Proposition "A slice of the split 11+50" (Section "Level 61" of the paper). Rust and PARI/GP.

- `branch151/`: the programs of `../level61b` with the branch prime set to 151 (`mitm.rs`, `wheel.rs`, `common.rs`,
  `near151.rs`, `wit_deep.gp`, `chk.gp`), the driver `drive.sh`, the completion check `verify.sh` (prints COMPLETE),
  the 37,594 cores left after witnesses (`wit151_deep_survivors.txt.gz`), the run logs (`logs.tar.gz`: 32 wheel shards,
  98 main and 69 exceptional mitm blocks) and the validation logs (`validation/`).
- `split1150/`: `tail6.rs` (depth-first search with exact leaf certificates; hypotheses in its header), the candidate  check `cand.gp` with `mkcand.sh` and its generator `gen.gp`, the driver `run1150.sh` (6 disjoint shards), the DONE line of every shard
  (`done_lines.txt`), and the result `summary.txt`, `candchk.txt` (SURVIVORS=0). The full leaf dumps (about 94 MB)
  are not included; `run1150.sh` regenerates them in about two core-hours.
- `modfour/`: `e5.gp` lists the 49,961 two-tail families with the number of primes 3 mod 4 in W, modulo 4;
  `families_t4.txt.gz` is its output (18,520 marked DEAD).
