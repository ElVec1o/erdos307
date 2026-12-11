# branch163 (v1.78.0; Proposition prop:l61branches of paper/erdos307.tex)

Branch "every prime < 163 in U, 163 not in U" at |U| = 61.  Pipeline and file roles: `../branchtools/README.md`.
Created by `../branchtools/mk163.sh` (a copy of mk.sh for H = 163; nothing else in branchtools was changed).
Differences from the branches 107-139:
- prime table bound 3000 -> 6000 in `mitm.rs` and `mitm_fast.rs` (cores with primes up to 4421); `mitm_fast` is
  rebuilt here and gated again (`validation/gate_mitm_fast.log`); see `build.log` for the diffs.
- `early.sh`: stages 3 and 4 in chunks / two halves (PARI stack); the summed lines are written by awk (comment there).
Counts: `../branchtools/summary.sh 163`.  Completion: `./verify.sh` (must print COMPLETE), `./verify_rs.sh`.
Stages 1-6: `./early.sh`; tails: `../branchtools/run_all.sh 163`.
