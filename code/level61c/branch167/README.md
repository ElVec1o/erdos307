# branch167 (v1.78.1; Proposition prop:l61branches of paper/erdos307.tex)

Branch "every prime < 167 in U, 167 not in U" at |U| = 61.  Pipeline and file roles: `../branchtools/README.md`.
Created by `../branchtools/mk167.sh` (mk163.sh with the changes below; no existing file of branchtools was changed).
Differences from branch163:
- prime table bound 16000 in `mitm.rs`, `mitm_fast.rs` and candidates below 16000 in `nearh.rs` (cores with primes up
  to 12619); `mitm_fast` and `nearh` are rebuilt here and gated (`gate167.sh`, `validation/gate_*.log`: the rebuilt
  binaries reproduce finished blocks of 139 and 163, the plan lines of 157 and 163, and near.log of 163); diffs in `build.log`.
- `early.sh` (= `../branchtools/early167.sh`): batch gcd in parts of 60,000 cores; larger PARI stacks for two checks.
- Scheduling only (same commands, same log files as `lane.sh`): `heavy.sh` ran the main mitm blocks one at a time,
  `light.sh` the wheel groups and the exc38 blocks on the second thread, `xpre.sh` the reference wheel rerun of the
  cross-check early; `xcheck.sh` runs its two reference mitm blocks side by side (original in
  `validation/xcheck.sh.orig_2026_12_11`).  `run_all.sh 167` then found every unit done (`../branchtools/run_all_167.log`).
- Root-search certificates: primality of the 33,513 large primes by explicit certificates, checked by
  `../branchtools/primecert/verify_rs_cert.sh` (`../branchtools/primecert/logs/verify_167.log`: RS CERT VERIFIED, 77 chunks).
  The certificate archive `primecert.tar.gz` (50 MB) is an asset of the GitHub release v1.78.1 (`branch167_primecert.tar.gz`; not in the Zenodo record, which holds the source tree only), not in git;
  SHA-256 in `../branchtools/primecert/PRIMECERT_SHA256SUMS`.
Counts: `../branchtools/summary.sh 167`.  Completion: `tar -xzf data.tar.gz && ./verify.sh` (must print COMPLETE), `./verify_rs.sh`.
