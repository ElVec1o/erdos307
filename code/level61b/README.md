# Level 61: height bound and the branch omitting 149 (paper, Section "Level 61: a height bound, and the branch that omits 149")

Rust (`rustc -C opt-level=3 -C target-cpu=native`) and PARI/GP. No floating-point decision anywhere (mass is `floor(2^100/p)` or `floor(2^62/p)` with certified slack).

| File | Role |
|---|---|
| `l61v3.rs` | census of level-61 supports, and the bounded search `search X shard nshards` (Proposition l61height); GF(2) syndrome + hash join. Header lists the modes. |
| `validate.gp` | independent exact-rational recount of the supports at X = 313, 331 (compare with `l61v3 naive/search`). |
| `survivor_check.gp` | the one support passing (L) at all 60 odd primes, and why it fails the squares. |
| `wit.rs`, `wit_check.gp`, `wit_deep.gp` | Jacobi and prime/cofactor witnesses on the one-tail branches (h = 139 ... 167); `wit_deep.gp` factors below 10^6. |
| `wit149_deep_survivors.txt.gz` | the 27,151 cores of the branch "149 not in U" with no witness (gunzip to use as `cores.txt`). |
| `wheel.rs`, `wchk.gp` | tails y <= 2e12 for those cores (CRT wheel on the class mod 8 and (L)). Logs: `logs/wheel_2e12.part*.log`. |
| `mitm.rs`, `common.rs`, `chk.gp` | tails y > 2e12: windows for x = sigma(Z), exact conditions, shared half-sums. `mitm win/plan/run/test/vt`. `chk.gp` recomputes all windows in GP. |
| `near.rs` | the five subcritical cores with 2 - 1e-8 < S < 2. |
| `drive_149.sh` | driver used for the large run: one block per process, one thread, nice 19. |
| `logs/` | `mitm_main_done.txt` (98 blocks), `mitm_exc_done.txt` (71), 1e8 search logs, wheel logs. |

Run of Proposition l61n149: `./drive_149.sh` with `cores.txt` in the same folder, about 6 hours on one thread.

Notes on logs. In `logs/search_1e8_s*of2.log` the DONE field `full=1` (shard 1) is the single support passing (L) at all 60 odd primes; `supports` is a different counter and is 0. `logs/wheel_2e12.part1.log` is the first, interrupted run (groups 0-5, 5,099 cores); `part2` resumes with skip 6 and ends with the DONE line (22,052 cores). `logs/near149_cores.txt`, `near_ymax.log`, `wheel_near_1e9.log`: the five cores with 2 - 1e-8 < S < 2 (tail bound at most 9.02e8) and the wheel to 1e9 on them.
