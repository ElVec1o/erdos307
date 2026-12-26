# branch181/tails: the non-generic parts of branch H (H.conf; prepared and gated at h = 181, NOT run at full scale)

Setting: |U| = 61, every prime below h in U, h not in U.  W = U minus the two free tails {u, y}; W = {p < h} u F, |F| = 59 - pi(h-1) (18 at h = 181).
Everything that was h = 179 in branch179/tails is now read from H.conf (hconf.sh, derive.gp): primes below h, |F|, first u (next prime above h), CANDB, KL.

## Files
- `fam.gp` -> `families.txt` (59-sets with S(W) > 2), `near.txt` (2 - 1/6400 < S(W) < 2): exact rationals, bound w <= wmax from the KF-1 smallest primes above h, **pruned DFS** (the forsubset of branch179 is C(n, KF) and not feasible from h = 191).  `src/famcount.rs`: independent fixed-point DFS over primes up to 4000, no w-bound lemma.  Tprep requires: the two counts agree set by set, and stage0 `TRUNC` (truncated loops of nearh_count at CANDB) = #families + #near (agrees at h = 181 .. 233; see README).
- `live.txt`: line numbers of the S > 2 families whose class mod 4 is not DEAD (law mod 4, lem:l61mod4tails), written by Tprep.  `verify_mod4.gp`: independent recomputation of the class (0 mismatches at h = 181).
- `src/usieve.rs`: u-sieve (class 1, 3 or 0 = any), W read from a file, h from BRANCH_H (asserts W contains every prime below h, not h).
- `mkband.gp`, `src/bandscan30.rs`, `exact.gp`: band scan inputs / scanner / exact recheck (21/23 split of the 59 primes of W, stride 64, window E = c(S)(1 + 1e-6)/T*, T* = 6e6).  `mkplant.gp`, `gate_*.sh`, `cmp_dumps.gp`: the gates.  `mkcores.gp`: cores W u {u}.
- `tails_units.sh`: the units (header lists them).  Tunables: TAILS_CH (cores per chunk, 2000), TAILS_MF (cores per mitm file, 1e5), TAILS_NB (band offsets per unit, 16).
