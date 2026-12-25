# branch179/tails: the non-generic parts of h = 179 (prepared and gated on samples 2026-12-24, run in full 2026-12-24/25: see ../STATE.md and ../VERIFICATION.md)

Setting: |U| = 61, every prime below 179 in U, 179 not in U. W = U minus the two free tails {u, y}; W = {p <= 173} u F, |F| = 19.

## Files
- `fam179.gp` -> `families.txt` (13 sets with S(W) > 2), `near.txt` (24 sets with 2 - 1/6400 < S(W) < 2): exact rationals, bound w <= 324 from the 18 smallest primes above 179, forsubset over the 25 primes 181..317 (177,100 subsets). `src/famcount.rs` -> `famcount.out`: independent fixed-point DFS over primes up to 4000, no w-bound lemma. `live.txt`: line numbers of the 8 live S > 2 families.
- `src/usieve179.rs`: the u-sieve of branch173/sieve/usieve.rs for any W read from a file (same kill rule; class 1, 3 or 0 = any).
- `mkband179.gp`: bandscan30 inputs (21/23 split, stride 64), window E = c(S)(1 + 1e-6)/T*, c(S) = 2 r2(S + 2/T*), T* = 6e6; asserts the opposite-side bound 2(r2 + t) + 1/T* < c(1 + 1e-6). PLANT mode for the gate.
- `src/bandscan30.rs`: copy of scratch chain/ch30/bandscan30.rs (sha256 f5055dde5a48b7c4, = GATE.md). `exact179.gp`: exact recheck of dump lines (the test of branch173/band/exact_fn.gp). `mkcores.gp`: cores W u {u}.
- `tails_units.sh`: the units (header lists them). `gate_plants.sh`: the plant gate.

## Merge into the queue (user)
In `../qunits.sh`: append `. tails/tails_units.sh`; in `unit_list` call `tails_unit_list` (before `Cfin`); in `unit_ready`, `unit_run`, `unit_clean`, `unit_class`, `unit_classmax` route names `T*` to the `tails_*` function (e.g. `T*) tails_unit_ready "$1";;` before `*)`). T1C units use the class `mitm` (same slot as generic C: at most one mitm at a time, RSS 1.7 GB measured on 45 cores, NT = 1; NOT measured at 1e5 cores). Band units use class `band`, max 1 (RSS 1.1 GB). The unit list is dynamic (chunks appear after Tsv_*, mitm files after T1Cprep), as with the generic plan files. Tunables: TAILS_CH (cores per chunk, 2000), TAILS_MF (cores per mitm file, 1e5).

## Case split (h = 179 tails part)
Pairs {u, y}, u < y, both prime, not in W u {179}. (a) u <= U1 = 3,000,030: step 1 (T1A/T1B/T1C: wit_deep + rs_run, wheel179 y <= 2e12, mitm173 y > 2e12; y not assumed > u, as S1 of branch173 COVERAGE section 2). (b) U1 < u and 1/u + 1/y >= 2/T*: then u < T* and y <= u T*/(2u - T*) <= 3.0001e11: middle (TM: wheel179 to that bound per chunk). (c) 1/u + 1/y < 2/T*: band scan (TB) plus the sliver below the window top (TE, NOFILTER rescan, as branch173 COVERAGE section 8 (a); the independent mitm (b) of h = 173 is NOT ported). Near-critical sets: u in (6400, 1/(2 - S(W))) (u <= 6400 is in the generic list: CLAIM taken from the queue design). Subcritical: the 99 cores of ../stage0/near179.txt (Tsub; ymax < 2.4e10 checked exactly in the unit).
