# h = 173: closure statement (DRAFT, 2026-12-23, not released)

Status: draft for the user's review. All open items closed 2026-12-23; needs a final clean read and the user's go.
## Statement (proposed)

Proposition (h = 173, computer-assisted). There is no solution U of sigma(P)sigma(Q) = 1 with |U| = 61 whose smallest
prime not in U is 173. Together with the branches h <= 167 (v1.78.x), no 61-prime solution has h <= 173.

Not claimed: anything for h >= 179 (22 branches, 31,441 two-tail families, see cost estimate); a formal (Lean)
proof; independence of the computation from PARI's isprime and from the Rust programs listed below.

## Proof structure (COVERAGE.md has the full case table)

U contains the 39 primes <= 167 and not 173; the other 22 primes of U are >= 179. Let M be the 59 smallest-prime part.
1. Rows with S(M) <= 2 - 1e-8: height bound, y < 1e8 (generic list + step 1).
2. Subcritical cores (71, plus the GAP 1 core u = 18059): wheel173 to 2.4e10 (GAP 1 to 2e8); the 6 extra cores of the
   independent count die by prop:onemodfour (5) or are GAP 1.
3. Generic cores: 2,327,599 cores (B = 6400). Counted twice with different code (gateA; close1 recount, fixed-point
   2^110 DFS: byte-identical list, md5 3ddb7e5e6d8d4e8a689abdfa2742443b of the SORTED list). Closed by the wheel/mitm/root-search pipeline.
4. Three 59-sets with S > 2 (W1, W2, W3): W1 has no completion (prop:onemodfour); W2, W3 force u, y = 3 mod 4.
   min(u,y) <= T* = 3e7: step 1 (574,824 cores; u-sieve + witness kills + rs_run, re-verified by rs_verify on all 45
   chunks, 963,269 cores, 0 problems). u, y > T*: band scan (window eps < 2.0206/T*, 128 jobs, 479,159 dump lines all
   re-checked exactly in GP, 0 hits).
5. Near-critical sets (1/d = 10664, 18057): nc/ 1,641 cores, wheel to 2e12 and mitm y > 2e12 over all 100 blocks, FULL 0.
   Gap set (1/d = 6732.006): gap/ 398 cores, wheel to 2e12 (cores 398, survivors 0, rerun 2026-12-23) and mitm all 99
   blocks, FULL 0. GAP 1 core: wheel to 2e8, survivors 0 (rerun 2026-12-23).
6. Mass lemma: any W with S > 2 - 1/6400 has max prime <= 305 (re-computed 2026-12-23: 1/w > 0.0032739, w < 305.44).
7. Ten truncated loops of the count at B = 6400 = three infinite families (W1, W2, W3) + seven finite subcritical sets.
   Containment re-checked 2026-12-23 (independent Rust + GP): required cores with u > 6400 after the mod-4 law
   (233 + 624 for nc, 18 for gap) are all in nc/ and gap/; all low-u cores of nc/ and gap/ lie in the generic list.
   Coverage depends on prop:onemodfour.

## Checks that back it (all 2026-12-22/23, logs in STATE.md)

| Check | Result |
|---|---|
| band scan 128/128, exact GP re-check of every dump | 0 hits |
| rs_verify, 45/45 chunks | VERIFIED, 0 problems |
| witness-kill sample | 8,086 / 8,086 |
| u-sieve at scale | 3,000 sampled kills confirmed, 800 survivors clean |
| independent reader of COVERAGE.md | no hole |
| generic recount | identical list |
| nc/gap containment and result files | all blocks FULL 0, no missing core |

## Caveats to state in the release

- Computer-assisted, not formalised. Primality of the big numbers rests on PARI isprime.
- Witness kills are sample-checked (8,086 of 1,939,154), not re-run in full; the rest rests on wit_deep + rs_verify.
- Single implementations: wheel173 / mitm173 / bandscan8 each have one code path (cross-gated against earlier
  versions and plants); the generic count has two.
- Window derivation: band/window_derivation.md (PROVED); band-edge sliver closed by rescan + independent mitm (band/edge1, MEASURED).
- Band scan 20-25 are speed-ups for later branches and play no role here (bandscan8 was used; reviewed).

## Release plan (needs the user's go)

Version v1.78.5 (computational paper + README row + DATA_SHA256SUMS + certificate archives for branch173), author
ElVec1o, no attribution lines. Standing authorisation covers verified results but pushing 307 is to be confirmed.

## Added after the final read (2026-12-23)
- First branch with infinite two-tail families (three 59-sets with S > 2); the h <= 167 text "no two-tail 59-set occurs" does not apply and cor:l61n167 / "branches above 167 are not treated" must be updated.
- Strengthened 2026-12-23 night to the h <= 167 standard on the two weakest points: all 1,939,154 witness kills and the u-sieve have a second independent route with exact agreement (COVERAGE section 10); float screen rigorously bounded. Remaining: single implementations of wheel173, mitm173, bandscan8 (cross-gated on samples and plants); PARI primality (127-167 had explicit certificates); no branch173 README/verify script yet; filters and window in a paper-section draft (final/h173_paper_section.tex), not yet in the paper.
- Release note text proposed by the reader is in scratchpad final173/ (use after str1).
