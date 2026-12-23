# gate D (check seat, 2026-12-22)
Samples in the scratchpad (cores with 167 and without 173 drawn at random from the named files). BRANCH_H=173, 1 core, nice 19.
- (1) wheel173 check, L=2e8: g300 (generic/open_all) 300/300, f100 (full/all_cores, all 100 have a prime >3000, max 29079931) 100/100,
  sub71 71/71: sieve = direct (sets, sums, p1/p2/surv counters) in every case. Mismatches 0. Candidates compared: 259760 + 86285 + 61265.
- (2) wheel173 plant, 300 per file at L=3e9 and L=1e10 (a third of the plants within 2^31 of L; at 1e10 most exceed 2^32):
  all six runs found 300/300, other survivors 0, invalid survivors 0. f100 runs use cores with a prime >3000.
- (3) mitm173 ct KL=39 NRAND=20: g200 OK (240000 residue comparisons), w200 OK (200 cores with a big prime, 240000 comparisons).
  run KL=39, blocks 3 and 12, NPLANT=20: mitm173 on g200 and w200 found 20/20 planted, FULL 0; mitm173 vs ../branch167/mitm_fast on g200:
  BLOCK lines (timing removed) identical for blocks 3 and 12. (w200 not run on the 167 binary.)
- (4) sha256 generic/generic_cores.txt = 59ef5a9fd10a9e6c... and full/all_cores.txt = eca951ad86ce746f... : DO NOT match the expected
  6353245049c50b18 / fa737ea7282a96d6 (files modified today 12:56 / 11:58, so possibly regenerated). open_all.txt subset of generic_cores.txt:
  318357 of 318357 lines found, 0 invented.
