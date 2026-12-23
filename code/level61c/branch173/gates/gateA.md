# gate A (check seat, 2026-12-22)
Independent enumeration (Rust, 2^100 fixed point, error window 128 units, 0 ambiguous cases; recursion over the free primes > 173 by increasing index with reciprocal-sum pruning; source in the session scratchpad c/e.rs).
1. PASSED: B=400 949,989; B=800 2,239,906; B=6400 2,327,599. The B=6400 list equals generic/generic_cores.txt as a SET (sorted free parts: 0 differences, no duplicate lines; every line has the same 39 primes < 173 and 21 free primes). Exact GP check S>2 on 20000 sampled lines: 0 bad.
2. PASSED: 59-sets with S>2 (20 free primes > 173, pool <= 6400): exactly 3: primes 179..281 (W1), 281->283 (W2), 277->283 (W3).
3. PASSED with DISCREPANCY: all 71 listed cores valid (exact S in (2-1e-8,2), 21 free primes). Full count with pool to 3e6 is 77: six more subcritical cores have a prime > 6400 (CANDB): tails 293,58057 / 293,58061 / 293,58067 / 293,58073 / 283,35797 / 283,18059 (after the common 19 free primes of the 59-prefixes with delta 1.7e-5 and 2.8e-5). None occurs in nc/cores_nc.txt.
Note: sha256 prefix of generic_cores.txt here = 59ef5a9fd10a9e6c, not 6353245049c50b18 (different hash or input).
