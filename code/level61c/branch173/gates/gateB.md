# gateB check (rs_run certificates, branch173) - 2026-12-22
Certificate: [index, core(60 primes), "wit"|"A"|"B", cert, ncand]. M=prod core, F=M', A=F+2M, B=F-2M.
 wit: proven prime p | A (side1) or B (side2) with (M|p)=-1.  A/B: complete prime factorisation of A (or B); all sqrt of M mod it (CRT) -> every y in (0,M] -> no y with both yA+M, yB+M squares; ncand must match.
rs_verify.gp: re-checks isprime (PARI proven), factors multiply back, own Hensel+CRT code (no rs.gp code shared, no factoring), recount of candidates, index/order, open list = rest.
COUNTS (exact, sort-based multiset checks): full input 574824 = cert 114908 + open 459916, no duplicates, cert+open == input as multiset.
generic: wit_deep in 2327599 -> survivors 388445 (s1) = cert 70088 + open 318357; cert+open == s1 multiset, s1 subset of generic_cores, no dup.
 The 1,939,154 wit_deep kills are NOT covered by rs_verify (separate filter, wit_deep.gp).
primecert: not used/generated for branch173 (exists for 157/167 only; branchtools/primecert/verify_rs_cert.sh uses chunk_NNN/cert_NNN layout). Primality here = PARI isprime only, no portable certificate.
full/05: VERIFIED, 94824 cores, 19077 closed (all roots-type), 0 problems; 8m12 wall, 31m user (multi-thread).
Further chunks: see below (appended when done).
== full 00
/private/tmp/claude-501/s/877942808461/scratchpad/runv.sh: line 3: 85033 Terminated: 15          nice -n 19 gp -q -s 600000000 < /private/tmp/claude-501/s/877942808461/scratchpad/v_$g$n.gp

real	5m14.585s
user	21m56.897s
sys	0m52.392s
== full 02
cores 96000  closed 18949 (witness 0, roots 18949)  open 77051  problems 0
VERIFIED

real	7m35.009s
user	31m5.533s
sys	1m16.929s
== generic 00
cores 8318  closed 1563 (witness 0, roots 1563)  open 6755  problems 0
VERIFIED

real	0m40.310s
user	2m35.986s
sys	0m5.966s
== generic 19
cores 10115  closed 1788 (witness 0, roots 1788)  open 8327  problems 0
VERIFIED

real	0m42.826s
user	2m50.035s
sys	0m6.788s
== generic 38
cores 8182  closed 1425 (witness 0, roots 1425)  open 6757  problems 0
VERIFIED

real	0m34.579s
user	2m24.624s
sys	0m5.196s
ALLDONE
== full 00 RERUN
cores 96000  closed 19220 (witness 0, roots 19220)  open 76780  problems 0
VERIFIED
RERUNDONE
