# FAQ — Part of level 61 by forced completion (`prop:level61cores`)

**Does this solve Erdős #307?** No. The existence question is open.

**Does it close level 61, or raise the bound to 62?** No. It excludes solutions whose core lies in two explicit families. All
other cores remain.

**What is the core?** At level 61, name the sides so that the largest prime q of ab divides a, and write a = qd. The core is d.

**Why these two families?** They are the families that were run: all small cores, bounded by the largest prime and the number of
prime factors. They are not chosen by any theoretical property, and the number of remaining cores grows quickly with the bounds.

**Why is d = 1 not mentioned in the statement?** It is impossible: then a = q and b = 1, and b' = 0.

**Is the proof formalised in Lean?** No. Lemmas and computation are not formalised.

**How do you know the search misses nothing?** The pruning rules are valid inequalities, and every comparison is loosened by more
than the rounding error. A direct recount in PARI/GP agrees for three cores, for sets with largest prime at most 311. That recount
does not cover the whole search.

**How can a fractional-part test be rigorous?** For a true solution, 1/(t − σ(R)) differs from the integer r by r·δ/(1+δ) with a
very small δ; for values up to 10^9 the fixed-point error is below 10^-10. The test flags anything within 10^-6 of an integer,
and everything above 10^9, and every flagged set is then checked in exact integer arithmetic.

**Why is there no positive control on a real solution?** No solution of #307 is known.

**Can I reproduce it?** `code/level61/README.md` gives the commands. The larger family takes about 52 minutes on one core, the
smaller about 3.5 minutes.

**Who is owed what?** The reduction (fix the core, constrain d' by the forced primes, at most one large prime, recover the two
largest primes from the rest) is due in its main lines to I. O. Bado; the primes up to 73 being forced by mass was already in the
paper. The enumeration over families of cores is the author's.

**How does this relate to other recent work?** See Remark `rem:independent2026`. Y. Qiao has published a Lean development of the
bound 61, which we have read and searched but not compiled. J. A. Royce and D. Phillips state that an all-odd solution needs at
least 1414 primes; we recomputed the linear system behind this. Royce states that at level 61 every prime up to 139 is used; we
reproduced this up to 109. The proposition here uses none of these.

**How was AI used?** See the acknowledgments of the paper: an AI system (Claude, Anthropic) assisted; the research directions and
prompts came from the author, who is responsible for the contents.

**Can the largest prime r of e be one of the forced primes at most 73?** No: e has at least 45 primes in these families, more
than there are primes up to 73.

**How large can the cutoff C get?** The program accepts a core only if C is at most 2.9·10^6; a core needing more would be listed
as undecided, and none is. So every m is below 3·10^6, which is why δ < 1/m holds with a very large margin.

**What happens if more than 5000 sets are flagged for one core?** Only 5000 would be stored. The flagged totals in the logs equal
the number of flagged lines that were checked exactly, so nothing was dropped in the runs reported here.
