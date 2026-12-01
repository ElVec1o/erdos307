# Part of level 61 by forced completion (paper: prop:level61cores)

The reduction (fix the core, constrain d' by the forced primes, at most one large prime, recover the two largest primes
from the rest) is due in its main lines to I. O. Bado; the enumeration over families is the author's.

    rustc -O -o level61_family level61_family.rs
    ./level61_family 61 10 3000000000 > f1.log     # family F_1, about 52 min on one core
    ./level61_family 47 15 3000000000 > f2.log     # family F_2, about 3.5 min
    ./check_candidates.sh f1.log f1.checked        # exact PARI/GP check of every flagged set
    ./check_candidates.sh f2.log f2.checked
    grep '^RUN' f1.log | sed 's/RUN d=\([0-9]*\) omega=\([0-9]*\) k=\([0-9]*\) d.=[0-9]* cutoff=\([0-9]*\).*/\1 \2 \4/' > decided.txt
    gp -q worst_constants.gp                        # worst-case constants over the enumerated cores
    gp -q recount.gp                                # independent recount for d = 858, 1722, 770

Each `RUN` line of a log is one enumerated core; each `CAND` line is a flagged set. The run ends with the filter totals and the
number of cores not decided (0 for both families). Logs are not tracked (they are tens of megabytes and are reproduced by the
commands above).
