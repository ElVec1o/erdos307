\\ derive.gp : prints shell assignments derived from H (environment) -- the only place where 'primes below h' etc. are computed.
\\ Usage (hconf.sh): gp -q derive.gp   with H and CORE_N in the environment.
H = eval(getenv("H")); N = eval(getenv("CORE_N")); B = eval(getenv("CANDB"));
if(!isprime(H), error("H is not prime"));
if(N != 60, error("CORE_N must be 60 here (|U| = 61); use ../common/m62 for larger"));
nsm = primepi(H - 1);                 \\ primes below h: all in U
if(nsm < 41, error("H < 181: KL = 41 needs the 41 primes below h; use the branch179 folder"));
k = N - nsm;                          \\ free primes of a core (besides the primes below h)
if(k < 1, error(Str("H = ", H, ": no free prime in a core (K = ", k, " <= 0): degenerate branch, treat by hand")));
print("PREV=", precprime(H - 1)); print("NSM=", nsm); print("K=", k); print("KF=", 59 - nsm);
print("HNEXT=", nextprime(H + 1)); print("KL=41");
print("NBIG=", #select(p -> p > H, primes([2, B])));
quit;
