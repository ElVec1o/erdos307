# cfbound: the computation in Proposition prop:l61cf (c)

Two tails u, v on opposite sides of a 61-prime solution with W = U \ {u, v}, S(W) > 2: the paper shows
max(u,v) <= 12.67 W/Delta_0, Delta_0 = sqrt(S(W)^2 - 4). The computer part is a scan of continued fractions: for each
family W and each root r of Y^2 - S(W) Y + 1, every convergent p/q of r with q <= sqrt(W) is listed; those with q | W,
q > 1 and p = q' are tested as splits h = q, g = W/q by the linear system of (b).

Files (run from this folder, `gp -q e4.gp`, `gp -q e4b.gp`; PARI/GP 2.19):
- `fam_alive.txt`: the 31,441 families (the 20 primes of W above 167, one vector per line; W also contains the 39
  primes up to 167) marked `alive` in `../modfour/families_t4.txt.gz`, in the same order. Check:
  `gzcat ../modfour/families_t4.txt.gz | awk -F' \\| ' '$2=="alive"{print $4}' | cmp - fam_alive.txt` (no output;
  18,520 lines of that file are marked DEAD, 31,441 alive).
- `e4.gp`, `e4.log`: floating-point continued fractions at 320 digits. Part CF1 is the computation of the paper:
  276,375 convergents with q | W, 1,087 with q > 1 and p = q', no integral split; the log also prints the range of
  13.5 W/Delta_0 over the families (10^115.10 ... 10^118.21; with the constant 12.67 of the paper this is
  10^115.08 ... 10^118.19). Part CF2 (individual tails, 3 families x 300 tails) is exploratory and is not used in
  the paper. A planted convergent is found as a control.
- `e4b.gp`, `e4b.log`: an independent recheck of CF1 with the exact integer continued-fraction expansion of the
  quadratic irrationals (F +- sqrt(F^2 - 4 W^2))/(2W); no floating point. Same three counts: 276,375 / 1,087 / 0.
