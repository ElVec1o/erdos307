# Formal coverage of `paper/erdos307.tex`

**137 of 197** labelled results are named by a Lean file in `Erdos307/` (*named*, not necessarily fully proved: an anchor can cover the whole statement, one component, or a statement conditional on explicit hypotheses; see `private/anchor_audit_2026-10.md`) (140 files, **0 `sorry`**).

Fully formalised (strict): 85 of 197 (paper correction round 9, v1.78.2, 2026-12-12: 81 plus 4, `cor:growthscale`, `prop:coprimesieve`, `cor:splitexact`, `prop:split`, whose printed statements were corrected to the forms Lean proves (`KCycle.growthscale_gen`, `growthscale_even`: `n(c_L g)` with `c_L = L/⌈L/2⌉`, `n(2g)` for even `L`; `CoprimeSieve.coprimesieve_full`, `beta_mod`: `B` of pairwise coprime integers `≥ 2`; `SplitExactFull.splitexact_iff`, `splitexact_local`, `splitexact_div`, `splitexact_parity`: `D ∣ N` ⇔ identity under `∂(β) = qα`; `SplitRung.split_full`, `sectorbarrier_witnesses`: "attained by the mass relaxation") and re-read against those signatures; `prop:kuniform` (already full) lost its superfluous hypothesis `a_i ≠ a_{i+1}`; named 137 unchanged, partial rows 56 - 4 = 52, 137 - 52 = 85. Earlier: lean_work9, 2026-12-12: 75 plus 6: `prop:kuniform`, `prop:growth`, `prop:rungcount`, `cor:splitbalance` completed from partial (`KCycle.kuniform_full`, `KCycle.growth_full`, `SplitRung.rungcount_full` with `third_rung`, `tn_gt_iff`, `SplitBalance.splitbalance_full`), `cor:sweepperiod` and `prop:twoparam` newly named and full (`KCycle.sweepperiod`, `KCycle.twoparam`); `cor:growthscale` newly named and partial (printed statement false for odd `L`); named 134 + 3 = 137, partial rows 59 - 4 + 1 = 56, 137 - 56 = 81. Every piece proved but still partial because the printed statement is false or does not follow as printed: `prop:split` ("the last is attained"), `cor:splitexact` (the converse "`D ∣ N` ⇒ identity" needs `∂(β) = qα`), `prop:coprimesieve` (false when `1 ∈ B`), `cor:growthscale` (false for odd `L`); see `private/ROOM/lean_work9_2026_12_12/log.md`. Earlier: paper correction round 6, v1.78.2, 2026-12-12: 73 plus 2, `cor:cost` and `prop:tailbound`, whose printed statements were corrected to the forms Lean proves (`WindowCost.cost_full`; `TailBoundFull.tailbound_full`, `tail_root_strictAnti`, `tail_tD`, `tail59`) and re-read against those signatures; partial rows 61 - 2 = 59, 134 - 59 = 75. `cor:threethirteen` stays partial (corrected to `B` a set of primes; the `#313` reformulation is not stated in Lean) and `thm:lyapfalse` stays partial (corrected to `σ(n_0') = 31/30 + 1/C`; `C` not in the kernel); `prop:lvl60factor` ("at most `2^ω`") and `cor:secondbarrier` ("squarefree" made explicit) stay full. Earlier: lean_work8, 2026-12-12: 67 plus 6: `cor:lyapbarrier`, `cor:coprime60`, `prop:barthreshold`, `prop:coladder` completed from partial, `prop:sectorbarrier` and `cor:secondbarrier` newly named and full; named 132 + 2 = 134, partial rows 65 - 4 = 61, 134 - 61 = 73. Also made genuinely full, already counted: `prop:window`, `thm:halflyap`, `prop:lvl60factor`. Proved in corrected form, still partial because the printed statement is false or does not follow: `cor:cost`, `cor:threethirteen`, `prop:tailbound`; see `private/ROOM/lean_work8_2026_12_12/log.md`. Earlier: paper correction v1.78.2, 2026-12-12: 63 below plus 4, see the next sentence; lean_work7, 2026-12-12: 53 after the calibration below, plus 10 labels completed in Lean as the paper states them: `cor:ua`, `prop:band`, `prop:twoside`, `cor:qr`, `cor:maxbound`, `cor:emptytest`, `prop:infzero`, `thm:structure`, `lem:symbolfact`, `prop:liveslot`; files `EmptyTestSharp`, `MassLevels`, `SolutionCorollaries`, `InfZeroPrimes`, `StructureRho`, `SymbolLive`. Five more were brought to a proved corrected form: `prop:levelstructure`, `prop:massladder`, `prop:divrelax`, `thm:rhobarrier`, whose printed statements (up to v1.78.1) were false or did not follow, and `prop:splitdisc` (empirical counts, stays partial). The paper was corrected in v1.78.2 to print the four statements as Lean proves them (`private/RETRACTIONS.md`, 2026-12-12), and each corrected statement was re-read against the Lean signatures (`MassLevels.levelstructure`, `levelstructure_strict`; `MassLevels.massladder`, `massladder59`, `massladder_hyp`; `EmptyTestSharp.divrelax_sharp`; `StructureRho.rhobarrier_sharp`, `rho_lt_one_of_small`), so the four are now counted full: 63 + 4 = 67. Caveat: the 18 counted labels of the earlier 2026-12-12 files were not re-read by the calibration, so 63 is the count under the audited verdicts, not a second reading of those 18.) Calibration 2026-12-12 (`private/ROOM/audit_lean_strict_2026_12_12/report.md`, a second strict reading of 61 labels against the real Lean signatures): four labels counted full by the lean_work6 table were wrongly promoted and are now listed below as partial (`cor:emptytest`, `prop:divrelax`, `prop:infzero`, `prop:splitdisc`), and the three undecided labels (`prop:tailkill`, `prop:lyapuniversal`, `prop:plusthin`) are partial; the 18 counted labels of the 2026-12-12 files were not re-read in that calibration, hence the range. This is the named count minus the 52 labels listed (56 before the round-9 paper correction, 59 before lean_work9, 61 before the round-6 paper correction, 65 before lean_work8) in the section "Partial or conditional" below (a label is listed there when only a part of its statement is proved, when it is proved from a named hypothesis that is not proved in Lean, or when the statement is not stated in Lean at all although its label is quoted). Re-audit 2026-12-12 (lean_work6): every label anchored only in files older than 2026-12-12 (106 labels) was read against the paper statement under the strict rule (one reading by a checking seat, spot checks by the coordinator; verdicts in `private/ROOM/lean_work6_2026_12_12/`); 36 were full, 67 partial, conditional or not stated, 3 undecided (listed, not counted). The files added on 2026-12-12 follow the fidelity audit of that date. This round completes three of the 67: `thm:barrier` and `prop:close59` with the paper's constants (`BarrierSharp.lean`) and `cor:kdetermined` (`KDetermined.lean`). Hence 36 + 3 + 18 (of the 26 labels of the 2026-12-12 files) = 57 before the calibration, and 57 − 4 = 53 after it (the four demoted labels were among the 36).

Recount 2026-12-12 (method of `code/check_consistency.sh`: theorem/proposition/lemma/corollary labels of `paper/erdos307.tex` that appear in backquotes in a file of `Erdos307/`): v1.78.1 had 109 of 177; v1.78.2 adds the labels `lem:l61local`, `prop:l61sides`, `cor:l61sizes` and newly names `lem:l61local`, `prop:l61sides` (`L61Sides.lean`) and `cor:l61n167` (`L61Assembly.lean`; at v1.78.1 it named the retired `cor:l61n163`); `cor:l61sizes` is not named. Hence 109 + 3 = 112 of 180 (a count of 113 would double-count: `cor:l61n167` was not among the 109). Recount 2026-12-12 (later, same method): + `prop:giant` (`Giant.lean`, `GiantTable.lean`), `prop:four` (`Four.lean`, `FourTable.lean`), `prop:subset` and `prop:twoside` (`SubsetForm.lean`) = 116 of 180. Not counted (label deliberately not back-quoted, only a part is proved): prop:umass (the identity only, `SubsetForm.lean`) and prop:parityfloor (the parity statement only, `ParityFloor.lean`). `L61RootBounds.lean` completes `lem:l61root` (the bounds on `s` and `t`) and derives the hypothesis of `prop:l61cf` (a) from a solution; both labels were already counted. Recount 2026-12-12 (lean_work4, same method): + `prop:transport`, `prop:mod72` (`Transport.lean`), `prop:divisor` (`DivisorTrick.lean`), `prop:parityfloor` (completed in `ParityFloor.lean`: parity, the floors 9, 27, 66, 144, 16 by a kernel table check, and 10, 28 for odd Giuga/primary pseudoperfect numbers), `prop:umass` (completed in `SubsetForm.lean`), `prop:delta`, `prop:plusinf`, `prop:oddthr` (`Delta.lean`), `prop:compositea` (`CompositeA.lean`) = 125 of 180. Parts not formalised are listed in each file header (literature remarks, the OEIS check of `prop:mod72`). `L61Eight.lean` / `L61EightSearch.lean` prove the window of the case `k = 8` of `prop:l61sides` (`eight_window`); that case now rests on `cor:l61n167` and the named hypothesis `EightResidual` only (`prop:l61sides` was already counted, for `k = 6`). Recount 2026-12-12 (lean_work5, same method): + `prop:family` (`Family.lean`), `prop:massbound` (`MassBound.lean`), `prop:gap` (`Gap.lean`), `prop:multiplier`, `prop:coladder`, `prop:halfplane` (`CoLadder.lean`), `cor:count59` (`Count59.lean`, `Count59Run.lean`) = 132 of 180. `L61SideLemmas.lean` (steps (F1), (F2) with the bounds `z ≥ Z_k`, (F3), and the residue step of case (I) of `prop:l61sides`) and `L61CF.lean` (`prop:l61cf` (c) reduced to the named hypothesis `CFNoConvergent`) add no label. Recount 2026-12-12 (lean_work6, same method): no new label (132 of 180). New files: `L61PrimesRun.lean`, `L61ZMax.lean`, `L61SideCases.lean`, `L61FiveRun.lean`, `L61Five.lean` (all `prop:l61sides`, see the table), `BarrierSharp.lean` (`thm:barrier`, `prop:close59` with the paper's constants), `KDetermined.lean` (`cor:kdetermined` without the confinement hypothesis).
v1.78.8 adds the labels `prop:l61n191`, `cor:l61n191`, `prop:l61fam191`, `lem:l61u1`, `lem:l61window` and `lem:l61mod8`, none named by a Lean file (computer-assisted, not formalised): 137 of 197 named, 85 of 197 fully formalised.

v1.78.7 adds the labels `prop:l61n181` and `cor:l61n181`, neither named by a Lean file (computer-assisted, not formalised): 137 of 191 named, 85 of 191 fully formalised.

v1.78.6 adds the labels `prop:l61n179`, `cor:l61n179` and `prop:l61height1e10`, none named by a Lean file (computer-assisted, not formalised): 137 of 189 named, 85 of 189 fully formalised. Lean drafts compiled standalone are not part of the library and are not counted.

v1.78.5 adds the labels `prop:l61n173`, `lem:l61mass173`, `lem:l61mod4tails` and `cor:l61n173`, none named by a Lean file (computer-assisted, not formalised): 137 of 186 named, 85 of 186 fully formalised. `cor:l61n167` is unchanged and keeps its Lean name.


`lake env lean Check.lean` probes **964 declarations across 139 of the 140 modules** (all but `KillData`, generated data with no
theorems, imported only by the `native_decide` tier); run 2026-12-12 (lean_work9, on a file that then probed two declarations twice: 966 outputs, 964 distinct, all on `propext`, `Classical.choice`, `Quot.sound` or fewer: 817 all three (distinct), 98 propext and Quot.sound, 24 propext, 25 none; 5.4 GB, lean called directly without lake), output kept privately. Everything is on the
three standard axioms or fewer, with no exceptions. `dfs_run`, the pruned-search execution that
closes level 60, was the last site off that footing; it and the `erdos307_sixty` that consumes it are
now kernel-`decide`, as is the numeral bridge behind `card_ge_59` and `erdos307_barrier_closed`.

## Partial or conditional (named, not counted as fully formalised)

Wording to use for each (from the audit of 2026-12-12 and this file's verdicts):

| label | what Lean proves |
|---|---|
| `prop:l61sides` | k = 6 in full (`l61_no_side_six`); k = 5: case (I) proved (`sidePartI_five`, a kernel check of 1015 sets with proved bounds on `z`), so k = 5 rests on `cor:l61n167` and the named computations `SidePartII 5`, `SidePartIII 5` (`l61_no_side_five_of`); k = 7, 9, 10, 12: reduced to `cor:l61n167` and `SidePartI/II/III k` (`l61_no_side_{seven,nine,ten,twelve}_of`; the case split, (F1)-(F3), the window and the first-order kill are proved); k = 11: reduced to `SideElevenPartI/II/III` (no `cor:l61n167`); k = 8: `cor:l61n167` and `EightResidual`; k = 13: not formalised (computer-assisted, `code/level61c/split1348/`) |
| `cor:l61n167` | the assembly, conditional on `prop:l61height` and the twelve branch statements (hypotheses, not proved in Lean) |
| `prop:l61cf` | (a) and (b); (c) is reduced in Lean to the named computational statement `CFNoConvergent` (`l61cf_c_of`); the computation itself is not formalised |
| `lem:l61local` | (a); (b) the divisibility and the kill criterion; (c) at \|U\| = 61 |
| `prop:gap` | the algebraic statements (lines, gcd, converse and equivalence, parity, the Leibniz cross identity); the identification with Giuga / primary pseudoperfect / mu-Sondow numbers, the cited 10^2519 bound and the tabulation for d ≤ 50 are not formalised |
| `prop:halfplane` | the mass identity, the protected half-plane, the chain equation and its four listed solutions; the census over ab ≤ 10⁷ and the OEIS remark are not formalised |
| `cor:level61bound` | conditional: `level61_bound` takes the level-60 emptiness as a hypothesis |
| `prop:level60closed` | conditional: `erdos307_sixtyone_of_level60` / `erdos307_sixtyone_of_sectors` from `PairSectorEmpty`, `TailSectorEmpty` (and, in the `native_decide` tier, `StageAList`), which are not proved |
| `prop:pairclosed` | the reduction (`pair_necessary`, `pair_squares`, `pair_tail_bound`); the emptiness is the hypothesis `PairSectorEmpty` |
| `prop:sector42` | `sector42_conclusion` assumes `w ≠ 64` and `64 ≤ w`; the enumeration is not in Lean |
| `prop:nogain` | `nogain` assumes `10^113.2 ≤ N`; the minimisation is not in Lean |
| `prop:noplace` | `no_place_descent` given the classification of places (a hypothesis) |
| `prop:nopoly` | the polynomial inputs (positive reciprocals, vanishing remainders) are hypotheses |
| `cor:a9rate` | an elementary shadow only (`sieve_balance` and related); no analytic bound stated |
| `thm:a9` | an elementary shadow only; the analytic statement is not formalised |
| `prop:condrate` | an elementary shadow only; the rate is not formalised |
| `lem:charcancel` | the algebraic identities only; the character-sum bound is not formalised |
| `lem:charcancelunif` | the algebraic identities only; the uniform bound is not formalised |
| `lem:swdirect` | an elementary shadow only (`deriv_ne_two_mul`, `quadratic_inv`) |
| `lem:deficit` | the algebraic core (`sigmaP`, `ramanujan`, `detector`); the two counting bounds are not formalised |
| `cor:ff307` | not stated (no theorem on unit-weighted sums over monic irreducibles) |
| `cor:level61height` | not stated (the `10^567` bound is absent; `SameSide.lean` proves the same-side lemmas) |
| `cor:threethirteen` | printed statement up to v1.78.1 FALSE (composite members of `B`: `threethirteen_counter`; unconditional infinitude without the restriction: `relax_one_infinite`); corrected in v1.78.2 to `B` a set of primes with `β ≥ 3`, which is `threethirteen_primes` (the iff and `β - 1` coprime to every member); not in Lean: the consequence "#313 is equivalent to infinitely many such solutions with `B` prime" (the passage between prime sets `B` and squarefree `β`) |
| `prop:fieldoptimal` | only `half_add_half` |
| `prop:immunedecide` | not stated (anchor in a comment; the Tonelli-Shanks / 34-family computation is not in Lean) |
| `prop:kdev` | not stated (anchor in a header; no kappa-calculus) |
| `prop:nearmiss` | the `StratumM30` / `StratumGeneral` lemmas; the computational statement is not |
| `prop:strata` | not stated (anchor in a comment) |
| `cor:halfsharp` | the generic `criterion_fails_of_pos`; the value `σ(n0 n0') = 2.03924` and "every `c > 2.03925`" are not |
| `prop:effapprox` | a three-rung witness and `ladder_step`, `ladder_quadratic`; the `ε^{-1/2}` size claim is not |
| `prop:frontier` | `cost_of_ratio` only; the `R(X)` bound is not |
| `prop:kcycles` | `sum_ge_card_of_prod_eq_one` only; `m_3 = 361139` and the support bounds are not |
| `prop:ladder` | parts (1)-(4); (1) now with the finiteness bound `k ≤ 0`, `|k| < min(b/a, σ(b))` (`SolutionCorollaries.ladder_finite`, prime-set model); missing: `σ(b) ≤ log log b + O(1)` (Mertens, not in Mathlib) and (5) (Bado's uniqueness, cited) |
| `prop:localcomplete` | regime (iii) not fully formal (file header) |
| `prop:noconj` | the mod-`π` mechanism (`dvd_sum_erase_iff`); the twisted-cycle statement is not |
| `prop:pairlocal` | in part (the paper says so; Weil's count and regime (iii) are cited) |
| `prop:plus` | the identity of (i); the counts, (ii), (iii) are empirical or computational |
| `prop:portfixed` | `port_fixed_value` assumes the recurrence; `gcd = 1` and the `Δ_c(qB)` identity are not |
| `prop:ppnsectors` | `terminal_prime_general`; the enumeration table is not |
| `prop:pyth` | one direction (file header); "0 of 103,596" is computational |
| `prop:slot` | `slot_layers`; (a), (b) are statistical / tower claims |
| `prop:splitsieve` | `split_fst`, `split_snd_gen`, `no_cycle_of_no_split`; the expected-count statements are not |
| `prop:twosided` | only `ppn_gap` |
| `thm:ff` | the abstract `ff_no_cycle` over a degree map; `deg f' ≤ deg f − 1` in `F_q[t]` is not proved |
| `thm:lyapfalse` | `lyapunov_criterion_false` at the level of `σ`-values; `n_0`, its 141-digit cofactor `C` and `n = 30` are not (the printed `σ(n_0') = 31/30` exactly was corrected in v1.78.2 to `31/30 + 1/C`) |
| `thm:noinvariant` | the sign-branch pieces and the congruential mechanism; not the full statement |
| `thm:pairavg` | `pairavg_bound`, a combinatorial skeleton with `hdiag` assumed (`eq_of_cross` supplies it); the `D^{2+o(1)}` bound is not |
| `thm:parity` | `parity_law`, `not_both_even`, `omega_even_of_even_derivative`; "1412 odd primes", `10^2519` and "`|P|, |Q|` odd" are not |
| `prop:tailkill` | partial (calibration 12-12): the canonical Jacobi instance for `A_59` is not stated |
| `prop:lyapuniversal` | partial (calibration 12-12): (2) ⇔ (3); the direction (1) ⇒ (2) is absent |
| `prop:plusthin` | partial (calibration 12-12): the Dirichlet-sum steps; the final bound `O(√X (log X)²)` is absent |
| `prop:splitdisc` | formal part proved (`EmptyTestSharp`): the identity, the equivalence with `a, b = (s ± d)/2` (`splitdisc_forward`, `splitdisc_backward`), the minus-factor obstruction and "no squarefree `N < 2·10⁵` has `N' − 2N` a square" (`splitdisc_minus_obstruction`, `splitdisc_minus_no_small`), the characteristic-2 degeneration (`splitdisc_char_two`); not formalised: the empirical counts `103,596` and `114` |

Also from the audit (counted as fully formalised, with these caveats): `cor:kdetermined`: `kdetermined_full` models the pair by prime sets, assumes `A` nonempty (`a > 1`) and states the mass as `σ(A) + σ(B)` (equal to `σ(ab)` for coprime `a, b`); the prose consequences (equivalence of the single-integer test, the mass range at levels 59/60) are not formalised; `thm:barrier`: over prime sets with `S(P) S(Q) = 1`, the passage from `n'' = n` is `thm:bridge`; `prop:giant` / `prop:four`: Lean proves the stated bounds with delta = 1e-8 in place of 1e-12 (same conclusions); `prop:mod72`: the congruence; the OEIS verification is data; `prop:divisor`: the algebra; the restriction to positive divisors / complete enumeration is the paper's recipe, not proved.

## What the category column is, and is not

The category is a **heuristic** applied to the surrounding prose; the `Paper:` anchor in each Lean
file is the guarantee. The v1.4.6 edition of this file mis-filed `lem:symbolfact`, a two-line
algebraic identity, as COMPUTATIONAL, because its block reports an exhaustive check alongside the
proof. It also reported 48 of 104 while the true total is 106: the extractor required a `[title]`
bracket, so untitled results such as `thm:ff` were invisible. Both are fixed, and both were found by
external audit rather than by this file, which is the honest record.

## Trust boundary: none beyond the logic

Every declaration in the development depends only on `propext`, `Classical.choice` and
`Quot.sound`. There is no `native_decide` site and no `ofReduceBool` anywhere in the main library (the separate second tier, described below, uses `native_decide`).

The last one was `dfs_run`, the pruned search of `prop:close59`. `dfs` compares rationals and the
kernel cannot reduce a `Rat` comparison at all -- `Nat.gcd` is well-founded recursion, not a GMP
primitive -- so `decide` did not merely run slowly on it, it failed to evaluate. Removed by three
changes: scale by `Mscale`, the 327-digit product of the 138 primes in play, which clears the
denominators EXACTLY so the scaled search branches identically and `dfs_sound` is reused unchanged;
replace `Nat.sqrt` on a 130-digit number by an eleven-modulus residue certificate
(`NonSquare.lean`); and carry the product and cofactor sum down the recursion instead of rebuilding
them at each of the 49,961 leaves. The kernel runs the search in about a minute.

## Formalisation debt (Rule 5): five analytic atoms

Rule 5 requires every atom sitting at PROVED to carry either an active formalisation or a recorded
blocker, and forbids "not yet attempted". **The four algebraic atoms are all discharged**, and three
of the four fell because the blocker had been mis-stated rather than because the mathematics was
hard. **Five analytic atoms are blocked**, and are recorded in the table below: the minus--layer
density statements, their rate, and the estimates they rest on. They are the first atoms here whose
blocker is a genuine absence in Mathlib rather than a mis-stated one. **A7 is discharged**: its regime (2)
cited Hasse-Weil for a point count, but the statement needs only *existence* of one point, and
counting the pairs directly gives a double character sum whose inner sums are the two complete
evaluations proved for A3. `pairlocal_inner_sum` and `pairlocal_count_pos`
(`lean/Erdos307/PairLocalCount.lean`) carry it, positive from `l >= 17` against the `l >= 107` in
play. 0 `sorry`, standard axioms.
**A8 is discharged.** It was carried as a deliberate refusal, on the ground that certifying the
minimisation behind `113.2` would need `native_decide`. That was the wrong direction: the conclusion
drawn is that the *gain* over the barrier is under one order, which is an UPPER bound on a minimum,
and an upper bound on a minimum needs a witness, not a search. `nogain_witness`
(`lean/Erdos307/NoGainWitness.lean`) exhibits `S` and `T` and checks
`((prod S)^2 sigma(S))^2 < 10^227` in exact integer arithmetic: the bound at that `S` is `113.5`,
so the gain is under `0.6` of one order. 0 `sorry`, standard axioms, no `native_decide`.
**A3 is discharged**: its two complete character sums are now proved rather than cited, as
`Erdos307.sum_quadraticChar_affine` and `sum_quadraticChar_quadratic`, over any finite field of odd
characteristic (`lean/Erdos307/CompleteSums.lean`, 0 `sorry`, standard axioms), and checked against
direct evaluation for all odd primes up to 59 (33,008,952 quadruples, 0 violations).
**A6 is discharged**: the CRT root bound that was its only missing lemma is now
`Erdos307.rootSet_card_le_two_pow_omega`, composed with `two_pow_omega_le_tau` as
`rootSet_card_le_tau` (`lean/Erdos307/RootCount.lean`, 0 `sorry`, standard axioms). What is left of
A6 is the instantiation of an abstract reduction to this layer, not a lemma: "plus-hit" is not
defined in Lean, and the paper says so.

They were not the same kind of debt. A7 was described here as a cited external input needing
Hasse-Weil; that was mis-stated too, and counting the pairs directly gives a double character sum
instead. A3 was in that category and is no longer: the character sums
turned out to be elementary once written in the right form, which is a reminder that "Mathlib does
not carry it" is not the same as "it is hard". A8's refusal was likewise mis-framed --- the claim
that needed proving was the easy direction all along.

| atom | formalised | blocked on | what unblocks it |
|---|---|---|---|
| `lem:charcancelunif` ⭐ | no | Halasz's theorem, Siegel--Walfisz, Siegel's theorem, and the zero--free region -- none in Mathlib | a formal analytic number theory library at the level of `L`--function zero--free regions; genuinely a research contribution, not an oversight here. Re-checked against mathlib `c5ea003` (2026-09-02): `LSeries/PrimesInAP` gives Dirichlet qualitatively and `NumberTheory/Chebyshev` some upstreamed pieces, but there is no prime number theorem, no zero--free region, no Siegel--Walfisz, and no Halász or pretentious theory anywhere in mathlib. The blockers stand unchanged |
| `lem:deficit` ⭐ | algebraic layer only (`Deficit.lean`, 10 declarations: the algebraic core, enumerated in its docstring) | the same four analytic inputs | as above; the two star together or not at all |
| `prop:condrate` / `thm:a9` ⭐ | no | the two lemmas above | as above |
| `lem:swdirect` ⭐ | no | Siegel--Walfisz (hence Siegel), and Hal\'asz downstream | as above; it needs strictly *fewer* analytic inputs than `lem:charcancelunif` --- no zero--free region, no `L`--function bound, no exceptional--zero split --- but Siegel--Walfisz alone is already far outside Mathlib |
| `cor:a9rate` ⭐ | no | `lem:swdirect` plus the sieve | as above |
| `prop:sector42` ⭐ | partly (`Sector42.lean`, 6 declarations: the forced-prime identity and its converse, the sign condition, the case-split inequality, the parity step, and the conclusion with the two finite computations as explicit hypotheses) | a certificate of `3.7e10` leaves has no Lean-checkable form; `native_decide` on the enumerator would need the search itself inside Lean | a verified checker for the pruned enumeration, on the pattern of `dfs_run` at level 60, but four orders of magnitude larger; not attempted |

Six atoms are starred, and honestly so. All six now have their non-analytic core formalised; what remains under each is analysis or a certificate too large to check, never algebra:
`Deficit.lean` carries the algebraic **core** of `lem:deficit` --- ten declarations covering the
additivity of `σ_p` that makes the detector multiplicative, the orthogonality that supplies the main
term, the Ramanujan sum with its reindexing and normalisation giving the principal Fourier
coefficient `-1/(p-1)`, the Gauss-sum identity, the generic sum-splitting behind the CRT step, and
Cauchy--Schwarz. That last is where `√r · log L = o(L)`, and hence the range `r ≤ L²/(log L)^{2+ε}`
of both uniform lemmas, comes from.

It is **not** the whole algebraic layer, and this paragraph has now claimed that it was three times.
Still unformalised and still not analytic: the detection identity in the form the proof uses, the
term-by-term bookkeeping, `|τ(χ)| = √p` and the coefficient value it gives, the CRT step proper, the
three-case bound on `|c_{ψ₀}|`, Parseval, and the closing size comparison. The star therefore covers
more than the four analytic inputs, and the file's own docstring enumerates exactly what. `lem:charcancelunif` is the first result in this project
whose proof rests on deep analytic inputs. The lesson recorded above -- that "Mathlib does not carry
it" is not the same as "it is hard" -- was tested here and, this once, does not apply: Halasz and
Siegel are not elementary in disguise.

A6 moved furthest this release: its divisor sums, their logarithmic form, and the range count are
all formal; the CRT root bound, then the single remaining lemma, has since been discharged (above). A7 moved in the previous
release, to Weil alone -- and then past it. Six atoms are starred (see the table above); five are analytic, not algebraic, and stand or fall together; the sixth is a finite enumeration too large to certify. Every one of the six now carries a machine-checked non-analytic core, so the star measures exactly the missing analysis and nothing else.

## Standing debt, and what has been carved off it

The policy on the star is that an atom keeps it until it is `VERIFIED` outright, but the debt is not
one undifferentiated block, and the part of each proof that is *not* the missing analysis is being
formalised as it is identified. What is machine-checked so far, per starred atom:

| atom | formalised core | what is left |
|---|---|---|
| `lem:swdirect` ⭐ | `SWDirect.lean` (4 declarations): the *Removing ε* diagonalisation — the exchange `(1-1/2j)(1-G)L - C ≥ (1-G)L - L/j` as an equivalence, its sufficient condition `L ≥ 2jC`, and the passage to `o(L)`. This is the whole of the proof that is not the analytic estimate. | Siegel–Walfisz itself |
| `lem:deficit` ⭐ | `Deficit.lean` (10 declarations): the multiplicativity, orthogonality and Gauss-sum core | the four analytic inputs |
| `prop:ppnsectors`, at-60 sweep ⭐ | `SectorGeneral.lean` (4 declarations): the forced-prime identity `ℓ(dR − d'R') = d'R + d²` for arbitrary `d`, its converse, and the sign condition; the `d = 42` case is recovered as a specialisation | the enumerations themselves: `16,234` sectors, each a pruned search over `59`-prime supports with an exact-integer divisibility test, largest `41,654` sets. As with `prop:sector42`, `native_decide` would need the search inside Lean; a verified checker on the `dfs_run` pattern is the only route and is not attempted |
| `prop:sector42` ⭐ | `Sector42.lean` (6 declarations): the forced-prime identity and its converse, the sign condition, the case split, the parity step | the `3.7 × 10¹⁰`-leaf enumeration |
| `lem:charcancelunif` ⭐ | `CharCancel.lean` (6 declarations): the constant analysis. `√r/φ(r) = ∏ √p/(p-1)`; the factor `u ↦ u/(u²-1)` is antitone and below `1`, so only `ω(r) = 1` and `ω(r) = 2` need bounding; `√7/6 < 1/2` and `√15/8 < 1/2` settle them, and `√5/4 > 2/5`, `√3/2 > 1/2` show `r = 3, 5` are genuinely excluded. This is where the hypothesis `r ≥ 7` and the constant `1 - √15/8 = 0.515…` come from. | Halász and the zero-free region |
| `prop:phasecount` | When the sector enumeration is complete: at most `J-1` primes beyond the truncation |
| `prop:oddsector` | `OddSector.lean` (3 declarations): a sum of `k` odd integers has the parity of `k`, so the cofactor sum of an odd squarefree `d` has the parity of `ω(d)`, and `ω(d)` even gives `2 ∣ d'` | VERIFIED, nothing outstanding |
| `prop:twosided`, `prop:lyapshape` (the two exclusion results) | `Exclusions.lean` (4 declarations): the Lyapunov increments telescope and cannot both be negative for any `G`; the primary pseudoperfect gap is `1/n` and falls below any constant | VERIFIED, nothing outstanding |
| `prop:condrate` / `thm:a9` ⭐ | `CondRate.lean` (3 declarations): the detector steps. That `a_m = m' - 2m` never vanishes on squarefree `m > 1` (it would force `m ∣ m'` against `gcd(m',m) = 1`); that a nonzero square has Legendre symbol `1` at every prime not dividing it; and the resulting lower bound `∑_p (a ∣ p) ≥ \|P\| - #{p ∣ a}` that the second moment is built on. | the two analytic lemmas above |
| `cor:a9rate` ⭐ | `SieveBalance.lean` (3 declarations): that `P = (log N)^{1/4}(log log N)^{1/2}` is the exact balance point of the diagonal and character terms, and is optimal — so the exponent `1/4` is the true optimum of this sieve, not an artefact. | `lem:swdirect` plus Halász |

Separately, one step that was never starred because it was never an atom — the soundness of the
reciprocity certificate, carried in prose through `prop:close59` and the whole level-60 campaign —
is now `Certificate.lean` (4 declarations). It is the deduction the campaign and the pair-sector
computation both consume: a prime `ℓ ∣ A` with `(D∣ℓ) = -1` empties the family for every `q`.
Formalising it turned up nothing wrong, but it was the largest unformalised load-bearing step in the
computational half of the paper. The recurring error was
treating "Mathlib does not carry the named theorem" as evidence that the step needs that theorem;
in three of four cases the step did not.

## The "algebraic gap is zero" claim is retired

This file asserted, in three consecutive releases, that no unformalised result is purely algebraic.
It was wrong every time, and each time the counterexample was found by external audit rather than
here:

| release | counterexample | why the classifier missed it |
|---|---|---|
| v1.4.6 | `thm:ff` | the extractor required a `[title]` bracket, so untitled results were invisible |
| v1.4.7 | `lem:symbolfact` | keyed on prose; the block reports an exhaustive check alongside an algebraic proof |
| v1.4.8 | `cor:coprime60` | same cause: a least-prime-factor reduction filed as COMPUTATIONAL |

Three failures of the same claim from three different causes is a sign the method is unfit, not that
the instances were unlucky. **The claim is withdrawn.** What replaces it: the category column below
is *indicative only*, derived from keywords in surrounding prose, and the `Paper:` anchor in each
Lean file is the sole guarantee of coverage. Anyone auditing this repository should read the
uncovered list and judge each entry directly rather than trusting the bucket it landed in.

All three counterexamples are now formalised (`FunctionField.lean`, `NormalForm.symbolfact`);
`Coprime60.lean` supplies only the two inequalities used by `cor:coprime60`, not the slack computation.

## How to re-run this audit

```bash
python3 - <<'EOF'
import re, glob
tex = open('paper/erdos307.tex').read()
pat = re.compile(r'\\\\begin\\{(theorem|proposition|lemma|corollary)\\}(?:\\[((?:[^\\[\\]]|\\[[^\\]]*\\])*)\\])?\\s*\\\\label\\{([a-z:0-9]+)\\}')
labels = {m[2] for m in pat.findall(tex)}
lean = set()
for f in glob.glob('lean/Erdos307/*.lean'):
    lean |= set(re.findall(r'`([a-z]+:[a-z0-9]+)`', open(f).read()))
print(len(labels & lean), 'of', len(labels), 'covered')
print('uncovered:', sorted(labels - lean))
EOF
```

## COMPUTATIONAL (47)

The result *is* a number a program produces.

| label | statement |
|---|---|
| `cor:diagonals` | Diagonal stratification: the cost of the last lattice step |
| `cor:gos` | Nonemptiness families for the mu--Sondow conjecture |
| `prop:anticorr` | The barrier is statistically complete |
| `prop:bde` | Bilinear breeder form |
| `prop:coladder` | The co--ladder and the arithmetic Riccati equation |
| `prop:compositea` | The composite mechanism: |P|=2 is one line and one primality |
| `prop:divisor` | Divisor trick |
| `prop:ffsunit` | Inverting one place destroys the function--field obstruction |
| `prop:genus` | A principal--genus necessary condition, and a cascade on solutions |
| `prop:geometry` | Geometry of the solution set |
| `prop:groupoid` | The peeling groupoid |
| `prop:halfplane` | The deviation half--plane |
| `prop:immunedecide` | Immune level-60 families are decided in polynomial time, and are empty |
| `prop:lvl60factor` | Level 60 is decided by factoring: x < A_S forces x to be a square root of D_S mod A_S |
| `prop:lineanatomy` | Line anatomy: pinning, coupling, caps |
| `prop:massbound` | Mass--defect bound on the second prime |
| `prop:mod72` | A difference--36 congruence modulo 72 |
| `prop:multiplier` | Gaussian multiplier form of the ladder |
| `prop:novanish` | No vanishing derivatives, no transport, and the price of exactness |
| `prop:oddsector` | Odd sectors keep the prime 2 only when omega(d) is odd |
| `prop:oddthr` | Even--gap plus lines are empty below 3.23times10^9 |
| `prop:pairform` | Pair form; the one--equation relaxation |
| `prop:plusinf` | Infinitely many gaps carry a nonempty plus line |
| `prop:ppnsectors` | The primary pseudoperfect sectors: the forced-prime identity in general |
| `prop:sector42` | The d=42 sector at 64 primes |
| `prop:sectorbarrier` | What the split costs on the mass condition |
| `prop:giant` | A member with few primes |
| `prop:three` | Three primes force 209 |
| `prop:four` | Four primes force 66 |
| `lem:l61nec` | Necessary conditions at level 61: mass, the two squares, Legendre, primes up to 73 |
| `prop:l61height` | No 61-prime solution has largest prime at most 10^8 (computer-assisted) |
| `prop:l61n149` | No 61-prime solution contains every prime up to 139 and omits 149 (computer-assisted) |
| `prop:l61n151` | No 61-prime solution contains every prime up to 149 and omits 151 (computer-assisted) |
| `lem:l61root` | Root search: the tail of a core is a square root of M modulo F+2M and modulo F-2M |
| `prop:l61branches` | No 61-prime solution has least omitted prime 107, 109, 113, 127, 131, 137, 139, 157, 163 or 167 (computer-assisted) |
| `cor:l61n167` | Every 61-prime solution contains every prime up to 167 (computer-assisted; formerly `cor:l61n163`, up to 163) |
| `prop:l61cf` | Two identities; two tails on opposite sides satisfy max(u,v) <= 12.67 W/Delta_0 (computer-assisted) |
| `prop:l61split1150` | A slice of the split 11+50 has no solution (computer-assisted; superseded by `prop:l61sides`, case k = 11) |
| `lem:l61local` | The local law: q D(P) - N(P) = q^2 N(Q \ q); the kill when q divides N(A); parity puts 2 on the odd member |
| `prop:l61sides` | No 61-prime solution has a member of exactly k primes, 5 <= k <= 13 (k = 6 by hand; the rest computer-assisted) |
| `cor:l61sizes` | At level 61 each member has between 14 and 47 primes (computer-assisted) |
| `prop:onemodfour` | A law modulo 4 |
| `prop:sectors` | Sector decomposition of level 60 |
| `prop:slotstrat` | Slot stratification of the divisibility set |
| `prop:sunit` | S--unit rigidity of twisted cycles |
| `prop:transport` | Divisor transport |
| `thm:existence` | Existence of twisted derivative two--cycles |

## ANALYTIC (19)

Needs analytic machinery Mathlib does not carry.

| label | statement |
|---|---|
| `cor:secondbarrier` | A second, independent derivation of the barrier |
| `lem:charcancel` | Cancellation in the character sums |
| `lem:localsq` | Local densities at p^2 |
| `lem:reversal` | Reversal |
| `prop:bilinear` | Kernel norm |
| `prop:circular` | The route is circular |
| `prop:density` | The abundance density is a theorem |
| `prop:divset` | The divisibility set: slope one is dense, slope two is not |
| `prop:f1` | The heuristic constant is the barrier's own probability |
| `prop:lines` | The determined slot: all derivative lines are thin, uniformly |
| `prop:multiplicityfail` | Multiplicity cannot help |
| `prop:nearmiss` | The near-miss spectrum, and why the heuristic cannot be calibrated |
| `prop:nolocal` | No single--modulus congruence obstruction |
| `prop:pluszero` | The plus--layer has density zero |
| `prop:routeclosed` | The decomposition destroys the cancellation |
| `prop:subset` | Subset form |
| `prop:survivors` | Average rarity of form--barrier survivors |
| `thm:condpower` | Conditional power saving, and the crux exactly |
| `thm:masstwo` | The residual difficulty sits entirely at the mass-two wall |

## CONDITIONAL (3)

Stated conditionally in the paper.

| label | statement |
|---|---|
| `prop:family` | An explicit Pythagorean family, and why it stops at rung -1 |
| `prop:giuga` | The sub--barrier ghosts are pronic Giuga numbers |
| `prop:lyapworks` | A decreasing delta_lambda would settle #307 negatively |

## CITED (3)

Someone else's theorem, used as an input.

| label | statement |
|---|---|
| `prop:delta` | The delta--recursion and the genealogy of the classical lines |
| `prop:gap` | Gap stratification: #307 as adjacency of mu--Sondow lines |
| `prop:parityfloor` | Parity floor for odd line members |



## Where the four analytic inputs actually stand (checked 2026-09-02)

Not in Mathlib: `Mathlib.NumberTheory.LSeries.PrimesInAP` gives Dirichlet's theorem qualitatively and
`Mathlib.NumberTheory.Chebyshev` gives partial Chebyshev bounds; there is no prime number theorem, no
zero-free region, and no pretentious theory.

Not in `PrimeNumberTheoremAnd` either, which is the frontier project for analytic number theory in
Lean. A direct search of its source returns **zero** occurrences of `Siegel`, `Walfisz`, `Halasz`,
`Halász` or `pretentious`. It does carry zero-free-region work, but for the Riemann zeta function
(`ZetaBounds.lean`, `HoffsteinLockhart.lean`), not the uniform statement for Dirichlet `L`-functions
that Siegel–Walfisz needs, and its `StrongPNT.lean` still carries `sorry`s.

So none of the five analytic stars can be closed by importing existing work: the inputs do not exist
in formalised form anywhere. Carving each proof down to precisely these four named theorems, which
is what the table above records, is the furthest the debt can be reduced without formalising
analytic number theory that has not been formalised by anyone.

## prop:splitsieve (split sieve for single-tail families)

`Erdos307.SplitSieve` -- VERIFIED, 0 sorry, axioms [propext, Classical.choice, Quot.sound].

- `dprod_split`: `dprod T * dprod (S \ T) = dprod S` for `T ⊆ S`.
- `split_fst`: Leibniz half, `dprod (S \ T) = q * csum T + dprod T`.
- `split_snd`: the sieve, `dprod T ∣ csum (S \ T)`.
- `split_criterion`: the `q`-free criterion `dprod T ^ 2 + csum T * csum (S \ T) = dprod S`.
- `no_cycle_of_no_split`: contrapositive, the form `code/split_sieve.rs` computes.
- `csum_odd_card`: parity law, `csum X` and `|X|` agree mod 2 for `X` all odd; gives `2 in T -> |T| odd`.
- `split_snd_of_criterion`: (ii) is implied by (i) -- the sieve is the mod-alpha shadow of the criterion.
- `split_criterion_gen`, `split_snd_gen`: arbitrary tail multiplier `M`. The criterion becomes
  `dprod T ^ 2 * csum M + csum T * csum (S \ T) = dprod S`, giving arity one (`csum M = 1`) and the
  pair sector (`M = {p,q}`, `csum M = p + q`) at once. The sieve `dprod T | csum (S \ T)` carries no
  arity assumption, so it reaches the pair families the arity-one weapon of prop:immunedecide cannot.
- `recip_sum_bound`, `pair_tail_deficit`: the mixed pair-sector case admits no sieve, but 58 primes
  never reach mass 2, so the smaller tail prime is confined to a finite range.

## prop:ppninherit (Erdős #313: no one- or two-prime inheritance from N_10)

`Erdos307.PPNInherit`, `Erdos307.PrattN10`, `Erdos307.Pratt` -- VERIFIED, 0 sorry,
axioms [propext, Classical.choice, Quot.sound].

- `pratt`: Lucas primality from an explicit factor list of `p - 1`, power conditions in `ZMod p`
  so that `reduce_mod_char` evaluates them by binary exponentiation.
- `prime_c1` .. `prime_c10`: Pratt trees for the 60-digit prime factor of `N_10^2 + 1` and for `N_9 + 1`;
  every leaf is below `10^9` and closed by `norm_num`. Data from `code/pratt_n10.gp`.
- `N10_no_one_prime`: appending one prime forces `p = N_10 + 1`, divisible by 7.
- `two_prime_factor`: appending two forces `(p - K)(q - K) = K^2 + 1`.
- `divisor_side_composite`: `K^2 + 1 = 21807157 * 480382349 * P60`, and for every divisor `d` one of
  `K + d`, `K + (K^2+1)/d` is divisible by 7, 5 or 2141.
- `N10_no_two_prime`: the assembly, by sign analysis on the factorisation.

## prop:pairclosed (the level-60 pair sector is empty)

`Erdos307.PairClosed` -- VERIFIED (algebraic core), 0 sorry, axioms [propext, Classical.choice, Quot.sound].
The finite check over 2,143,165,628 pairs `(R, m)` is computational (`code/pairsector_close.rs`).

**V2 (isolated, not imported by `Erdos307.lean`):** `lean/Erdos307/Computational/` proves `pair_sector_empty : PairSectorEmpty` end to end. The kernel part is `pair_necessary` (cycle => tail bound + character conditions), `pdfs_sound` (the enumeration visits every window base), `leaf_sound` and `legendreSym_eq_eulerSym` (the leaf refutes every `p`), `pair_sector_empty_of_check`. One `native_decide` (`pairCheck`) evaluates the Boolean; the extra axiom is `Erdos307.pairCheck._native.native_decide.ax_1_1`. Checked with `lake env lean Erdos307/Computational/Check.lean`; the same Boolean was also evaluated by a compiled executable (11,745 s).

- `pair_squares`: from `ab = Dm` and `a² + b² = D'm + D`, both `(D' ± 2D) m + D` are squares, `(a ± b)²`.
- `pair_tail_bound`: the minus square gives `m (2D - D') ≤ D`, i.e. `m ≤ 1/(2 - T(R))`.
- `pair_char_square`: with `D = p e` and `D' ≡ e (mod p)`, the plus square makes `e m` a square mod `p`.
- `pair_legendre`: hence `(m|p) = (e|p)` when `p ∤ e m`.

## cor:splitexact (the single-tail criterion is exact)

`Erdos307.SplitExact` -- VERIFIED (algebraic core), 0 sorry, axioms [propext, Classical.choice, Quot.sound].

- `split_cycle_of_identity`: `α β = D`, `α² + α' β' = D`, `β' = q α`, `α ≠ 0` give `β = α + q α'`.
- `split_card_odd`: `α`, `q` odd, `α' ≡ t (mod 2)`, `β = α + q α'` even force `t` odd.

## prop:level60closed (level 60 is empty) / cor:level61bound

`Erdos307.Sixtyone` -- VERIFIED (assembly step), 0 sorry, axioms [propext, Classical.choice, Quot.sound].
The hypothesis that level 60 is empty is established computationally (`code/splitmitm/split_mitm.rs`,
`code/qsieve/q_sieve.rs`, `code/qsieve/q_sieve2.rs`, audited by `stageA_exact.gp`, `q_exact.gp` and
`split_mitm --audit`), not by kernel execution as at level 59; this file formalises only the assembly
from "no solution has |P ∪ Q| = 60" to "|P ∪ Q| ≥ 61", which is independent of how level 60 is decided.

- `erdos307_sixtyone_of_level60`: `erdos307_sixty` (|P ∪ Q| ≥ 60) plus card ≠ 60 gives |P ∪ Q| ≥ 61.
- `Erdos307.Level60Sectors` -- `PairSectorEmpty` and `TailSectorEmpty` are the two explicit *unproved*
  statements the computations must establish; `level60_empty_of_sectors` and `erdos307_sixtyone_of_sectors`
  derive `hL` and the barrier 61 from them (via `Sectors`, `Lvl60Factor`, `PairForm`).
- `Erdos307.Level61Bound.level61_bound` (`cor:level61bound`), conditional on `hL`: `∏U > 6.97·10^117`
  and `∏P, ∏Q ≥ 589·10^56` (the paper's sharp 5.8918·10^58 is not stated).
- Track A anchors, in the audit's terms: `prop:pairform`, `prop:sectors` full for the logic;
  `prop:splitdisc` the algebra only (counts not covered; partial, see the table); `prop:lvl60factor` full since lean_work8 (root count in `Lvl60FactorFull`; paper reads "at most `2^ω`" since v1.78.2).

## Level 60 tail sector: correction (2026-10-17)
The first formulation of `TailSectorEmpty` (commit 0a7f760 and later, until this change) asked for no solution of the two
squares for every tail prime `q`. That is the factoring-hard statement; the Stage A and q-sieve computations do not prove
it (they use the split `T` for `α² 2^40 ≤ D` and bound `q` otherwise). It is replaced by the disjunction in
`Level60Sectors.lean` (kill, or `¬CycleLow ∧ q-sieve`). `Erdos307.KillSearch`: `enumA_complete` (every 59-prime base with
`T ≥ 2` is an enumerated pool), `checkAll_sound` (each pool is killed by a Jacobi symbol or listed), `tail_of_survivors`.
The kernel evaluation `(enumA pool99 20 0 []).length = 49961` was run once (`decide +kernel`, about 2 minutes).
`Erdos307.JacobiAlg`: the Jacobi algorithm `jacF` with `jacF_sound`, and `kill_of_divisor`.

### Level 60 kill stage (V2, 2026-10-17)
`lean/Erdos307/Computational/KillNative.lean`: `killCheck_run` (one `native_decide`, 162 s, peak 1.2 GB) shows that every one
of the 49,961 window bases is Jacobi-killed directly, killed by a listed divisor (15,044 of them), or is among the 3,698
listed survivors (`KillData.lean`, generated by `code/hunt/survivor_kill.rs`). `tail_empty_of_survivors` then gives
`TailSectorEmpty` from `¬CycleLow ∧ q-sieve` on those 3,698 pools alone. All 3,698 lie in the 7,713 bases that Stage A
and the q-sieve already ran on. The kernel evaluation of `enumA` was tried and abandoned: it needs more than 3 GB of
cache (the earlier 2-minute run was unguarded and its peak was not measured).
The paper's 15,264 factor kills are 15,044 in this rerun (the Brent-Pollard search is not deterministic across runs);
the survivor count is 3,698, not 3,478.

### Same-side case (2026-10-18)
`Erdos307.SameSide` (`same_side_delta`, `same_side_delta_pos`, `same_side_prod`): when both new primes of a level-61 support lie
on the same side, `M^2 (u+v) = M N - M' N' = Delta > 0` and `u v = N'/M`. The proofs of `cor:level61height` and `cor:splitbalance`
treated only the opposite-side (Frame Rule) case; both statements stand, the proofs now cover the same-side case. Found by a
read-only review (2026-10-18); the released v1.76.0 text lacks it.

## Not formalised: part of level 61 (added in v1.77.0)

`prop:level61cores` has no Lean file; it is computer-assisted (`code/level61/`). Its lemmas `lem:coreid`, `lem:coreforced`, `lem:coremass`, `lem:corelarge`, `lem:coreforcedr` are in `L61Cores.lean` (2026-12-12; `lem:corelarge` without the unneeded hypothesis `C >= A_{k-2}`).

## Added 2026-12-12 (each compiled alone with `lake env lean`, 0 `sorry`, standard axioms, no `native_decide`)

- `L61Nec.lean`: `lem:l61nec` (M), (Q), (L) for every `l` in `U`, (P).
- `L61Assembly.lean`: `cor:l61n167` (every prime up to 167; updated 2026-12-12 from the v1.78.0 statement up to 163 by adding the branch 167 to the hypothesis list, same shape) assembled from two named hypotheses, `L61Height (10^8)` and `L61Branch h` for the twelve branches (prop:l61height, prop:l61branches, prop:l61n149, prop:l61n151 are hypotheses, not proved); the case `h <= 103` by extremality alone (`small_omission_height`).
- `OneModFour.lean`: `prop:onemodfour`, and the two-tail consequence of rem:l61modfour at `|U| = 61`.
- `L61Root.lean`: `lem:l61root` (algebra, `y < M`, and the soundness of a root-search certificate); `prop:l61cf` parts (a), (b) only.
- `L61Cores.lean`: the five core lemmas.
- `ThreePrimes.lean`: `prop:three` (209), by a table bound over a certified list of the 207 primes below 1280 (Qiao's device; his Lean result is 208).
- `L61Sides.lean` (2026-12-12; `lem:l61local` (a), (b) as a divisibility, and (c) at `|U| = 61`; `prop:l61sides`, the case k = 6 only; labels added in v1.78.2): no 61-prime solution has a side of exactly 6 primes (`l61_no_side_six`, parity + extremality + `T_61`; uses neither (M) nor `cor:l61n167`); each side has mass `> 0.90743` (`l61_small_side`; `r_-(T_61) = 0.907434...`); the local law `q D(P) - N(P) = q^2 N(Q \ q)` for `q` in `Q` and the kill `q | N(A)` for `P = A u {z}` (`local_law_*`). Peak RSS 6.0 GB (Mathlib mmap), 30 s.
- Not counted: `Draft307/L61Eight.lean` (k = 8 reduced to `cor:l61n167` and two named computations `EightWindow`, `EightResidual`; 6 of the 10 window sets killed by `q | N(A)` in the kernel) compiles, standard axioms; draft only.
- Not counted: `Draft307/Giant.lean` (`prop:giant` (a), (b)) compiles with 0 `sorry` and standard axioms, but takes about 25 min and 9.7 GB RSS (the 1412-prime certificate for `k = 2`), so it is not in the library pending a lighter certificate.

## Added 2026-12-12 (lean_work5; each compiled alone with `lean` under the memory guard, 0 `sorry`, standard axioms, no `native_decide`)

- `Family.lean`: `prop:family` (full).
- `MassBound.lean`: `prop:massbound` (full; the numerical check to 2·10⁶ is data).
- `Gap.lean`: `prop:gap` (partial, see above).
- `CoLadder.lean`: `prop:multiplier` (full; "cannot be periodic" is a gloss on the proved expansion), `prop:coladder`, `prop:halfplane` (partial, see above).
- `Count59Run.lean`, `Count59.lean`: `cor:count59` (full: the admissible level-59 supports are exactly the members of a duplicate-free list of 49,961 sets; kernel count in an import-free module).
- `L61SideLemmas.lean`: kernel steps of `prop:l61sides` (no case closed).
- `L61CF.lean`: `prop:l61cf` (c) from `CFNoConvergent` (analytic part and Legendre's theorem proved).

## Added 2026-12-12 (lean_work7; each compiled alone with `lean` under the memory guard, 0 `sorry`, standard axioms, no `native_decide`)

- `EmptyTestSharp.lean`: `cor:emptytest` (full: mass `a/b + b/a ≥ 2`, `≥ 59` primes, `N ≥ Π₅₉ > 7.9·10¹¹²`, and no squarefree `N < 10¹¹²` with `N'² − 4N²` a square; no converse needed, `ω(N) ≥ 2` not needed); `prop:splitdisc` (formal part; counts not formalised); `prop:divrelax` (over nonempty prime sets, `|U| ≥ 59` and the bounds of `thm:barrier`; the `≥ 60` printed up to v1.78.1 is not proved; full since the v1.78.2 paper correction).
- `MassLevels.lean`: `prop:band` (full, including "no bound from `n = 60` on" as `band_unbounded`); `prop:massladder` (corrected chain; full since the v1.78.2 paper correction); `prop:levelstructure` (corrected statement, two counterexamples to the printed one; full since the v1.78.2 paper correction).
- `SolutionCorollaries.lean`: `cor:ua` (full, for any map that is the derivative on squarefree numbers), `cor:qr` (full), `cor:maxbound` (full, every `q ∈ U`), `prop:twoside` (full, any family of positive integers), `prop:ladder` (1) finiteness bound.
- `InfZeroPrimes.lean`: `prop:infzero` (full: the infimum over disjoint prime sets is `0`, attained iff a solution exists; the divergence of the even- and odd-indexed prime reciprocals is proved from Mathlib's `not_summable_one_div_on_primes`, no longer cited).
- `StructureRho.lean`: `thm:structure` (full, one theorem); `thm:rhobarrier` (proved with the threshold `n ≤ 2.09·10⁵⁶`; the `10^56.5` printed up to v1.78.1 is not proved; full since the v1.78.2 paper correction).
- `SymbolLive.lean`: `lem:symbolfact` (full, any modulus coprime to `m`), `prop:liveslot` (full: `σ ≥ 3/2`, `ω ≥ 10`, `N₀ ≥ Π₁₀`).

## Added 2026-12-12 (lean_work8; each compiled alone with `lean` under the memory guard, 0 `sorry`, standard axioms, no `native_decide`)

- `WindowCost.lean`: `prop:window` (full, `window_full`: the window `1/t_n ≤ σ(a), σ(b) ≤ t_n` and the forced core, for a solution); `cor:cost` (printed `min(a, a')` clause false, counterexample `a = 21`; corrected form proved; the paper prints it since v1.78.2, full).
- `LyapCycles.lean`: `thm:halflyap` (on integers: `halflyap_full`); `cor:lyapbarrier` (full: no cycle of any length with squarefree members in the region `σ(n n') < 2`, `lyapbarrier_cycles`; the two-cycle clause with `σ(ab) > 2`, `ab ≥ Π₅₉`, `lyapbarrier_two`), for any map that is the derivative on squarefree numbers.
- `Coprime60Full.lean`: `cor:coprime60` (full: pairwise coprime integers `≥ 2`, `|P ∪ Q| ≥ 60`, `∏P, ∏Q > 3.5053·10⁵⁷`).
- `Lvl60FactorFull.lean`: `prop:lvl60factor` (the `2^ω(A)` count of square roots of `D` modulo odd `A` coprime to `D`, and `q` in the explicit candidate set of at most `2^ω(A)` elements).
- `TailBoundFull.lean`: `prop:tailbound` assembled (the clause "`q = (N + √…)/(2α²)`" was not as printed; the paper reads `q = (N ± √…)/(2α²) ≤ …` since v1.78.2, full).
- `BarThreshold.lean`, `BarThresholdTable.lean`: `prop:barthreshold` (full: the implication `σ(a) > t_n ⟹ |U| ≥ n + 1` and all twelve printed `T_n`, `t_n`, `n = 59..64`, correctly rounded).
- `ThreeThirteen.lean`: `cor:threethirteen` (printed statement false for composite members; counterexample, unconditional infinitude of the relaxation's two-member solutions containing `1`, and the correct prime-`B` equivalence).
- `CoLadderCompare.lean`: `prop:coladder` (the comparison of (i): `ab ≥ Π₅₉`, and for `k ≥ 1` the factor above `4·10⁵⁶` over the two-cycle bound, both the printed `2.09·10⁵⁶` and the exact `√(Π₅₉/T₅₉)`); with `CoLadder.lean` the proposition is full.
- `SectorBarrier.lean`: `prop:sectorbarrier` (newly named, full: `j = 2` gives `|U| ≥ 69`, `N ≥ Π₆₉ > 10^137.8`; the three printed witnesses for `j = 3, 4, 5`).
- `SecondBarrier.lean`: `cor:secondbarrier` (newly named, full: a squarefree member (`N = ∏U`) of a line `N' = 2N + c`, `c ≥ 0`, has `N > 10^112.94`; Lean uses `σ(N) ≥ 2` directly, not the printed proof route).

## Added 2026-12-12 (lean_work9; each compiled alone with `lean` under the memory guard, 0 `sorry`, standard axioms, no `native_decide`)

- `KCycle.lean`: the k-cycle mass lemma (`sum_sig_le`, `cycle_indep_card`, `path_indep_card`, `coprime_deriv`) for any `D` with `DerivOnSquarefree D`; `prop:kuniform` (`kuniform_full`, FULL; the hypothesis `a_i ≠ a_{i+1}` is not needed), `cor:sweepperiod` (`sweepperiod`, FULL, with `112.94 < log₁₀Π₅₉ < 112.95`), `prop:twoparam` (`twoparam`, FULL, generic extremality for the primes `≥ P`), `prop:growth` (`growth_full`, FULL), `cor:growthscale` (`growthscale_gen`, `growthscale_even`, FULL after the round-9 paper correction).
- `SplitRung.lean`: `T_1412 < 5/2 < T_1413` (`TR1412_lt`, `TR1413_gt`; the `GiantTable` fixed-point table at `L = 11789`, one more `decide +kernel` step to `11790`, and `candB_prime`: trial division below `109²` is a primality test); `prop:rungcount` (`rungcount_full`, `tn_gt_iff`, `third_rung`, FULL; `A ≠ ∅` derived), `prop:split` (`split_full` with `sectorbarrier_witnesses`, FULL after the round-9 paper correction).
- `SplitBalance.lean`: `cor:splitbalance` (`splitbalance_full`, `splitbalance_product`, `splitbalance_midpoint`, FULL: `σ(P₀)σ(Q₀) < 1` derived from a solution for every proper `S ⊊ U`).
- `SplitExactFull.lean`: `cor:splitexact` (`splitexact_iff`, `splitexact_local`, `splitexact_div`, `splitexact_parity`; FULL after the round-9 paper correction).
- `CoprimeSieve.lean`: `prop:coprimesieve` (`coprimesieve_full`, `prod_eq_of_mul_one`, `sum_le_ymax`, `beta_mod`, `coprimesieve_counter`; FULL after the round-9 paper correction, which prints `B` of integers `≥ 2`).
