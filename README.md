# On the equation n″ = n and Erdős Problem #307

**Version 1.78.8 · 31 December 2026** · Erdős #307 is **open**; this repository holds the paper, its Lean formalization, and every program behind its numbers.

**Author:** Vico Bonfioli — <vicobonfioli@gmail.com>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20684626.svg)](https://doi.org/10.5281/zenodo.20684626)

Archived on Zenodo at every release. The concept DOI
[10.5281/zenodo.20684626](https://doi.org/10.5281/zenodo.20684626) always resolves to the
latest version; each release also carries its own version DOI.

This repository accompanies the note *"On the equation n″ = n and a problem of Erdős and Barbeau on
products of prime-reciprocal sums."* It contains the paper, a Lean 4 formalization of the rigidity and
barrier results, and the computational scripts and enumerators behind every numerical claim.

> **A candid note on AI assistance.** This work was carried out by the author with substantial
> assistance from Anthropic's Claude, which contributed to the derivations, the exact and heuristic
> computations, the Lean 4 formalization, and the drafting — and was also used to stress-test and
> attempt to refute each claim. The research directions and the prompts that produced the results came
> from the author, who is responsible for the contents.
>
> **Thanks.** I. O. Bado pointed out two errors in version 1.76.2 (the comparison in `prop:phasecount`,
> and the base used for the level-61 tail bound). Both are corrected in version 1.76.3.

## The problem

Erdős #307 (Barbeau, 1976): do there exist finite sets of distinct primes `P, Q` with
`(Σ_{p∈P} 1/p)(Σ_{q∈Q} 1/q) = 1`? **It is open** — a single example would settle it. The note proves no
new existence/non-existence result; it determines the *structure* of the problem: where its difficulty
lives, what provably cannot resolve it, and where the same phenomenon does and does not occur.

## The bridge

A solution exists **iff** the arithmetic derivative `n ↦ n′` has a 2-cycle `a′ = b, b′ = a` with
`a ≠ b` — equivalently, iff `n″ = n` has a solution that is not a fixed point `pᵖ`. This ties #307 to
the Ufnarovski–Åhlander / Kovič `n″ = n` literature in both directions.

## What the paper establishes

- **#307 is Ufnarovski–Åhlander's Conjecture 4.** Ufnarovski & Åhlander (2003, *J. Integer Seq.* **6**,
  Art. 03.3.4) prove a period-two point of `n ↦ n′` has squarefree members with disjoint supports, and
  state the resulting equation — `(Σ 1/pᵢ)(Σ 1/qⱼ) = 1` has no solution in distinct primes — as their
  Conjecture 4. That is Erdős #307, in the derivative literature, in 2003. It is generally credited to
  2019. Priority for the reformulation belongs to 2003; what 2019 adds is *naming* it as #307. So #307
  has been open in a second literature, under another name, for over twenty years, and the barrier
  below is a bound on Conjecture 4.

- **An erratum in the standard reference.** Kovič (2012, *J. Integer Seq.* **15**, Art. 12.3.8),
  Prop. 18 claims `r + s ≥ 34` and `max{m,n} ≥ 1.92 × 10²¹` for two-cycles. The proof multiplies an
  *upper* bound on `m` against a *lower* bound on `n`; the directions don't compose. Its own bounds
  yield exactly `p₁q₁ < rs < p_r q_s`, from which no cardinality bound follows. Explicit model in
  [`code/kovic_prop18_audit.gp`](code/kovic_prop18_audit.gp), machine-checked in
  [`lean/Erdos307/KovicProp18.lean`](lean/Erdos307/KovicProp18.lean). The *inference* is refuted, not
  the *statement* — which is true, but as a corollary of the barrier below. Consequence: `|P ∪ Q| ≥ 60`
  appears to be the **first** valid cardinality bound for arithmetic-derivative two-cycles.

- **Rigidity.** `Σ 1/p` is automatically in lowest terms, forcing `N_P = D_Q`, `N_Q = D_P`,
  `P ∩ Q = ∅` (Lean-formalized).
- **Barrier.** Any solution has `|P ∪ Q| ≥ 61` and `min(∏P, ∏Q) > 5.89 × 10⁵⁸`. The last step
  (level 60 is empty) is computer-assisted and only partly formalised: a separate `native_decide` tier
  proves the bound 61 under one named hypothesis, `StageAList`, which is not in Lean. The bound is
  reached in steps. First, any solution has `|P ∪ Q| ≥ 59` and `min(∏P, ∏Q) ≥ 2.09 × 10⁵⁶`, for **both**
  members, unconditionally — improving the strongest valid unconditional `n″ = n` bound in the
  literature (Kovič 2012's computer search, `x > 10⁴`) by ~52 orders of magnitude, and the
  conditional Kovič Prop. 17 (`3.23 × 10⁹`, when the smaller member is odd) by ~47. So all direct
  search is void. **This barrier is
  fully machine-checked in Lean 4** (`erdos307_barrier_closed`, no extremality hypothesis, and no
  `native_decide`: the numeral bridge is kernel-checked). A finite verification over the complete
  list of 49,961 admissible 59-prime supports then **proves** `|P ∪ Q| ≥ 60`
  (Prop. close59). The *statement* `|P ∪ Q| ≥ 60` is not ours: it appears on the problem page
  ([erdosproblems.com/307](https://www.erdosproblems.com/307)), which asserts it from "P, Q disjoint
  and ∑1/p ≥ 2". That implication does not hold as displayed, since the first 59 prime reciprocals
  already sum to 2.00235, so those hypotheses give Rosen's `≥ 59`; reaching 60 needs the 49,961
  supports excluded one at a time. We claim the proof, not the statement. At this step
  `min(∏P, ∏Q) > 3.50 × 10⁵⁷`. The bound `|P ∪ Q| ≥ 60`
  is verified by two independent exact-integer programs (`code/close59.py`, `code/hunt/close59.rs`) **and
  machine-checked in Lean 4** (`erdos307_sixty`: the search's completeness is proved, not assumed;
  the enumeration's `dfs_run` step runs under the kernel's own `decide`, with no `native_decide`).
  The product
  bounds `Π₆₀ > 2.46 × 10¹¹⁵` and `min(∏P,∏Q) > 3.5053 × 10⁵⁷` are also in Lean (`erdos307_close59_sharp`,
  `lean/Erdos307/BarrierSharp.lean`, from `erdos307_sixty`). The coprime variant with `1 ∉ P∪Q` inherits the
  `≥ 60` bound (Cor. coprime60).
- **Part of level 61 (computer-assisted, not formalised; `prop:level61cores`).** At `|P ∪ Q| = 61`, write the side
  of the largest prime `q` as `a = q·d`. No solution has `d` (> 1) squarefree with all primes ≤ 61 and at most 10 of
  them, nor `d < 2⁵⁸` with all primes ≤ 47. All other cores are open, so level 61 is **not** closed. The reduction is due in its
  main lines to I. O. Bado (fix `d`; constrain `d'` by the forced primes; at most one large prime, checked by him
  for two cores; recover the two largest primes from the rest). The enumeration over families is the author's. Code: `code/level61/`.
- **What the sign argument uses.** The sign argument uses the formal reality of ℚ (Artin–Schreier) and its finite
  unit group: twisted derivative 2-cycles **do** exist over `ℤ[i], ℤ[√−2], ℤ[ω], ℤ[√2]` (all verified exactly).
  An earlier claim that ℚ is the only number field where the barrier operates is **false** and has
  been withdrawn: in `ℚ(√17, √33)` the prime 2 splits completely, giving four ideals of norm 2, mass
  exactly 2 and product 16 against ℚ's `10^112.9` (see `prop:fieldoptimal`). Over `𝔽_q[t]`
  the derivative has **no** cycles at all (degree theorem), so the obstruction over `ℤ` is purely
  archimedean.
- **Position in the Egyptian-fraction landscape.** Expanding the product, #307 is the *rank-one*
  (rectangular `P×Q`) restriction of the Erdős–Graham problem of writing `1` as a sum of reciprocals of
  semiprimes — a problem that is *solved* in the unrestricted case (Johnson 1978, Watanabe 2020). The
  difficulty is isolated to the rank-one constraint, which forces the ≥59-prime barrier; and the
  rigidity `N(r) ≤ 1` (each rational is an exact prime-reciprocal sum for at most one prime set)
  precisely starves the circle-method machinery that solves the unrestricted problem.
- **Classical layer.** The lines `n′ = n ± 1` are the Giuga numbers and primary pseudoperfect numbers;
  #307's sub-barrier "ghosts" are the pronic Giuga numbers; a settled case of the
  Grau–Oller-Marcén–Sadornil μ-Sondow conjecture; a Hecke/CM bridge to `y² = x³ − x`.
- **No-go and density results.** The difficulty is provably non-local (everywhere locally soluble),
  abc-comfortable, non-genus, non-polynomial, and not reducible to a standard prime-density conjecture;
  an Erdős–Wintner density theorem; S-unit finiteness per support.

- **A Lyapunov criterion for the negative direction, and its refutation.** `δ(n) = log n + σ(n)/2`
  strictly decreases whenever `σ(n·n') < 2`, giving an elementary Lyapunov re-proof of the barrier
  that kills cycles of *every* length (`thm:halflyap`, Lean-verified, no `native_decide`). Above mass
  2 the criterion is **false**: no real `λ` makes `log σ(n) < λ(σ(n) − σ(n'))` hold throughout. The
  witness is `n₀` = the product of the 68 primes in `[7,373]` other than `307, 317, 359`, for which
  `n₀' = 2·3·5·C` with `C` a 141-digit prime (ECPP certificate), so `σ(n₀') = 31/30 + 1/C > σ(n₀) > 1` and
  both sides of the inequality have the wrong sign (`thm:lyapfalse`, Lean-verified). The hypothesis
  `σ(n·n') < 2` is therefore not an artefact of the method but exactly sharp. Consequently
  `n₀'' > n₀`: the ratio `r = σ(n)σ(n')`, whose value `1` *is* a solution, takes values on both sides
  of `1`, so no inequality on `r` can settle #307.

- **Both Pythagorean layers have density zero on the squarefree stratum, with a rate.** The minus
  layer `m′ − 2m = d²` is exactly the set where the arithmetic derivative takes square values, so a
  square sieve applies once the symbol is factorised as `((m′−2m)/r) = (m/r)·((σ_r(m)−2)/r)` —
  verified exhaustively, 54,514,790 checks, 0 violations. The sieve closes at
  `P = log log N / (log log log N)^{1+ε}`, where two uniform estimates are available:
  `lem:charcancelunif` for the character sums (uniform for odd squarefree
  `r ≤ (log log N)² / (log log log N)^{2+ε}`) and `lem:deficit` for the local deficits. That is
  `prop:condrate`, which gives `thm:a9` with the rate
  `≪ N (log log log N)^{2+ε} / log log N`. The squarefree restriction is not
  cosmetic — every tool is squarefree-only, and the unrestricted statement is **not** proved.
  The far stronger `≪ N (log log N)^{1/2+δ} / (log N)^{1/4}` (`cor:a9rate`) also holds. It needs the
  pretentious distance uniformly at moduli `r ≤ (log N)^{1/2} log log N`, where the coefficient mass `√φ(r)`
  swamps `log log N` — so `lem:swdirect` estimates the distance *without expanding in characters*,
  applying Siegel–Walfisz to the residue classes directly and paying a factor `r` against
  `exp(-c√log x)` instead of `√r` against a bound on `log L`. That is free up to any fixed power of
  `log N`. The `√φ(r)` wall was a cost of the expansion, not of the arithmetic.
- **The 34 immune families are now unconditional.** Their primality was graded `[C]` because
  Baillie-PSW is rigorous only in its *composite* verdicts. APR-CL proves all 68 integers prime, and
  `data/certs/immune_ecpp.txt` archives **independently checkable ECPP certificates** for every one
  (68 verified, 0 invalid). The structural half is formal: `Erdos307.jacobiSym_A_eq_B` proves
  `(D_S|A_S) = (D_S|B_S)` in Lean 4 on the three standard axioms, with no `native_decide`.
- **A member with few primes** (v1.77.5): if one side has two primes then `|P ∪ Q| ≥ 1414` (raised to 1418 in v1.78.3), if three then
  `≥ 70`; and when one member is even, the number of primes `≡ 1 (mod 4)` in `P ∪ Q` is `≡ 2 (mod 4)`.
  Proved on paper, not formalised.
- **Three primes on one side** (v1.77.6): then `|P ∪ Q| ≥ 209`. Y. Qiao proved `≥ 208` first, in Lean; parity adds the one.
  Proved on paper, not formalised.
- **Four primes on one side** (v1.77.7): then `|P ∪ Q| ≥ 66`. Computer-assisted, not formalised.
- **Correction** (v1.77.7): the floating-point windows of one step of the level-60 computation were incomplete on some
  bases; they were recomputed exactly and searched again, with no solution. The bound 61 is unchanged.
- **Two level-61 results** (v1.77.8, computer-assisted, not formalised): no solution with `|P ∪ Q| = 61` has largest prime
  `≤ 10^8`; and none contains every prime up to 139 while omitting 149. With J. A. Royce's claim for the least omitted prime
  up to 139 (not reproved here), every 61-prime solution would contain 149. Level 61 is not closed. Code: `code/level61b/`.
- **Three more level-61 results** (v1.77.9, computer-assisted, not formalised): none contains every prime up to 149 while
  omitting 151 (so, with Royce's claim, every 61-prime solution would contain every prime up to 151); by the law modulo 4,
  18,520 of the 49,961 two-tail supports admit no completion at any height; and a slice of the split 11+50 (2 in P,
  max P ≥ 10^9, other primes of P ≤ 4095, primes of Q ≤ 2^30) has no solution. Level 61 is not closed. Code: `code/level61c/`.
- **Every prime up to 163 at level 61** (v1.78.0, computer-assisted, not formalised; `prop:l61branches`, `cor:l61n163`, now `cor:l61n167`): the
  branches with least omitted prime 107, 109, 113, 127, 131, 137, 139, 157 and 163 have no solution, by our own runs. With
  the height bound and the branches 149 and 151, every solution with `|P ∪ Q| = 61` contains every prime up to 163. This no
  longer uses J. A. Royce's claim for the primes up to 139, which stays an independent statement that we have not checked.
  New steps: prime witnesses up to 10^9 by batch gcd, and a root search (`lem:l61root`) that closes a core for every tail
  once `F ± 2M` is completely factored; both leave certificates that are re-checked. The faster tail programs were compared
  with the reference programs on samples only, and the root-search certificates rest on PARI primality proofs (replaced by checked certificates in v1.78.1). Also
  `prop:l61cf`: two identities and the bound `max(u,v) ≤ 12.67·W/Δ₀` for two tails on opposite sides. Level 61 is not
  closed. Code: `code/level61c/`.
- **Every prime up to 167 at level 61** (v1.78.1, computer-assisted, not formalised; `prop:l61branches`, `cor:l61n167`): the
  branch with least omitted prime 167 has no solution either (1,335,106 cores with mass above 2; 120,124 left for the
  tail searches after witnesses, batch gcd and root search), so every solution with `|P ∪ Q| = 61` contains every prime
  up to 167. The root-search certificates of the branches 127 to 167 no longer rest on PARI's `isprime`: the 71,332 prime
  cofactors (91 to 118 digits) carry elliptic-curve and Lucas primality certificates, checked by an independent GP
  program that uses only integer and modular arithmetic (`code/level61c/branchtools/primecert/`, 0 problems); GP's
  integer arithmetic, its reading of the files and the exact `issquare` of the root-search check remain trusted. Branch 167 has not yet had a separate reading. Level 61 is not closed. The
  certificate archives of the branches 157, 163, 167 (104.2 MB) are release assets, with SHA-256 in the repository. A
  self-contained account of the level-61 results (height bound, branches 107 to 167, two tails on opposite sides):
  `paper/level61/level61.pdf`.
- **Every prime up to 191 at level 61** (v1.78.8, computer-assisted, not formalised; `prop:l61n191`, `cor:l61n191`, `prop:l61fam191`): the branch with least omitted prime 191 has no solution, so every solution with `|P ∪ Q| = 61` contains every prime up to 191. There are 104 59-sets of mass above 2 (61 live after the law modulo 4, 43 dead) and 113 near-critical ones (68 live); the generic part (9,454,471 cores: 1,679,815 after witnesses, 957,976 after the root search and the remainder tree; the syndrome join up to y = 8e12 and the meet-in-the-middle above it leave nothing) and the two-tail part (sieve on the smaller tail up to a per-family bound, band scan of the splits above it) are closed by the machinery of the branch 181 with five changes: a syndrome join in place of the wheel, a per-family sieve bound, a shared meet-in-the-middle list with a class modulo 8, a remainder tree on the generic cores, and one row fewer in the case table. A sliver of 277 cores with u above 6400 is closed by the law modulo 4 (232) or by the height bound `prop:l61height1e10` (45). Checked by an independent recount of the raw files (167 checks), `rs_verify` on all 95 chunks, and the law modulo 4 on the 217 families (0 mismatches). Limits: single full-scale implementations of the syndrome join, the meet-in-the-middle and the band scan; at the production value 8e12 the meet-in-the-middle was gated by plants only; PARI `isprime` without certificates; no independent reading of the case table. Branches from 193 on are not treated. Level 61 is not closed. Code: `code/level61c/branch191/` (`VERIFICATION.md`, `STATE.md`).
- **Every prime up to 181 at level 61** (v1.78.7, computer-assisted, not formalised; `prop:l61n181`, `cor:l61n181`): the branch with least omitted prime 181 has no solution, so every solution with `|P ∪ Q| = 61` contains every prime up to 181. There are 21 59-sets of mass above 2 (12 live after the law modulo 4) and 30 near-critical ones (18 live); the generic part (4,537,145 cores: 767,180 after witnesses, 628,586 after the root search, wheel and meet-in-the-middle leave nothing) and the two-tail part (sieve on the smaller tail up to 6e6, band scan of the splits above it, edge rescan) are closed by the machinery of the branch 179. A sliver of 43 cores with u above 6400 and 2 - 1e-8 < S(M) < 2 is closed by the law modulo 4 (24) or by the height bound `prop:l61height1e10` (19), so this branch depends on that proposition. Limits: single full-scale implementations of the core enumeration, wheel, meet-in-the-middle and band scan; PARI `isprime` without certificates; no independent reading of the case table. Branches from 191 on are not treated. Level 61 is not closed. Code: `code/level61c/branch181/` (`VERIFICATION.md`, `STATE.md`, `tails/README.md`).
- **Every prime up to 179 at level 61, and a height bound** (v1.78.6, computer-assisted, not formalised; `prop:l61n179`, `cor:l61n179`, `prop:l61height1e10`): the branch with least omitted prime 179 has no solution, so every solution with `|P ∪ Q| = 61` contains every prime up to 179. There are 13 59-sets of mass above 2 (8 live after the law modulo 4) and 24 near-critical ones (15 live); the generic part (3,871,701 cores) and the two-tail part (sieve on the smaller tail up to 6e6, a scan of all splits for both tails above it) are closed by the machinery of the branch 173. Separately, no solution with `|P ∪ Q| = 61` has largest prime at most 1e10 (two independent join programs agree on 873 supports passing the Legendre condition, all excluded by the square conditions). Limits: single implementations of the core enumeration, the wheel, the meet-in-the-middle and the band scan at full scale; PARI `isprime` without certificates; no independent reading of the case table yet; the independent edge check of the branch 173 was not ported. Branches from 181 on are not treated. Level 61 is not closed. Code: `code/level61c/branch179/` (`VERIFICATION.md`, `STATE.md`, `tails/README.md`) and `code/level61c/height1e10/`.
- **Every prime up to 173 at level 61** (v1.78.5, computer-assisted, not formalised; `prop:l61n173`, `lem:l61mass173`, `lem:l61mod4tails`, `cor:l61n173`): the branch with least omitted prime 173 has no solution, so every solution with `|P ∪ Q| = 61` contains every prime up to 173. It is the first branch with two primes not bounded by mass: three 59-sets of mass above 2 exist, one dies by the law modulo 4 (`prop:onemodfour`), and the other two (W2, W3, both free tails 3 mod 4) are closed by a sieve on the smaller tail up to 3e7 and a scan of all splits of W for both tails above 3e7. The finite part has 2,327,599 cores with mass above 2 (two routes for the witness step, three enumerations of the cores); 77 cores with 2 - 1e-8 < S < 2, and 2,039 cores of two near-critical 59-sets. Limits: primality in the root search rests on PARI `isprime` in this branch (no explicit certificates); the wheel, the meet-in-the-middle and the band scan have one implementation each at full scale, compared with earlier programs on samples and plants only; the band scan uses a calibrated floating-point screen (bounded in the paper to first order). Branches from 179 on are not treated. Level 61 is not closed. Code: `code/level61c/branch173/` (`README.md`, `COVERAGE.md`, `verify.sh`).
- **Three primes on one side force 211** (v1.78.4; `prop:threeplus`, computer-assisted, not formalised): Han Wang's rational comparison, adapted to the target 6/5, shows that an even member 2·3·g forces `|B| >= 208`, so a member with exactly three primes forces `|P ∪ Q| >= 211` (before: 209, `prop:three`, which stays and is in Lean). Exact sums in `code/three_plus_check.gp`; read by an independent second reader, no defect found. The same method does not improve the bounds for four to seven primes (the reference product is too short).
- **A two-member side forces 1418 primes** (v1.78.3; `prop:wangtwo`): if one side has two members, the other has at least 1416, so `|P ∪ Q| ≥ 1418` (before: 1414). The proof is H. Wang's note "Two-member sides in Erdős problem #307" (13 December 2026), included with his permission; we rederived it and re-ran every number in GP (`code/wang_two_member_check.gp`), and a second reader found no defect. Computer-assisted, not formalised, not refereed. At equality the side has u = 2 and at least three members exceed 10^200.
- **The sizes of the two members at level 61** (v1.78.2; `lem:l61local`, `prop:l61sides`, `cor:l61sizes`): no solution
  with `|P ∪ Q| = 61` has a member with exactly k primes for 5 ≤ k ≤ 13. With our earlier bounds for two, three and four
  primes, each member has between 14 and 47 primes. The case of six primes is by hand and in Lean
  (`lean/Erdos307/L61Sides.lean`, with `lem:l61local` in the form of L61Sides.lean: part (c) at |U|=61, (b) as divisibility,
  and the local law `S(P) ≡ q (mod q²)` for `q ∈ Q`); the others are computer-assisted,
  by our own runs, and not formalised: `code/level61c/sides/` (5, 7, 8, 9, 10), `code/level61c/split1150full/` (11; this
  supersedes the slice `prop:l61split1150` of v1.77.9), `code/level61c/split1249/` (12) and `code/level61c/split1348/` (13). The cases 5, 7, 8, 9, 10,
  12 and 13 use `cor:l61n167`; 11 does not; 11, 12 and 13 also use the law modulo 4 (`prop:onemodfour`). Cases (II)/(III) of each program, and the search (i) for 11, rest on one
  implementation, and 12 was not independently re-implemented (its item counts for two or more primes above 167 rest
  on one derivation); some exact stages were reached only by planted tests; the listed counts are those of the filters
  (supersets of the exact lists). For 9, the pruning of the search is checked on reduced ranges and one full slice
  only, cases (II)/(III) were not re-implemented in full, one window table uses floating point with an assumed error
  bound, and one set reached the exact test of case (I), killed by a compositeness witness. Y. Qiao's
  Lean development states that each member has at least five primes (earlier than ours, which are separate proofs), and
  his notes that each member has at least 11 primes and that the split 12+49 is impossible; we have not checked these
  statements and do not use them (his size bound for 11 primes and his remark that at most two primes exceed 3000 agree with
  our independent re-derivations in steps F2/F3, with credit). The lower bound 14 per side rests on our own
  computer-assisted runs only (his notes state at least 11).
  The case 13 (split 13+48): if z = max P is the only prime above 3000 (Z_13 = 19,594,951 ≤ z, and in fact
  z ≥ 1.457·10³⁸ ≈ e^87.87), x = S(P \ {z}) satisfies x(S(W) − x) = 1 − D(A)²/D(W), so by Legendre's theorem it is a
  convergent of a root of Y² − S(W)Y + 1 with a large next partial quotient; all 416,435,613 sets W were treated
  (3.94·10¹⁰ convergents, 52,261 flagged, all excluded exactly). With a second prime u > 3000: u ≤ 2·10⁶ by the same
  continued fractions on W ∪ {u} (148,503 primes u, 2,852,033,824 pairs, 0 survivors, 0 unresolved); u > 2·10⁶ over the
  31,481 supports of 59 primes left by the law modulo 4, by window listing with exact congruences for u (u in Q:
  356,641,306,859 candidates) or at the primes of P (u in P: 65,098,462,099 candidates), 0 passes. Computer-assisted:
  exhaustive Rust programs in exact integer arithmetic, using `cor:l61n167` and the mod-4 law. Floating point is used
  only for the bound M_W (margin 10⁻⁶ in the logarithm) and to choose padded listing windows. The window lister was
  cross-checked against an independent lister on a few families at smaller windows only (agreement at up to about
  2.4·10⁵ candidates, against about 10⁷ per family in production), the accepting side of the congruences for u in P
  was never exercised, and no end-to-end planted instance exists for u > 2·10⁶. One implementation, read once
  independently (no defect), not re-implemented. Level 61 is not closed.
- **Corrections** (v1.78.2, found by the Lean formalization): four auxiliary statements printed up to v1.78.1 were false
  or did not follow, and now read as Lean proves them. `prop:levelstructure`: with mass `≥ c` the conclusions are
  `1/p > T_{n+1} − c ⟹ p ∈ U` and `max U ≤ 1/(c − T_{n−1})` (the strict forms need mass `> c`; counterexamples
  `c = 1/3`, `U = {3}` and `c = 5/6`, `U = {2,3}`). `prop:massladder`: the second bound `(k−j+1)/(2−T_{j−1})` holds
  only for `j ≤ 59`. `prop:divrelax`: for nonempty `P`, `Q`, `|P ∪ Q| ≥ 59` (not 60). `thm:rhobarrier`: `ρ < 1` for
  `n ≤ 2.09·10⁵⁶` (not `n < 10^56.5`). No other result uses the removed parts; the barrier, level 60, the level-61
  results and the table of `prop:levelstructure` are unchanged. A second round found more: `cor:cost`: the bound
  `√(Π_{n(r)}/T_{n(r)})` holds for `a`, and for `a′` only times `σ(a)` (`a = 21`, `a′ = 10` violated the printed
  `min(a, a′)` form); `cor:threethirteen`: the two-member solutions `({1, β−1}, B)` of the coprime relaxation are the
  primary pseudoperfect numbers only when `B` consists of primes (`B = {2,3,7,43,1807}` solves the relaxation, and
  Sylvester's recursion gives infinitely many such solutions unconditionally), so Erdős #313 is equivalent to the
  infinitude of these solutions with `B` prime, not of all of them; `prop:tailbound`: `q` is either root of its
  quadratic, so only the upper bound (which is what is used) is claimed; `thm:lyapfalse`: `σ(n₀′) = 31/30 + 1/C`, not
  `31/30` exactly; `prop:lvl60factor`: at most `2^ω(A_S)` square roots; `cor:secondbarrier`: the line member must be squarefree (`N = 16` has `N′ = 2N`). A third round: `cor:growthscale`: the bound
  `log₂X ≥ √(n(2g) log₂g)` holds for even `L` (and for rate `≥ g` at every step); for general `L`, `2g` becomes
  `g·L/⌈L/2⌉` (`L = 1`, `210 → 247` violated the old form); `prop:coprimesieve`: `B` must consist of integers `≥ 2`
  (`A = {2,3}`, `B = {1,5}` violated it); `cor:splitexact`: "the identity holds iff `D ∣ N`" needs `∂(β) = qα`, which the
  proof used; `prop:split`: the bound `59` is attained by the mass relaxation, not by a two-cycle. None of these changes
  another result.
- **Three independent blocks on the existence route**, no two the same obstruction: the construction
  has zero free slots (`∏Q = a′` exactly); no purely algebraic argument can work (it would refute
  `thm:ff`); and a large family of sequences does not help, since the union stays logarithmically thin.

**On the heuristics.** The usual statement that heuristics weakly favour existence is weaker than it
looks. The expected count is `f(1)·log X` with `f` the density of `σ(a)σ(a′)` at 1, and that constant
**cannot be measured from data**: the barrier places the entire region `σ(a)σ(a′) ≥ 1` above
`10^112.9`, while the largest value observed below `10⁷` is `0.5535`. Under explicit, unproved
independence assumptions it can be computed and is about `10^-88` (`code/rate_model.rs`). Unlike
Bateman–Horn or Hardy–Littlewood, this heuristic cannot be tested on the problem itself.
**No proof either way is claimed.**

## Upstream

The barrier is carried in Google DeepMind's
[`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) as
[`FormalConjectures/ErdosProblems/307.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/307.lean),
where `erdos_307.barrier` is tagged `@[category research solved]` and carries
`formal_proof using lean4` pointing at this repository at a pinned commit.
[PR #5236](https://github.com/google-deepmind/formal-conjectures/pull/5236) offers the strengthened
cardinality bound upstream.

That upstream copy is a snapshot of an earlier state of this work: it states `59 ≤ #(P ∪ Q)` and
`4·10¹¹² ≤ (∏P)²`, i.e. `∏P ≥ 2.09×10⁵⁶`. The results here are now stronger — `|P ∪ Q| ≥ 61`
and `min(∏P, ∏Q) > 5.89×10⁵⁸` (`prop:level60closed`, `cor:level61bound`; computer-assisted, partly formalised) — so the pinned statement should be
read as the version that was current when it was merged, not as the present state.

The problem page ([erdosproblems.com/307](https://www.erdosproblems.com/307)) still asserts
`|P ∪ Q| ≥ 60` from "P, Q disjoint and ∑1/p ≥ 2". As of 2026-09-01 that justification is unchanged
on the page; why it does not hold as displayed is set out in the introduction of the paper, and the
bound itself is proved here by a different route.

## Layout

```
README.md      this file (a derived index of the paper's current state)
CITATION.cff   citation metadata; its version field is the released version
LICENSE        licence for the repository
.gitignore     excludes private/, which never ships

paper/   erdos307-core.pdf       — the paper (36 pp; the results)
         erdos307-computational.pdf — the computational companion (64 pp; certificate, split sieve, pair sector)
         erdos307-obstructions.pdf  — the obstructions companion (39 pp; places, potentials, two closures)
         erdos307-analytic.pdf      — the analytic companion (48 pp; density theorem, square sieve)
         erdos307.tex            — the single source both are generated from
lean/    Lean 4 (mathlib v4.30.0) formalization of the rigidity and barrier results (core: `lean/Erdos307`; tier V2: `lean/Erdos307/Computational`, `lean/QNative`)
code/    Rust and PARI/GP programs behind every numerical claim (a few legacy Python) — see code/README.md
code/hunt/    Rust enumerators for derivative cycles over ℤ and the number rings — see code/hunt/README.md
data/    small final data the paper cites
data/certs/   independently checkable ECPP primality certificates: the immune families, and the
         141-digit cofactor behind the refutation of the Lyapunov criterion
```

## Building

- **Paper:** `cd paper && python3 ../code/split_paper.py`, then build the four documents twice each
  (`erdos307-core`, `erdos307-computational`, `erdos307-obstructions`, `erdos307-analytic`), so that
  `xr` resolves the cross-document references in every direction. No BibTeX run needed. All four are
  derived from `erdos307.tex`, never hand-edited, so they cannot drift; `code/check_consistency.sh`
  compares the label sets to enforce that.
- **Lean:** `cd lean && lake exe cache get && lake build` (Lean / mathlib `v4.30.0`). Then
  `lake env lean Check.lean` prints the axiom dependencies of 964 declarations across 139 of the 140 modules (the 140th, `KillData`, is
  generated data with no theorems, imported only by the second tier); run 2026-12-12 — everything there depends only on `propext, Classical.choice, Quot.sound` (no `sorryAx`), with no
  exceptions: there is no `native_decide` in the main library (the separate second tier uses it).
  Coverage (`lean/COVERAGE.md`): 137 of 197 labelled results are *named* by a Lean file; under the strict rule (Lean proves
  what the paper states, no unproved hypothesis) 85 of 197 are fully formalised; the others are listed there with the missing piece.
- **Code:** Rust (`rustc -O -o NAME NAME.rs`) for the heavy computations, PARI/GP (`gp -q -f NAME.gp`)
  for primality and class-group work, and a few legacy Python 3 scripts (`sympy`, `numpy`).
### Repository provenance

Commits before v1.2 carry the author string `Vico Bonfioli` rather than `ElVec1o` (25 commits), and
three of them (`6a936b7`, `c41efee`, `3e9920d`, the v1.0 and v1.1 releases) carry
`Co-Authored-By:` trailers naming an AI assistant. The project's convention is `ElVec1o` with no AI
attribution, and the git config and every commit from v1.2 onward comply.

This history is **deliberately not rewritten.** Doing so would change every commit hash from
`6a936b7` forward, invalidating all 13 release tags, every existing clone, and any externally cited
SHA. The cost is real and outward-facing; the benefit is cosmetic compliance with a convention that
is already met going forward. Recording the discrepancy is the honest resolution.

- **Consistency:** `bash code/check_consistency.sh` recomputes every cross-file number (page count,
  coverage totals, `native_decide` site count, `sorry` count, orphan census, Lean anchor coverage)
  from the artifact and exits nonzero on any mismatch. Three external audits found drift of exactly
  this kind; the script exists so a fourth does not have to. It also compiles
  `lean/Vacuity.lean`, which discharges every hypothesis of the most exposed theorems at concrete
  models: `#print axioms` cannot see unsatisfiable hypotheses, and a theorem with contradictory
  ones passes the axiom check cleanly while proving nothing. One did, and was caught by adversarial
  review rather than by any check here.
- **Certificates:** `data/certs/lyap_refute_cofactor_ecpp.txt` is machine-readable and verifies under
  PARI with `primecertisvalid(read("data/certs/lyap_refute_cofactor_ecpp.txt"))`.
  `data/certs/immune_ecpp.txt` is a human-readable `primecertexport` dump and **cannot** be consumed that
  way; earlier versions of this README and of the file's own header said otherwise, which was wrong.
  Verify it with `gp -q -f code/immune_cert_verify.gp`, which re-proves all 68 subjects by ECPP in
  about 1.3 s. Last run: 68/68 prime, 0 failures.
- **Hunt:** `rustc -O -o NAME NAME.rs` then run; each program self-tests and prints progress.

## Data provenance

`data/` holds only what the paper cites directly.

| path | what it is | produced by |
|---|---|---|
| `data/b396915.txt` | the 251-term b-file for OEIS A396915 (plus-hits below `10^6`) | `code/plus_hits.gp`, seedless enumeration |
| `data/nearmiss_tune_best.txt` | best near-miss parameters from the tuning sweep | `code/a10_nearmiss.rs`, fixed seed recorded in the file header |
| `data/certs/immune_ecpp.txt` | ECPP certificates for the 68 immune subjects, human-readable `primecertexport` dump; verify with `gp -q -f code/immune_cert_verify.gp`, not with `primecertisvalid` | PARI/GP ECPP |
| `data/certs/lyap_refute_cofactor_ecpp.txt` | machine-readable ECPP certificate for the 141-digit cofactor refuting the Lyapunov criterion; `primecertisvalid(read(...))` consumes it | PARI/GP ECPP |

## Formalization status

`lean/COVERAGE.md` is the full paper-number-to-declaration map and is the authority; it is checked
against the build by `code/check_consistency.sh` at every push. Summary:

| paper result | Lean | status |
|---|---|---|
| `thm:barrier`, `prop:close59` (the barrier `\|P∪Q\| ≥ 60`) | `Erdos307.Barrier`, `Erdos307.Closed` | VERIFIED |
| `prop:pairlocal` (no congruence kill on the pair sector) | `Erdos307.PairLocal`, `PairLocalCount` | VERIFIED |
| reciprocity certificate soundness | `Erdos307.Certificate` | VERIFIED |
| pair-sector finiteness, `T(R) ≠ 2` | `Erdos307.PairSector` | VERIFIED |
| `prop:tailbound` (quadratic, discriminant, bounds; and the `α = 1` maximum) | `Erdos307.TailBound`, `Erdos307.TailQuadratic` | VERIFIED |
| `prop:twosided`, `prop:lyapshape` (exclusion of one-sided and `σ`-only arguments) | `Erdos307.Exclusions` | VERIFIED |
| `prop:oddsector` (odd sectors keep 2 only when `ω(d)` is odd) | `Erdos307.OddSector` | VERIFIED |
| `prop:ppninherit` (the ten-factor primary pseudoperfect number extends by neither one nor two primes; Erdős #313) | `Erdos307.PPNInherit`, `Erdos307.PrattN10`, `Erdos307.Pratt` | VERIFIED |
| `prop:pairclosed` (the level-60 pair sector is empty; algebraic core, finite check in `code/pairsector_close.rs`) | `Erdos307.PairClosed`; V2 end to end: `Erdos307.Computational.PairNative.pair_sector_empty` (one `native_decide`) | VERIFIED (core), V2 (finite check) |
| `cor:splitexact` (the single-tail criterion is exact; every split has `|T|` odd) | `Erdos307.SplitExact` | VERIFIED |
| `prop:level60closed` (level 60 is empty: pair sector by mass, single-tail sector by identity, no factorisation) | computations `code/splitmitm/stageA2.rs` with `stageA2_exact.rs` (the older `split_mitm.rs` had incomplete windows), `code/qsieve/q_sieve.rs`, `q_sieve2.rs`; Lean reduction `Erdos307.Level60Sectors`, `KillSearch`, `JacobiAlg`, `QSieveLemmas`; V2 tier `Computational/PairNative`, `KillNative`, `QSieveBase`, `QSChunk/C00`-`C36`, `QSieveFinal` (`erdos307_sixtyone_of_stageA`) | VERIFIED at tier V2 modulo one named statement, Stage A (`StageAList`, computed twice, not in Lean) |
| `cor:level61bound` (barrier sharpened to `\|P\cup Q\| >= 61`, `min(prod P, prod Q) > 5.89e58`; assembly `Erdos307.Sixtyone`) | `Erdos307.Sixtyone` | VERIFIED (assembly) |
| `prop:splitsieve` (split sieve for single-tail families; the `q`-free criterion and the parity law) | `Erdos307.SplitSieve` | VERIFIED |
| `prop:sector42` (algebraic half) | `Erdos307.Sector42` | PROVED ⭐ (enumeration not formalizable at 3.7×10¹⁰ leaves) |
| `lem:swdirect` (diagonalisation core) | `Erdos307.SWDirect` | PROVED ⭐ (Siegel–Walfisz absent from Mathlib) |
| `lem:charcancelunif` (constant analysis) | `Erdos307.CharCancel` | PROVED ⭐ (Halász, zero-free region) |
| `cor:a9rate` (sieve optimum) | `Erdos307.SieveBalance` | PROVED ⭐ (as above) |
| `lem:deficit` (algebraic core) | `Erdos307.Deficit` | PROVED ⭐ (four analytic inputs) |
| `prop:condrate` / `thm:a9` (detector steps) | `Erdos307.CondRate` | PROVED ⭐ (Halász, Siegel–Walfisz) |

`lake env lean Check.lean` probes 964 declarations across 139 of the 140 modules (all but the data module `KillData`;
run 2026-12-12); all depend only on
`propext, Classical.choice, Quot.sound`, with zero `sorry`. Six atoms carry formalization debt (⭐);
five of the six have their non-analytic core machine-checked, and what remains under all of them is
four classical theorems (Siegel–Walfisz, Siegel, the zero-free region for Dirichlet `L`-functions,
Halász) which are formalized neither in Mathlib nor in `PrimeNumberTheoremAnd`.

**Tier V2.** `lean/Erdos307/Computational/` and `lean/QNative/` are not imported by the main library and are not probed by `Check.lean`. They hold the compiled evaluations of the level-60 closure; each `native_decide` adds one axiom (`Erdos307.<name>._native.native_decide.ax_1_1`), 39 in all (the pair sector, the kill stage, 37 q-sieve chunks), listed by `lake env lean Erdos307/Computational/Check.lean`. `QNative` is built with `precompileModules` so that these evaluations run as native code. The q-sieve and pair-sector programs in the V2 tier are independent Lean implementations of the Rust ones.

## Reproduction

`bash code/reproduce.sh` regenerates everything the paper cites, in order, and exits nonzero on any
mismatch. Toolchain: PARI/GP, `rustc` (release, `-O`), Python 3, Lean/mathlib `v4.30.0`.
Expected runtime about 12 minutes in the default `quick` mode. `bash code/reproduce.sh full` adds the
22-minute `d = 42` phase-1 enumeration. Two computations are deliberately not in either mode and are
stated as not-run in the paper: the pair-sector rho stage, and `ω(e) = 56` at `d = 47058`
(4.4 × 10¹¹ sets).

## Status and citation

Erdős #307 remains open. This note contributes the bridge, the machine-checked barrier, the structural
classification of the obstruction, and the precise location of the problem against solved neighbours.
Please cite the note when referring to these results.
