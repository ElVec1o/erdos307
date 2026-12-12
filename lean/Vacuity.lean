import Erdos307.CompleteSums
import Erdos307

/-!
# Non-vacuity witnesses

`#print axioms` cannot see whether a theorem's hypotheses are satisfiable. A theorem with
contradictory hypotheses proves everything, reports the three standard axioms, and passes
`Check.lean` cleanly. One did: `sum_char_twist_inv_eq_zero` carried `∀ g, χ g * χ g = 1` together
with `χ t = 0`, which force `1 = 0`, so the target ring was trivial and the statement proved the sum
equals anything at all. It was caught by adversarial review, not by any check in this repository.

This file closes that hole for the theorems most exposed to it. For each, a **witness**: a concrete
instantiation in which every hypothesis is discharged. If the file compiles, those hypotheses are
satisfiable, so the theorems are not vacuous. That is the exact converse of the failure above, and
it is a proof rather than a heuristic.

Coverage is deliberately partial and the criterion is stated: a theorem is witnessed here if its
hypotheses are numerous or could plausibly conflict, in particular if they mix an equation to `0`
with a unit or invertibility assumption, which is the shape that failed. Theorems whose hypotheses
are a single positivity or membership condition are omitted.

One witness is worth reading on its own account. `two_roots_quadratic` is stated over an arbitrary
field, and over `ℚ` or `ℝ` its hypotheses are **unsatisfiable**: `2s² + 1 = 0` has no real solution.
Read at those fields it is a vacuous theorem. It has content only in characteristic where `-1/2` is
a square, and the witness below is `ZMod 11`, where `s = 4` works since `2·16 + 1 = 33 ≡ 0`.
-/

namespace Erdos307.Vacuity

open Erdos307

/-! Each witness instantiates a theorem at a concrete model and discharges **every** hypothesis.
If it elaborates, those hypotheses are jointly satisfiable. The `True` conclusion is deliberate:
what is being tested is the hypotheses, not the conclusion. -/

example : True := by
  have := sum_char_twist_inv (G := Multiplicative (ZMod 2)) (M := ℚ) 1
    (fun _ => by norm_num) (fun _ => (1 : ℚ)) 1
  trivial

example : True := by
  have := quadratic_inv (G := Multiplicative (ZMod 2)) (M := ℚ) 1 (fun _ => by norm_num) 1
  trivial

/-- **The witness that matters.** Over `ℚ` or `ℝ` the hypothesis `2s² + 1 = 0` is *unsatisfiable*,
so at those fields `two_roots_quadratic` is vacuous. It has content only where `-1/2` is a square:
in `ZMod 11`, `s = 4` gives `2·16 + 1 = 33 ≡ 0`. -/
example : True := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have := two_roots_quadratic (F := ZMod 11) (s₀ := 4) (s := 4) (by decide +revert) (by decide +revert) (by decide +revert)
  trivial

example : True := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have := two_roots (F := ZMod 11) (c := 9) (s₀ := 3) (s := 3) (by decide +revert) (by decide +revert)
  trivial

example : True := by
  have := regime_one_second (ℓ := 7) (B := 3) (D := 0) (N := 3) (α := 5)
    (by decide) (by decide) (by decide)
  trivial

example : True := by
  have := collapse_identity (A := 6) (B := 2) (D := 1) (m := 0) (u := 1) (x := 1) (y := 1)
    (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := frame_cycle (M := 1) (N := 1) (Md := 0) (Nd := 0) (p := 1) (q := 1) (Δ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := frame_solve (M := 1) (N := 1) (Md := 0) (Nd := 0) (p := 1) (q := 1) (Δ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := eps_eq_zero_of_identity (AP := 1) (AQ := 1) (eP := 0) (eQ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := cycle_bound_max (a := 1) (x := 1) (y := 1) (sa := 1) (s := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := oneprime_mass_bound (sM := 1) (sN := 1) (u := 0) (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := oneprime_mass_identity (M := 1) (N := 1) (Md := 0) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := oneprime_forced (M := 1) (N := 1) (Md := 0) (Nd := 1) (p := 1)
    (by norm_num) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := coprime_loss (l := 2) (e := 4) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := loss_antitone (x := 2) (y := 3) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := regime_one_collapse (ℓ := 7) (A := 3) (B := 3) (N := 3) (D := 0)
    (by decide) (by decide) (by decide)
  trivial

example : True := by
  have := regime_three_count (ℓ := 5) (count := 1) (bdry := 0) (S1 := 0) (S2 := 0) (Sq := -1)
    ⟨rfl, rfl⟩ (Or.inl rfl) (by norm_num)
  trivial

example : True := by
  have := mixed_member_mod16 (k := 1) (kd := 1) (Sk := 1) (b := 3) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := even_member_mod16 (k := 1) (kd := 1) (Sk := 1) (by norm_num) (by norm_num)
  trivial

example : True := by
  have := deg_drop_of_terms (d := 3) (dp := 1) (dterm := 2) (by norm_num) (by norm_num)
  trivial

/-- **The level barrier is not vacuous.** `admissible_extends` and `level_enumeration_terminates`
assume a finite set of primes of mass `> 2`, which is exactly the hypothesis the barrier says needs
`59` primes. The first `59` primes realise it: `∑_{i<59} 1/p_i = N59/P59 = 2.00235… > 2`. The image
of `range 59` under `Nat.nth Nat.Prime` is the witnessing `Finset`, and the sum transfers because
`Nat.nth Nat.Prime` is injective on an infinite predicate. -/
example : True := by
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOf_prime
  have hsum : ∑ p ∈ (Finset.range 59).image (Nat.nth Nat.Prime), (p : ℚ)⁻¹
      = (N59 : ℚ) / (P59 : ℚ) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact sum_first59
  have h2 : (2 : ℚ) < ∑ p ∈ (Finset.range 59).image (Nat.nth Nat.Prime), (p : ℚ)⁻¹ := by
    rw [hsum]; unfold N59 P59; norm_num
  have := admissible_extends
    (U := (Finset.range 59).image (Nat.nth Nat.Prime))
    (fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.prime_nth_prime i) h2 10
  trivial

/-- **A genuine Pythagorean pair.** `tail_finite` carries seven hypotheses including two square
conditions on the same `q`, which is exactly the shape that could conflict silently. The base
`D = 1`, `N = 7` (so `A = 9`, `B = 5`) with `q = 7` realises all of them: `9·7 + 1 = 64 = 8²` and
`5·7 + 1 = 36 = 6²`, with `x + y = 14 = 7·2` and `x - y = 2`. Its conclusion `q ≤ 4N` reads
`7 ≤ 28`, and this is the same base whose Pell orbit is stepped out in `code/tailbound.gp`, where
every later term is composite. -/
example : True := by
  have := tail_finite (D := 1) (N := 7) (q := 7) (m := 2) (c := 2) (x := 8) (y := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  trivial


/-! ### `prop:localcomplete`'s complete sums are not vacuous -/

/-- The hypotheses of `sum_quadraticChar_quadratic` are jointly satisfiable: `F = ZMod 5` has odd
characteristic, and `a = c = d = 1`, `b = 0` gives `a*d = 1 ≠ 0 = b*c`. So the evaluation
`∑_q χ((aq+b)(cq+d)) = -χ(ac)` is asserted about a nonempty set of data. -/
example : True := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hne : (1 : ZMod 5) * 1 ≠ 0 * 1 := by norm_num
  have := Erdos307.sum_quadraticChar_quadratic (F := ZMod 5) hchar
    (a := 1) (b := 0) (c := 1) (d := 1) one_ne_zero one_ne_zero hne
  trivial

/-! ### lean_work5 (2026-12-12): witnesses for the new files

Not witnessable, by design: the hypotheses that involve a `61`-prime solution (`L61SideLemmas`,
`l61cf_c_dichotomy`, `CFNoConvergent`), a co-ladder or protected half-plane pair (`coladder_card`,
`coladder_k_pos`, `halfplane_card`: empty below `Π₅₉` by the barrier) and the family of `prop:family`
(`N₀' = 2N₀ − 1` with `N₀ − 1` prime needs `ω(N₀) ≥ 58`). Those theorems are conditional statements
about objects that may not exist; that is their content. The witnesses below cover the others. -/

/-- `massbound`: `M = 30 = 2·3·5` on the line `M' = M + 1` (`e = c = 1`), `m = 6`, `σ(6) = 5/6 < 1`. -/
example : True := by
  have := massbound (N := {2}) (P := 3) (p := 5) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (fun q hq => by simp at hq; subst hq; norm_num) (e := 1) (c := 1) (by decide) (by decide)
  trivial

/-- `l61cf_c_core` (over `ℝ`): `g = h = 1`, `g' = 5/3`, `h' = 1/2`, `u = 9`, `v = 16`, `S = 13/6`,
`Δ = 5/6`: `5/3·9 + 1 = 16`, `1/2·16 + 1 = 9`, `Δ² = S² − 4`, `16 ≤ 2.01·9`, `6.3 < 16·5/6`. -/
example : True := by
  have := l61cf_c_core (g := (1 : ℝ)) (h := 1) (gd := 5 / 3) (hd := 1 / 2) (u := 9) (v := 16)
    (S := 13 / 6) (Δ := 5 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  trivial

example : True := by
  have := l61cf_c_u_le (g := (1 : ℝ)) (h := 1) (u := 9) (v := 16) (Δ := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := l61cf_c_legendre (hd := 1) (h := 1) (by norm_num) (by norm_num) (r := 1) (by norm_num)
  trivial

/-- `chain_of_ppn` at `a = 6`; `crt_unique` at `M = 1`; `gap_cross` at `M = 6` (`6' = 6 − 1`), `N = 5`. -/
example : True := by
  have := chain_of_ppn (A := {2, 3}) (by decide) (by decide)
  have := crt_unique (z := 0) (z0 := 0) (M := 1) (by norm_num) le_rfl one_pos le_rfl one_pos
  have := gap_cross (M := {2, 3}) (N := {5}) (by decide) (α := 1) (β := -4) (by decide) (by decide)
  trivial


/-! ### 2026-12-12 (lean_work6): side exclusions, sharp barrier, cor:kdetermined.
Not witnessable by design: theorems about 61-prime solutions (`l61_caseI_core`, `l61_zmax_*`, `caseI_split`,
`two_large_rest`, `l61_mass_A_gt`, `sidePartI_five`, the `l61_no_side_*_of` reductions), the sharp barrier over
solutions (`erdos307_barrier_sharp`, `erdos307_close59_sharp`, `min_side_sq_gen`), and `kdetermined_full`
(a rung pair `a < b` of mass `< 5/2`; none exists with `a, b ≤ 3000`, GP; the paper's statement is about
hypothetical pairs). The named hypotheses `SidePartI/II/III k`, `SideElevenPart*` are universally
quantified statements about such solutions. -/

/-- `h_dec`, `h_inc` at `a = p = b = 1`; `sum_le_of_swap` with `Y = T`; `k_confined` at `s = t = 1`, `k = 0`;
`prune5` at `(3, 5, 7)`; `dprod_le_swap` with `Y = T = T₂₁`. -/
example : True := by
  have := h_dec (a := (1 : ℝ)) (p := 1) (l := 1) one_pos le_rfl le_rfl
  have := h_inc (p := (1 : ℝ)) (b := 1) (l := 1) one_pos le_rfl le_rfl
  have := sum_le_of_swap (Y := ({1} : Finset ℕ)) (T := {1}) (fun _ => (0 : ℝ)) 0 rfl
    (by simp) (by simp)
  have := k_confined (s := 1) (t := 1) (k := 0) one_pos le_rfl (by norm_num) (by norm_num)
  have := prune5 (a := 3) (b := 5) (c := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have := dprod_le_swap (Y := T21s) (T := T21s) (tl := 281) rfl
    (fun t ht => (T21s_prime t ht).pos) (fun t ht => (T21s_prime t ht).pos) (by simp) T21s_le
    (by norm_num) le_rfl
  have := side_cases {2} {3} 2
  trivial

/-! ### 2026-12-12 (lean_work7): strict upgrades.
Not witnessable by design (hypotheses are a solution, a Pythagorean pair, a divisibility relaxation, or
`σ(n') ≥ σ(n) > 1`, all of which the theorems themselves push above `Π₅₉`): `emptytest_mass`, `emptytest_sharp`,
`divrelax_sharp`, `qr_solution`, `maxbound`, `maxbound_identity`, `ua_refuted_by_solution`, `ladder_finite`,
`rhobarrier_sharp`, `structure_full`; `emptytest_support`, `splitdisc_minus_obstruction` and `liveslot_full`
have satisfiable hypotheses only at large or special supports. Discharged here: the hypothesis of `cor:ua`
(`ad` is a derivative on squarefree numbers), `band_unbounded` at `n = 60`, the two counterexamples to the
printed `prop:levelstructure`, `splitdisc_backward` at `N = 2` (`a, b = 2, 1`), `maxbound_real` at
`q = 2, a₀ = b = D = 1, N = 2`, `levelstructure` at `c = 1/3`, `U = {3}`. -/

example : True := by
  have := ad_deriv
  have := band_unbounded (n := 60) le_rfl 0
  have := levelstructure_counter_forced
  have := levelstructure_counter_max
  have := splitdisc_backward (N := 2) (Nd := 5) (d := 1) (s := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have := maxbound_real (q := 2) (a0 := 1) (b := 1) (D := 1) (N := 2) (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num) (Or.inl rfl)
  have := levelstructure (c := 1 / 3) (U := {3}) (by norm_num) (by intro p hp; simp at hp; subst hp; norm_num)
    (by norm_num) (by intro m hm; simp at hm; subst hm; simp [TR])
  trivial

/-! ### 2026-12-12 (lean_work8).
Not witnessable by design (a solution, a Pythagorean tail pair or a co-ladder point, all pushed above `Π₅₉` by the
theorems themselves; or a line member, a coprime-variant solution): `window_full`, `barthreshold_full`,
`lyapbarrier_two`, `coprime60_full`, `lvl60factor_full`, `tailbound_full`, `coladder_ab`, `coladder_compare`,
`sectorbarrier_two`, `second_barrier`. Discharged here: `cost_full` at `a = 21`, `r = 1/3`, `n = 4` (the
counterexample instance), `threethirteen_primes` at `B = {2, 3}` (`β = 6`), the witnesses of
`prop:sectorbarrier`, `tail59`, `barthreshold_table`. -/

example : True := by
  obtain ⟨hsq, had, hr, hmin, -, -⟩ := cost_counter
  have := cost_full (a := 21) hsq (r := 1 / 3) (by norm_num) (by rw [hr]) hmin
  have := threethirteen_primes (B := {2, 3}) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    (by unfold dprod; decide)
  have := sectorbarrier_witnesses
  have := tail59
  have := barthreshold_table
  trivial

end Erdos307.Vacuity
