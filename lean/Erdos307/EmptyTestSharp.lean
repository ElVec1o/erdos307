import Erdos307.BarrierSharp
import Erdos307.Pythagorean
import Erdos307.Divisibility
import Erdos307.Injective

/-!
# The single-integer test, the split discriminant and the divisibility relaxation, as stated

Completes three statements whose earlier Lean anchors proved only a part (strict calibration of
2026-12-12):

* `cor:emptytest` (`emptytest_mass`, `emptytest_sharp`, `emptytest_no_small`): a Pythagorean pair
  (disjoint prime sets `A, B`, `a = ∏A`, `b = ∏B`, `(ab)' = a² + b²`) has
  `σ(A) + σ(B) = a/b + b/a ≥ 2`, at least `59` primes, and `N = ab ≥ Π₅₉ > 7.9·10¹¹²`; and no
  squarefree `N < 10¹¹²` has `N'² - 4N²` a perfect square. The last statement needs no converse
  (Bado's): a square is `≥ 0`, so `N' ≥ 2N`, which is the mass bound for the support of `N`. The
  hypothesis `ω(N) ≥ 2` of the paper is not needed. Here `N'` is `ad N = ∑_{p ∣ N} N/p`, the
  arithmetic derivative of a squarefree `N`.
* `prop:splitdisc` (`splitdisc_forward`, `splitdisc_backward`, `splitdisc_minus_obstruction`,
  `splitdisc_char_two`): the identity is `Pythagorean.split_identity`; here the equivalence "`N` is
  the product of a pair with `a² + b² = N'` iff `N' - 2N = d²` and `N' + 2N = s²`, with
  `a, b = (s ± d)/2`", the obstruction carried by the minus factor (`N' - 2N` a square forces
  `N ≥ Π₅₉`, so none below `2·10⁵`), and the characteristic-2 degeneration. The empirical counts of
  the statement (`103,596` squarefree `N < 2·10⁵`, and `114` with `N' + 2N` a square) are not
  formalised.
* `prop:divrelax` (`divrelax_sharp`): for disjoint nonempty prime sets with `∏Q ∣ D(P)` and
  `∏P ∣ D(Q)`: `σ(P)σ(Q) ≥ 1`, `σ(P) + σ(Q) ≥ 2`, `|P ∪ Q| ≥ 59`, and
  `(∏P)², (∏Q)² ≥ Π₅₉/T₅₉`, so `∏P, ∏Q > 2.09·10⁵⁶`. The paper's `|P ∪ Q| ≥ 60` is NOT proved and
  does not follow from its proof (the step to `60` is the exhaustive search of `prop:close59`, which
  uses the equalities); nonemptiness is needed (for `P = ∅` both divisibilities hold trivially).

Paper: Corollary `cor:emptytest`, Proposition `prop:splitdisc`, Proposition `prop:divrelax`.
-/

namespace Erdos307

open Finset

/-- `Π₅₉ > 7.9·10¹¹²` (and so `> 10¹¹²`). -/
lemma P59_gt79 : (79 * 10 ^ 111 : ℚ) < (P59 : ℚ) := by unfold P59; norm_num

/-- Mass `N' ≥ 2N` on a prime support forces `59` primes and `N ≥ Π₅₉`. -/
theorem dprod_ge_P59_of_mass {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (h : 2 * dprod U ≤ csum U) : 59 ≤ U.card ∧ (P59 : ℚ) ≤ (dprod U : ℚ) := by
  have hd : (0 : ℚ) < (dprod U : ℚ) := by exact_mod_cast dprod_pos hU
  have hm : (2 : ℚ) ≤ ∑ p ∈ U, (p : ℚ)⁻¹ := by
    rw [recipSum_eq U hU, le_div_iff₀ hd]
    exact_mod_cast h
  have hc := card_ge_59_of_recipSum_ge_two hU hm
  have hP := dprod_ge_first hU hc
  rw [prod_first59] at hP
  exact ⟨hc, hP⟩

/-! ### `cor:emptytest` -/

/-- **`cor:emptytest`, the mass.** For a Pythagorean pair on disjoint prime sets,
`σ(A) + σ(B) = a/b + b/a ≥ 2`. -/
theorem emptytest_mass {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime)
    (hdisj : Disjoint A B) (hpyth : csum (A ∪ B) = dprod A ^ 2 + dprod B ^ 2) :
    (∑ p ∈ A, (p : ℚ)⁻¹) + (∑ q ∈ B, (q : ℚ)⁻¹)
        = (dprod A : ℚ) / (dprod B : ℚ) + (dprod B : ℚ) / (dprod A : ℚ) ∧
      (2 : ℚ) ≤ (∑ p ∈ A, (p : ℚ)⁻¹) + (∑ q ∈ B, (q : ℚ)⁻¹) := by
  have hU : ∀ r ∈ A ∪ B, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hA r h
    · exact hB r h
  have ha : (0 : ℚ) < (dprod A : ℚ) := by exact_mod_cast dprod_pos hA
  have hb : (0 : ℚ) < (dprod B : ℚ) := by exact_mod_cast dprod_pos hB
  have hdu : dprod (A ∪ B) = dprod A * dprod B := by
    unfold dprod; exact Finset.prod_union hdisj
  have hsum : (∑ p ∈ A, (p : ℚ)⁻¹) + (∑ q ∈ B, (q : ℚ)⁻¹)
      = ((dprod A : ℚ) ^ 2 + (dprod B : ℚ) ^ 2) / ((dprod A : ℚ) * (dprod B : ℚ)) := by
    rw [← Finset.sum_union hdisj, recipSum_eq _ hU, hpyth, hdu]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [hsum]; field_simp
  · rw [hsum]; exact mass_ge_two_of_pythagorean ha hb

/-- **`cor:emptytest`, the size.** A Pythagorean pair carries at least `59` primes and
`N = ab ≥ Π₅₉ > 7.9·10¹¹²`. -/
theorem emptytest_sharp {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime)
    (hdisj : Disjoint A B) (hpyth : csum (A ∪ B) = dprod A ^ 2 + dprod B ^ 2) :
    59 ≤ (A ∪ B).card ∧ (P59 : ℚ) ≤ ((dprod A * dprod B : ℕ) : ℚ) ∧
      (79 * 10 ^ 111 : ℚ) < (P59 : ℚ) := by
  have hU : ∀ r ∈ A ∪ B, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hA r h
    · exact hB r h
  have hdu : dprod (A ∪ B) = dprod A * dprod B := by
    unfold dprod; exact Finset.prod_union hdisj
  have hmass : 2 * dprod (A ∪ B) ≤ csum (A ∪ B) := by
    rw [hpyth, hdu]
    have : 2 * (dprod A * dprod B) ≤ dprod A ^ 2 + dprod B ^ 2 := by
      nlinarith [sq_nonneg ((dprod A : ℤ) - dprod B)]
    exact this
  obtain ⟨hc, hP⟩ := dprod_ge_P59_of_mass hU hmass
  rw [hdu] at hP
  exact ⟨hc, hP, P59_gt79⟩

/-- **The test on a support.** If `N = ∏U` (`U` a set of primes) has `N'² - 4N²` a perfect square,
then `N' ≥ 2N`, so `|U| ≥ 59` and `N ≥ Π₅₉ > 10¹¹²`. No converse is used. -/
theorem emptytest_support {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) {m : ℤ}
    (hsq : (csum U : ℤ) ^ 2 - 4 * (dprod U : ℤ) ^ 2 = m ^ 2) :
    59 ≤ U.card ∧ (10 ^ 112 : ℚ) < (dprod U : ℚ) := by
  have hmass : 2 * dprod U ≤ csum U := by
    have h1 : (2 * (dprod U : ℤ)) ^ 2 ≤ (csum U : ℤ) ^ 2 := by nlinarith [sq_nonneg m]
    have hc0 : (0 : ℤ) ≤ (csum U : ℤ) := by positivity
    have hd0 : (0 : ℤ) ≤ (dprod U : ℤ) := by positivity
    have h2 : 2 * (dprod U : ℤ) ≤ (csum U : ℤ) := by
      by_contra hlt; push Not at hlt
      nlinarith
    exact_mod_cast h2
  obtain ⟨hc, hP⟩ := dprod_ge_P59_of_mass hU hmass
  refine ⟨hc, ?_⟩
  have := P59_gt79
  linarith

/-- **`cor:emptytest`, the conclusion.** No squarefree `N < 10¹¹²` has `N'² - 4N²` a perfect square
(`N' = ad N`, the arithmetic derivative of the squarefree `N`). In particular none below `2·10⁵`:
the empirical "`0` of `103,596`" of `prop:pyth` is a theorem. -/
theorem emptytest_no_small {N : ℕ} (hN : Squarefree N) (hlt : N < 10 ^ 112) (m : ℤ) :
    (ad N : ℤ) ^ 2 - 4 * (N : ℤ) ^ 2 ≠ m ^ 2 := by
  intro hsq
  have hU : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdp : dprod N.primeFactors = N := dprod_primeFactors hN
  have h := emptytest_support hU (m := m) (by rw [hdp]; exact hsq)
  rw [hdp] at h
  have : (N : ℚ) < 10 ^ 112 := by exact_mod_cast hlt
  linarith [h.2]

/-! ### `prop:splitdisc` -/

/-- **`prop:splitdisc`, forward.** A pair with `ab = N`, `a² + b² = N'` makes both factors squares:
`N' - 2N = (a - b)²`, `N' + 2N = (a + b)²`; their product is `N'² - 4N²`. -/
theorem splitdisc_forward {N Nd a b : ℤ} (hab : a * b = N) (hd : a ^ 2 + b ^ 2 = Nd) :
    Nd - 2 * N = (a - b) ^ 2 ∧ Nd + 2 * N = (a + b) ^ 2 ∧
      (Nd - 2 * N) * (Nd + 2 * N) = Nd ^ 2 - 4 * N ^ 2 := by
  subst hab; subst hd
  refine ⟨by ring, by ring, by ring⟩

/-- **`prop:splitdisc`, backward.** If `N > 0`, `N' - 2N = d²` and `N' + 2N = s²` (`d, s ≥ 0`), then
`a = (s + d)/2`, `b = (s - d)/2` are positive integers with `ab = N` and `a² + b² = N'`. -/
theorem splitdisc_backward {N Nd d s : ℤ} (hN : 0 < N) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s)
    (h1 : Nd - 2 * N = d ^ 2) (h2 : Nd + 2 * N = s ^ 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a * b = N ∧ a ^ 2 + b ^ 2 = Nd ∧ 2 * a = s + d ∧ 2 * b = s - d := by
  have hprod : (s - d) * (s + d) = 2 * (2 * N) := by linear_combination h1 - h2
  have hsd : d < s := by nlinarith
  have hev : Even ((s - d) * (s + d)) := ⟨2 * N, by rw [hprod]; ring⟩
  have hev2 : Even (s + d) := by
    rcases Int.even_mul.mp hev with ⟨r, hr⟩ | h
    · exact ⟨r + d, by linarith⟩
    · exact h
  obtain ⟨r, hr⟩ := hev2
  have hs : s = r + r - d := by linarith
  subst hs
  refine ⟨r, r - d, by linarith, by linarith, ?_, ?_, by ring, by ring⟩
  · have h4 : 4 * (r * (r - d)) = 4 * N := by linear_combination h1 - h2
    exact Int.eq_of_mul_eq_mul_left (by norm_num) h4
  · have h4 : 2 * (r ^ 2 + (r - d) ^ 2) = 2 * Nd := by linear_combination -h1 - h2
    exact Int.eq_of_mul_eq_mul_left (by norm_num) h4

/-- **`prop:splitdisc`, the obstruction.** If `N' - 2N` is a square for `N = ∏U` (`U` a set of
primes), then `σ(N) ≥ 2`, `|U| ≥ 59` and `N ≥ Π₅₉`; so no squarefree `N < 2·10⁵` has `N' - 2N` a
square. -/
theorem splitdisc_minus_obstruction {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) {d : ℤ}
    (h : (csum U : ℤ) - 2 * (dprod U : ℤ) = d ^ 2) :
    59 ≤ U.card ∧ (P59 : ℚ) ≤ (dprod U : ℚ) := by
  have hmass : 2 * dprod U ≤ csum U := by
    have : 2 * (dprod U : ℤ) ≤ (csum U : ℤ) := by nlinarith [sq_nonneg d]
    exact_mod_cast this
  exact dprod_ge_P59_of_mass hU hmass

theorem splitdisc_minus_no_small {N : ℕ} (hN : Squarefree N) (hlt : N < 2 * 10 ^ 5) (d : ℤ) :
    (ad N : ℤ) - 2 * (N : ℤ) ≠ d ^ 2 := by
  intro h
  have hU : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdp : dprod N.primeFactors = N := dprod_primeFactors hN
  have h' := splitdisc_minus_obstruction hU (d := d) (by rw [hdp]; exact h)
  rw [hdp] at h'
  have h1 := P59_gt79
  have h2 : (N : ℚ) < 2 * 10 ^ 5 := by exact_mod_cast hlt
  linarith [h'.2]

/-- **`prop:splitdisc`, characteristic `2`.** There `a - b = a + b` and `N' - 2N = N' + 2N = N'`: the
two factors coincide and the criterion is the single condition `(a + b)² = N'`. -/
theorem splitdisc_char_two {R : Type*} [CommRing R] [CharP R 2] (a b N Nd : R) :
    a - b = a + b ∧ Nd - 2 * N = Nd ∧ Nd + 2 * N = Nd := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, CharTwo.neg_eq]
  · rw [h2]; ring
  · rw [h2]; ring

/-! ### `prop:divrelax` -/

/-- **`prop:divrelax`, over prime sets.** Disjoint nonempty prime sets with `∏Q ∣ D(P)` and
`∏P ∣ D(Q)` have `σ(P)σ(Q) ≥ 1`, `σ(P) + σ(Q) ≥ 2`, `|P ∪ Q| ≥ 59`, and both
`(∏P)², (∏Q)² ≥ Π₅₉/T₅₉`, hence `∏P, ∏Q > 2.09·10⁵⁶` (the bounds of `thm:barrier`). -/
theorem divrelax_sharp {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hdisj : Disjoint P Q) (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (h1 : dprod Q ∣ csum P) (h2 : dprod P ∣ csum Q) :
    1 ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ∧
      2 ≤ (∑ p ∈ P, (p : ℚ)⁻¹) + (∑ q ∈ Q, (q : ℚ)⁻¹) ∧
      59 ≤ (P ∪ Q).card ∧ C59s ≤ (dprod P : ℚ) ^ 2 ∧ C59s ≤ (dprod Q : ℚ) ^ 2 ∧
      (209 * 10 ^ 54 : ℚ) < (dprod P : ℚ) ∧ (209 * 10 ^ 54 : ℚ) < (dprod Q : ℚ) := by
  have hdP : (0 : ℚ) < (dprod P : ℚ) := by exact_mod_cast dprod_pos hP
  have hdQ : (0 : ℚ) < (dprod Q : ℚ) := by exact_mod_cast dprod_pos hQ
  have hsP : 0 < ∑ p ∈ P, (p : ℚ)⁻¹ :=
    Finset.sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast (hP p hp).pos)) hPne
  have hsQ : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹ :=
    Finset.sum_pos (fun q hq => inv_pos.mpr (by exact_mod_cast (hQ q hq).pos)) hQne
  have hcP : (csum P : ℚ) = (∑ p ∈ P, (p : ℚ)⁻¹) * (dprod P : ℚ) := by
    rw [recipSum_eq P hP]; field_simp
  have hcQ : (csum Q : ℚ) = (∑ q ∈ Q, (q : ℚ)⁻¹) * (dprod Q : ℚ) := by
    rw [recipSum_eq Q hQ]; field_simp
  have hcPpos : 0 < csum P := by
    have : (0 : ℚ) < (csum P : ℚ) := by rw [hcP]; positivity
    exact_mod_cast this
  have hcQpos : 0 < csum Q := by
    have : (0 : ℚ) < (csum Q : ℚ) := by rw [hcQ]; positivity
    exact_mod_cast this
  have hle1 : (dprod Q : ℚ) ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (dprod P : ℚ) := by
    rw [← hcP]; exact_mod_cast Nat.le_of_dvd hcPpos h1
  have hle2 : (dprod P : ℚ) ≤ (∑ q ∈ Q, (q : ℚ)⁻¹) * (dprod Q : ℚ) := by
    rw [← hcQ]; exact_mod_cast Nat.le_of_dvd hcQpos h2
  set sP := ∑ p ∈ P, (p : ℚ)⁻¹ with hsPdef
  set sQ := ∑ q ∈ Q, (q : ℚ)⁻¹ with hsQdef
  have hprod := mass_prod_ge_one_of_le hdP hdQ hle1 hle2
  have hsum := mass_sum_ge_two_of_prod hsP hsQ hprod
  have hU : ∀ r ∈ P ∪ Q, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hP r h
    · exact hQ r h
  have hTsplit : (∑ r ∈ P ∪ Q, (r : ℚ)⁻¹) = sP + sQ := Finset.sum_union hdisj
  have hcard : 59 ≤ (P ∪ Q).card :=
    card_ge_59_of_recipSum_ge_two hU (by rw [hTsplit]; exact hsum)
  have hc0 : (0 : ℚ) ≤ C59s := by unfold C59s; positivity
  have hratio := ratio_of_extremal hU hc0 (hmono59s _ hcard)
  rw [hTsplit] at hratio
  have hR : (dprod (P ∪ Q) : ℚ) = (dprod P : ℚ) * (dprod Q : ℚ) := by
    unfold dprod; rw [Finset.prod_union hdisj]; push_cast; ring
  rw [hR] at hratio
  have hT : 0 < sP + sQ := by linarith
  have kP : C59s ≤ (dprod P : ℚ) ^ 2 := by
    have h3 : (dprod P : ℚ) * (dprod Q : ℚ) ≤ sP * (dprod P : ℚ) ^ 2 := by nlinarith
    have h4 : C59s * (sP + sQ) ≤ (dprod P : ℚ) ^ 2 * (sP + sQ) := by
      nlinarith [sq_nonneg (dprod P : ℚ)]
    exact le_of_mul_le_mul_right h4 hT
  have kQ : C59s ≤ (dprod Q : ℚ) ^ 2 := by
    have h3 : (dprod P : ℚ) * (dprod Q : ℚ) ≤ sQ * (dprod Q : ℚ) ^ 2 := by nlinarith
    have h4 : C59s * (sP + sQ) ≤ (dprod Q : ℚ) ^ 2 * (sP + sQ) := by
      nlinarith [sq_nonneg (dprod Q : ℚ)]
    exact le_of_mul_le_mul_right h4 hT
  have hlt : (209 * 10 ^ 54 : ℚ) ^ 2 < C59s := by unfold C59s P59 N59; norm_num
  have hsq : ∀ x : ℚ, 0 ≤ x → C59s ≤ x ^ 2 → (209 * 10 ^ 54 : ℚ) < x := fun x hx h => by
    by_contra hle; push Not at hle
    have : x ^ 2 ≤ (209 * 10 ^ 54 : ℚ) ^ 2 := pow_le_pow_left₀ hx hle 2
    linarith
  exact ⟨hprod, hsum, hcard, kP, kQ, hsq _ hdP.le kP, hsq _ hdQ.le kQ⟩

end Erdos307
