import Erdos307.MassLevels
import Erdos307.L61Nec
import Erdos307.Injective
import Erdos307.Dictionary

/-!
# The mass window with the forced core, and the cost of a near-miss, as stated

Completes two labels whose earlier anchors (`Dictionary.mass_window`, `forced_prime`,
`cost_of_ratio`) were the generic real inequalities only (strict calibration of 2026-12-12).
`T n = TR n = ∑_{i<n} 1/p_i`, `Π_n = ∏_{i<n} p_i`, `σ(S) = ∑_{p∈S} 1/p`.

* `prop:window` (`window_full`): for a solution `Sol P Q` (a two-cycle `a = ∏P`, `b = ∏Q`, by
  `thm:bridge`) with `|U| = n` and `t > 1`, `t + 1/t = T_n`: `1/t ≤ σ(P), σ(Q) ≤ t`, and every prime
  `p` with `1/p ≥ T_{n+1} - 2` lies in `U`. This is the printed statement.
* `cor:cost` (`cost_full`, `cost_counter`): for squarefree `a` (`a' = ad a`, the arithmetic
  derivative on squarefree numbers), `r > 0` with `r ≤ r(a) = σ(a)σ(a')` and `n = n(r)` (stated as
  `T_m < 2√r` for every `m < n`, which is all the minimality used): `|U| ≥ n` for
  `U = supp a ∪ supp a'`, `a a' ≥ Π_n`, and `a² ≥ Π_n/T_n`, `a'² ≥ (Π_n/T_n) σ(a)²`.
  The printed `min(a, a') ≥ √(Π_n/T_n)` is FALSE for `a'`: `a = 21`, `a' = 10`, `r = r(21) = 1/3`,
  `n(1/3) = 4` (`T₃ = 31/30 < 2/√3 ≤ T₄`), and `10² = 100 < Π₄/T₄ = 44100/247 = 178.5…`
  (`cost_counter`). The barrier argument bounds `a` only; for a two-cycle `σ(a) σ(a') = 1` and the
  roles are symmetric, which is why `thm:barrier` (`r = 1`) is unaffected.

Paper: Proposition `prop:window`, Corollary `cor:cost`.
-/

namespace Erdos307

open Finset

/-! ### `prop:window` -/

/-- The real reciprocal sum is the cast of the rational one. -/
lemma recipR_cast (S : Finset ℕ) :
    ((∑ p ∈ S, (p : ℚ)⁻¹ : ℚ) : ℝ) = ∑ p ∈ S, ((p : ℕ) : ℝ)⁻¹ := by
  push_cast; rfl

/-- **`prop:window`, as printed.** For a solution with `|U| = n` and `t > 1` solving
`t + 1/t = T_n`: `1/t ≤ σ(P), σ(Q) ≤ t`, and every prime with `1/p ≥ T_{n+1} - 2` lies in `U`. -/
theorem window_full {P Q : Finset ℕ} (h : Sol P Q) {t : ℝ} (ht : 1 < t)
    (hroot : t + 1 / t = TR (P ∪ Q).card) :
    (1 / t ≤ ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ ∧ ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ ≤ t) ∧
      (1 / t ≤ ∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹ ∧ ∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹ ≤ t) ∧
      ∀ p : ℕ, p.Prime → TR ((P ∪ Q).card + 1) - 2 ≤ 1 / (p : ℝ) → p ∈ P ∪ Q := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hU := h.primes
  have hM := l61nec_M h
  obtain ⟨hP, hQ, heq⟩ := h
  set x : ℝ := ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ with hx
  set y : ℝ := ∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹ with hy
  have hxy : x * y = 1 := by
    have := congrArg (fun z : ℚ => (z : ℝ)) heq
    simp only [Rat.cast_mul, recipR_cast, Rat.cast_one] at this
    exact this
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun p _ => by positivity)
  have hy0 : 0 ≤ y := Finset.sum_nonneg (fun p _ => by positivity)
  have hxpos : 0 < x := by
    rcases lt_or_eq_of_le hx0 with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hxy; norm_num at hxy
  have hypos : 0 < y := by
    rcases lt_or_eq_of_le hy0 with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hxy; norm_num at hxy
  have hsplit : ∑ r ∈ P ∪ Q, ((r : ℕ) : ℝ)⁻¹ = x + y := Finset.sum_union hdisj
  have hsum : x + y ≤ TR (P ∪ Q).card := by rw [← hsplit]; exact recipR_le_TR hU
  have ht0 : 0 < t := by linarith
  have hroot2 : t ^ 2 - TR (P ∪ Q).card * t + 1 = 0 := by
    rw [← hroot]; field_simp; ring
  have hyx : y * x = 1 := by rw [mul_comm]; exact hxy
  have hw1 := Dictionary.mass_window hxpos hypos hxy hsum ht.le hroot2
  have hw2 := Dictionary.mass_window hypos hxpos hyx (by linarith) ht.le hroot2
  refine ⟨hw1, hw2, fun p hp hle => ?_⟩
  by_contra hpU
  have hW : ∀ r ∈ insert p (P ∪ Q), r.Prime := by
    intro r hr; rcases Finset.mem_insert.mp hr with h' | h'
    · exact h' ▸ hp
    · exact hU r h'
  have hb := recipR_le_TR hW
  rw [Finset.card_insert_of_notMem hpU, Finset.sum_insert hpU] at hb
  have hM' : (2 : ℝ) < ∑ r ∈ P ∪ Q, ((r : ℕ) : ℝ)⁻¹ := by
    have := congrArg (fun z : ℚ => (z : ℝ)) (rfl : mass (P ∪ Q) = mass (P ∪ Q))
    have h2 : ((2 : ℚ) : ℝ) < ((mass (P ∪ Q) : ℚ) : ℝ) := by exact_mod_cast hM
    unfold mass at h2
    rw [recipR_cast] at h2
    simpa using h2
  rw [one_div] at hle
  linarith

/-! ### `cor:cost` -/

/-- The smallest-primes ratio bound from `n` on, with `c = Π_n / T_n` (any `n`). -/
lemma hmono_cost (n : ℕ) :
    ∀ k, n ≤ k →
      ((∏ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)) / (∑ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)⁻¹)) *
        (∑ i ∈ range k, (Nat.nth Nat.Prime i : ℚ)⁻¹) ≤ ∏ i ∈ range k, (Nat.nth Nat.Prime i : ℚ) := by
  set Pn := ∏ i ∈ range n, (Nat.nth Nat.Prime i : ℚ) with hPn
  set Tn := ∑ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)⁻¹ with hTn
  have hPpos : 0 < Pn := Finset.prod_pos (fun i _ => by exact_mod_cast (Nat.prime_nth_prime i).pos)
  have hT0 : 0 ≤ Tn := Finset.sum_nonneg (fun i _ => by positivity)
  apply hmono_gen n (Pn / Tn)
  · rcases lt_or_eq_of_le hT0 with hT | hT
    · rw [div_mul_cancel₀ _ hT.ne']
    · rw [← hT, div_zero, zero_mul]; exact hPpos.le
  · have hp2 : (2 : ℚ) ≤ (Nat.nth Nat.Prime n : ℚ) := by
      exact_mod_cast (Nat.prime_nth_prime n).two_le
    have hpp : (2 : ℚ) ≤ ((Nat.nth Nat.Prime n : ℚ) - 1) * (Nat.nth Nat.Prime n : ℚ) := by
      nlinarith
    have hgp : 0 ≤ Pn * ((Nat.nth Nat.Prime n : ℚ) - 1) * (Nat.nth Nat.Prime n : ℚ) := by
      rw [mul_assoc]; exact mul_nonneg hPpos.le (by linarith)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hT00 : Tn = 0 := by rw [hTn, hn]; simp
      rw [hT00, div_zero]; exact hgp
    · have hT1 : (1 / 2 : ℚ) ≤ Tn := by
        have h1 : ∑ i ∈ range 1, (Nat.nth Nat.Prime i : ℚ)⁻¹ ≤ Tn := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; simp at hx ⊢; omega
          · intro i _ _; positivity
        simp only [Finset.sum_range_one, np0] at h1
        norm_num at h1 ⊢; linarith
      have hTpos : 0 < Tn := by linarith
      rw [div_le_iff₀ hTpos]
      have : Pn * 2 ≤ Pn * (((Nat.nth Nat.Prime n : ℚ) - 1) * (Nat.nth Nat.Prime n : ℚ)) :=
        mul_le_mul_of_nonneg_left hpp hPpos.le
      nlinarith

/-- **`cor:cost`, as provable.** Let `a` be squarefree, `a' = ad a`, `r > 0` with
`r ≤ σ(a) σ(a')`, and `n` with `T_m < 2√r` for every `m < n` (so `n ≤ n(r)`; `n = n(r)` is the
strongest case). Then `U = supp a ∪ supp a'` has `|U| ≥ n`, `a a' ≥ Π_n`, `a² ≥ Π_n/T_n`, and
`a'² ≥ (Π_n/T_n) σ(a)²`. -/
theorem cost_full {a : ℕ} (ha : Squarefree a) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (∑ p ∈ a.primeFactors, ((p : ℕ) : ℝ)⁻¹) * (∑ q ∈ (ad a).primeFactors, ((q : ℕ) : ℝ)⁻¹))
    {n : ℕ} (hmin : ∀ m < n, TR m < 2 * Real.sqrt r) :
    n ≤ (a.primeFactors ∪ (ad a).primeFactors).card ∧
      (∏ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)) ≤ (a : ℚ) * (ad a : ℚ) ∧
      (∏ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)) / (∑ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)⁻¹)
        ≤ (a : ℚ) ^ 2 ∧
      (∏ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)) / (∑ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)⁻¹)
        * (∑ p ∈ a.primeFactors, (p : ℚ)⁻¹) ^ 2 ≤ (ad a : ℚ) ^ 2 := by
  set A := a.primeFactors with hAdef
  set B := (ad a).primeFactors with hBdef
  have hA : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hB : ∀ p ∈ B, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hadef : ad a = csum A := rfl
  have hda : dprod A = a := Nat.prod_primeFactors_of_squarefree ha
  -- the masses
  set sa : ℚ := ∑ p ∈ A, (p : ℚ)⁻¹ with hsa
  set sb : ℚ := ∑ q ∈ B, (q : ℚ)⁻¹ with hsb
  have hsa0 : 0 ≤ sa := Finset.sum_nonneg (fun p _ => by positivity)
  have hsb0 : 0 ≤ sb := Finset.sum_nonneg (fun p _ => by positivity)
  have hrq : r ≤ ((sa * sb : ℚ) : ℝ) := by
    rw [Rat.cast_mul, recipR_cast, recipR_cast]; exact hr
  have hprodpos : 0 < sa * sb := by
    have : (0 : ℝ) < ((sa * sb : ℚ) : ℝ) := lt_of_lt_of_le hr0 hrq
    exact_mod_cast this
  have hsapos : 0 < sa := by
    rcases lt_or_eq_of_le hsa0 with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hprodpos; exact absurd hprodpos (lt_irrefl 0)
  have hsbpos : 0 < sb := by
    rcases lt_or_eq_of_le hsb0 with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hprodpos; exact absurd hprodpos (lt_irrefl 0)
  have hBne : B.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hsb, hem, Finset.sum_empty] at hsbpos; exact lt_irrefl 0 hsbpos
  have had0 : ad a ≠ 0 := by
    intro h0
    rw [hBdef, h0, Nat.primeFactors_zero] at hBne
    exact Finset.not_nonempty_empty hBne
  -- disjointness from rigidity
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 : p ∣ dprod A := Finset.dvd_prod_of_mem _ hpA
    have h2 : p ∣ csum A := hadef ▸ Nat.dvd_of_mem_primeFactors hpB
    have h3 : p ∣ Nat.gcd (csum A) (dprod A) := Nat.dvd_gcd h2 h1
    rw [Nat.Coprime.gcd_eq_one (rigidity_coprime A hA)] at h3
    exact (hA p hpA).one_lt.ne' (Nat.dvd_one.mp h3)
  have hU : ∀ p ∈ A ∪ B, p.Prime := by
    intro p hp; rcases Finset.mem_union.mp hp with h' | h'
    · exact hA p h'
    · exact hB p h'
  have hsplit : ∑ p ∈ A ∪ B, (p : ℚ)⁻¹ = sa + sb := Finset.sum_union hdisj
  -- AM-GM: 2√r ≤ σ(a) + σ(a')
  have hamgm : 2 * Real.sqrt r ≤ ((sa + sb : ℚ) : ℝ) := by
    have hq : sa * sb ≤ ((sa + sb) / 2) ^ 2 := by nlinarith [sq_nonneg (sa - sb)]
    have hq' : r ≤ ((((sa + sb) / 2 : ℚ) : ℝ)) ^ 2 := by
      refine hrq.trans ?_
      exact_mod_cast hq
    have hnn : (0 : ℝ) ≤ (((sa + sb) / 2 : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ (sa + sb) / 2 := by positivity
      exact_mod_cast this
    have := Real.sqrt_le_sqrt hq'
    rw [Real.sqrt_sq hnn] at this
    push_cast at this ⊢
    linarith
  have hcard : n ≤ (A ∪ B).card := by
    by_contra hlt
    push Not at hlt
    have h1 := hmin _ hlt
    have h2 := recipR_le_TR hU
    rw [← recipR_cast, hsplit] at h2
    linarith
  -- sizes
  have hdB : dprod B ≤ ad a := Nat.le_of_dvd (Nat.pos_of_ne_zero had0) (Nat.prod_primeFactors_dvd _)
  have hRnat : dprod (A ∪ B) = dprod A * dprod B := by
    unfold dprod; rw [Finset.prod_union hdisj]
  have hRle : (dprod (A ∪ B) : ℚ) ≤ (a : ℚ) * (ad a : ℚ) := by
    rw [hRnat, hda]; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdB) (by positivity)
  have hfirst := dprod_ge_first hU hcard
  set c : ℚ := (∏ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)) /
    (∑ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)⁻¹) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; apply div_nonneg
    · exact Finset.prod_nonneg (fun i _ => by positivity)
    · exact Finset.sum_nonneg (fun i _ => by positivity)
  have hratio := ratio_of_extremal hU hc0 (hmono_cost n _ hcard)
  rw [hsplit] at hratio
  have hdA : (0 : ℚ) < (dprod A : ℚ) := by exact_mod_cast dprod_pos hA
  have hader : (ad a : ℚ) = (a : ℚ) * sa := by
    rw [hadef, hsa, recipSum_eq A hA, ← hda]; field_simp
  have hapos : (0 : ℚ) < (a : ℚ) := by rw [← hda]; exact hdA
  have hkey : c * sa ≤ (a : ℚ) ^ 2 * sa := by
    have : c * sa ≤ c * (sa + sb) := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h2 : (a : ℚ) * (ad a : ℚ) = (a : ℚ) ^ 2 * sa := by rw [hader]; ring
    linarith
  have hca : c ≤ (a : ℚ) ^ 2 := le_of_mul_le_mul_right hkey hsapos
  refine ⟨hcard, hfirst.trans hRle, hca, ?_⟩
  rw [hader, mul_pow]
  exact mul_le_mul_of_nonneg_right hca (by positivity)

/-- **The printed `min(a, a') ≥ √(Π_{n(r)}/T_{n(r)})` fails for `a'`.** `a = 21 = 3·7` is
squarefree, `a' = 10`, `r(21) = (10/21)(7/10) = 1/3`; `n(1/3) = 4`: `T_m < 2√(1/3)` for `m < 4`
and `T₄ ≥ 2√(1/3)`; but `a'² = 100 < Π₄/T₄ = 44100/247`. -/
theorem cost_counter :
    Squarefree 21 ∧ ad 21 = 10 ∧
      (∑ p ∈ (21 : ℕ).primeFactors, ((p : ℕ) : ℝ)⁻¹) *
        (∑ q ∈ (ad 21).primeFactors, ((q : ℕ) : ℝ)⁻¹) = 1 / 3 ∧
      (∀ m < 4, TR m < 2 * Real.sqrt (1 / 3)) ∧ 2 * Real.sqrt (1 / 3) ≤ TR 4 ∧
      ((10 : ℕ) : ℚ) ^ 2 <
        (∏ i ∈ range 4, (Nat.nth Nat.Prime i : ℚ)) / (∑ i ∈ range 4, (Nat.nth Nat.Prime i : ℚ)⁻¹) := by
  have h21 : (21 : ℕ).primeFactors = {3, 7} := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  have had : ad 21 = 10 := by
    unfold ad; rw [h21]; unfold csum dprod; decide
  have h10 : (10 : ℕ).primeFactors = {2, 5} := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  have hsq : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg _
  have hT3 : TR 3 = 31 / 30 := by
    simp only [TR, Finset.sum_range_succ, Finset.sum_range_zero, np0, np1, np2]; norm_num
  have hT4 : TR 4 = 247 / 210 := by
    simp only [TR, Finset.sum_range_succ, Finset.sum_range_zero, np0, np1, np2, np3]; norm_num
  have hlow : (31 / 30 : ℝ) < 2 * Real.sqrt (1 / 3) := by nlinarith [hsq, hs0]
  refine ⟨?_, had, ?_, fun m hm => ?_, ?_, ?_⟩
  · rw [show (21 : ℕ) = 3 * 7 by norm_num]
    exact (Nat.squarefree_mul (by norm_num)).mpr
      ⟨(Nat.prime_iff.mp (by norm_num)).squarefree, (Nat.prime_iff.mp (by norm_num)).squarefree⟩
  · rw [had, h21, h10]; norm_num
  · have hmono : TR m ≤ TR 3 := by
      unfold TR
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp at hx ⊢; omega
      · intro i _ _; positivity
    rw [hT3] at hmono; linarith
  · rw [hT4]; nlinarith [hsq, hs0]
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, np0, np1, np2, np3]
    norm_num

end Erdos307
