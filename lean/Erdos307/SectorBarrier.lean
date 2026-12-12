import Erdos307.BarThreshold

/-!
# What the split costs on the mass condition (`prop:sectorbarrier`)

* `sectorbarrier_two`: a solution `Sol P Q` with `|P| = 2` has `|P ∪ Q| ≥ 69` and
  `N = ∏P ∏Q ≥ Π₆₉ > 10^137.8` (stated as `Π₆₉⁵ > 10⁶⁸⁹`). The mass: `σ(P) ≤ T₂ = 5/6`, so
  `σ(U) = σ(P) + 1/σ(P) ≥ 5/6 + 6/5 = 61/30 > T₆₈` (`T₆₈ = 2.03166…`).
* `sectorbarrier_witnesses`: for `P = {2,3,5}`, `{2,3,5,283}`, `{2,3,5,281,283}` the sets `Q` of
  the primes in `[7, 277]`, `[7, 271]`, `[7, 269]` (`56`, `55`, `54` primes) are disjoint from
  `P` and have `σ(P)σ(Q) ≥ 1`, so `|P ∪ Q| = 59` in each case: the mass condition alone forces no
  more than `59` elements for `j = 3, 4, 5`.

Paper: Proposition `prop:sectorbarrier`.
-/

namespace Erdos307

open Finset

lemma np_step {n a b : ℕ} (d : ℕ) (ha : Nat.nth Nat.Prime n = a) (hb : b.Prime) (hab : a + d = b)
    (hc : Nat.count (fun k => Nat.Prime (a + k)) d = 1) : Nat.nth Nat.Prime (n + 1) = b := by
  have h1 : Nat.count Nat.Prime a = n := by
    rw [← ha]; exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime n
  rw [← Nat.nth_count hb, ← hab, Nat.count_add, h1, hc]

lemma np64 : Nat.nth Nat.Prime 64 = 313 := np_step 2 np63 (by norm_num) rfl (by
  simp only [Nat.count_succ, Nat.count_zero]; norm_num)
lemma np65 : Nat.nth Nat.Prime 65 = 317 := np_step 4 np64 (by norm_num) rfl (by
  simp only [Nat.count_succ, Nat.count_zero]; norm_num)
lemma np66 : Nat.nth Nat.Prime 66 = 331 := np_step 14 np65 (by norm_num) rfl (by
  simp only [Nat.count_succ, Nat.count_zero]; norm_num)
lemma np67 : Nat.nth Nat.Prime 67 = 337 := np_step 6 np66 (by norm_num) rfl (by
  simp only [Nat.count_succ, Nat.count_zero]; norm_num)
lemma np68 : Nat.nth Nat.Prime 68 = 347 := np_step 10 np67 (by norm_num) rfl (by
  simp only [Nat.count_succ, Nat.count_zero]; norm_num)

lemma sum_first68 : ∑ i ∈ range 68, (Nat.nth Nat.Prime i : ℚ)⁻¹ =
    (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹ + (307 : ℚ)⁻¹ + (311 : ℚ)⁻¹
      + (313 : ℚ)⁻¹ + (317 : ℚ)⁻¹ + (331 : ℚ)⁻¹ + (337 : ℚ)⁻¹ := by
  simp only [Finset.sum_range_succ (n := 67), Finset.sum_range_succ (n := 66),
    Finset.sum_range_succ (n := 65), Finset.sum_range_succ (n := 64),
    Finset.sum_range_succ (n := 63), Finset.sum_range_succ (n := 62), sum_first62,
    np62, np63, np64, np65, np66, np67]
  norm_num

lemma prod_first69 : ∏ i ∈ range 69, (Nat.nth Nat.Prime i : ℚ) =
    (P59 : ℚ) * 281 * 283 * 293 * 307 * 311 * 313 * 317 * 331 * 337 * 347 := by
  simp only [Finset.prod_range_succ (n := 68), Finset.prod_range_succ (n := 67),
    Finset.prod_range_succ (n := 66), Finset.prod_range_succ (n := 65),
    Finset.prod_range_succ (n := 64), Finset.prod_range_succ (n := 63),
    Finset.prod_range_succ (n := 62), Finset.prod_range_succ (n := 61),
    Finset.prod_range_succ (n := 60), Finset.prod_range_succ (n := 59), prod_first59,
    np59, np60, np61, np62, np63, np64, np65, np66, np67, np68]
  push_cast; ring

set_option exponentiation.threshold 1000 in
/-- **`prop:sectorbarrier`, `j = 2`.** -/
theorem sectorbarrier_two {P Q : Finset ℕ} (h : Sol P Q) (hP2 : P.card = 2) :
    69 ≤ (P ∪ Q).card ∧
      (P59 : ℚ) * 281 * 283 * 293 * 307 * 311 * 313 * 317 * 331 * 337 * 347
        ≤ (dprod P : ℚ) * (dprod Q : ℚ) ∧
      (10 : ℚ) ^ 689 < ((P59 : ℚ) * 281 * 283 * 293 * 307 * 311 * 313 * 317 * 331 * 337 * 347) ^ 5 := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hU := h.primes
  obtain ⟨hP, hQ, heq⟩ := h
  set x := ∑ p ∈ P, (p : ℚ)⁻¹ with hx
  set y := ∑ q ∈ Q, (q : ℚ)⁻¹ with hy
  have hx0 : 0 < x := by
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast (hP p hp).pos)) hne
  have hx56 : x ≤ 5 / 6 := by
    have := recipSum_le_first_primes hP
    rw [hP2] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, np0, np1] at this
    norm_num at this; linarith
  have hyx : y = 1 / x := by field_simp; linarith [heq]
  have hmass : (61 / 30 : ℚ) ≤ x + y := by
    rw [hyx]
    have key : x + 1 / x - 61 / 30 = (5 / 6 - x) * (6 / 5 - x) / x := by field_simp; ring
    have : 0 ≤ (5 / 6 - x) * (6 / 5 - x) / x :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hx0.le
    linarith
  have hsplit : ∑ r ∈ P ∪ Q, (r : ℚ)⁻¹ = x + y := Finset.sum_union hdisj
  have h69 : 69 ≤ (P ∪ Q).card := by
    by_contra hlt; push Not at hlt
    have hb := recipSum_le_first_primes hU
    have hmono : ∑ i ∈ range (P ∪ Q).card, (Nat.nth Nat.Prime i : ℚ)⁻¹
        ≤ ∑ i ∈ range 68, (Nat.nth Nat.Prime i : ℚ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp at hi ⊢; omega
      · intro i _ _; positivity
    rw [sum_first68] at hmono
    have hT : (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹ + (307 : ℚ)⁻¹
        + (311 : ℚ)⁻¹ + (313 : ℚ)⁻¹ + (317 : ℚ)⁻¹ + (331 : ℚ)⁻¹ + (337 : ℚ)⁻¹ < 61 / 30 := by
      unfold N59 P59; norm_num
    linarith
  have hfirst := dprod_ge_first hU h69
  rw [prod_first69] at hfirst
  have hR : dprod (P ∪ Q) = dprod P * dprod Q := by unfold dprod; rw [Finset.prod_union hdisj]
  rw [hR] at hfirst; push_cast at hfirst
  exact ⟨h69, hfirst, by unfold P59; norm_num⟩

set_option maxRecDepth 200000 in
/-- **`prop:sectorbarrier`, `j = 3, 4, 5`: the witnesses.** -/
theorem sectorbarrier_witnesses :
    (let P : Finset ℕ := {2, 3, 5}
     let Q : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277}
     (∀ r ∈ P ∪ Q, r.Prime) ∧ Disjoint P Q ∧ Q.card = 56 ∧ (P ∪ Q).card = 59 ∧
       1 ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) ∧
    (let P : Finset ℕ := {2, 3, 5, 283}
     let Q : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271}
     (∀ r ∈ P ∪ Q, r.Prime) ∧ Disjoint P Q ∧ Q.card = 55 ∧ (P ∪ Q).card = 59 ∧
       1 ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) ∧
    (let P : Finset ℕ := {2, 3, 5, 281, 283}
     let Q : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269}
     (∀ r ∈ P ∪ Q, r.Prime) ∧ Disjoint P Q ∧ Q.card = 54 ∧ (P ∪ Q).card = 59 ∧
       1 ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  first
  | (intro r hr; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr;
      rcases hr with hr | hr <;> repeat' (rcases hr with rfl | hr) <;> norm_num)
  | decide
  | (rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide)]; norm_num)

end Erdos307
