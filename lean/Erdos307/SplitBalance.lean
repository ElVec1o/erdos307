import Erdos307.L61Nec

/-!
# `cor:splitbalance`: the balanced splits are exactly the forbidden ones

`split_outside_window` (`SameSide.lean`) took `σ(P₀)σ(Q₀) < 1` as a hypothesis. Here it is derived
from a solution. For a solution `Sol P Q` with `U = P ∪ Q` and any proper subset `S ⊊ U` (in the
situation of `cor:level61height`, `|U| = 61` and `S` the `59` smallest elements of `U`), put
`P₀ = P ∩ S`, `Q₀ = Q ∩ S`, so `S = P₀ ⊔ Q₀`. Then:

* `splitbalance_product`: `σ(P₀)σ(Q₀) < 1` (at least one of `P₀ ⊊ P`, `Q₀ ⊊ Q`, and the masses of a
  solution are positive);
* `splitbalance_full`: `σ(P₀) + σ(Q₀) = σ(S)`, `σ(P₀)σ(Q₀) < 1`, and for `t₀ ≥ 1` with
  `t₀ + 1/t₀ = σ(S)`, `σ(P₀) < 1/t₀` or `σ(P₀) > t₀` (strictly outside the window `[1/t₀, t₀]`);
  in particular `σ(P₀) ≠ σ(S)/2`, the balanced split (`splitbalance_midpoint`).

The proof is the paper's parabola argument; it does not use `thm:frame`.

Paper: Corollary `cor:splitbalance`.
-/

namespace Erdos307

namespace SplitBalance

open Finset

lemma recip_nonneg (s : Finset ℕ) : 0 ≤ ∑ p ∈ s, (p : ℚ)⁻¹ :=
  sum_nonneg (fun p _ => by positivity)

lemma recip_lt_of_ssubset {s t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) (hst : s ⊆ t) (hne : s ≠ t) :
    ∑ p ∈ s, (p : ℚ)⁻¹ < ∑ p ∈ t, (p : ℚ)⁻¹ := by
  have hss : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
  obtain ⟨i, hit, his⟩ := exists_of_ssubset hss
  have hi0 : (0 : ℚ) < (i : ℚ)⁻¹ := by
    have := (ht i hit).pos; positivity
  exact sum_lt_sum_of_subset hst hit his hi0 (fun j _ _ => by positivity)

/-- A solution has positive masses on both sides. -/
lemma sol_pos {P Q : Finset ℕ} (h : Sol P Q) :
    0 < ∑ p ∈ P, (p : ℚ)⁻¹ ∧ 0 < ∑ q ∈ Q, (q : ℚ)⁻¹ := by
  have h1 := recip_nonneg P
  have h2 := recip_nonneg Q
  have heq := h.2.2
  constructor
  · rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at heq; norm_num at heq
  · rcases h2.lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2, mul_zero] at heq; norm_num at heq

/-- **`σ(P₀)σ(Q₀) < 1`** for `P₀ ⊆ P`, `Q₀ ⊆ Q`, not both equal. -/
theorem splitbalance_product {P Q P0 Q0 : Finset ℕ} (h : Sol P Q) (hP0 : P0 ⊆ P) (hQ0 : Q0 ⊆ Q)
    (hstrict : P0 ≠ P ∨ Q0 ≠ Q) :
    (∑ p ∈ P0, (p : ℚ)⁻¹) * (∑ q ∈ Q0, (q : ℚ)⁻¹) < 1 := by
  obtain ⟨hPpos, hQpos⟩ := sol_pos h
  have heq := h.2.2
  have hP0le : ∑ p ∈ P0, (p : ℚ)⁻¹ ≤ ∑ p ∈ P, (p : ℚ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hP0 (fun _ _ _ => by positivity)
  have hQ0le : ∑ q ∈ Q0, (q : ℚ)⁻¹ ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hQ0 (fun _ _ _ => by positivity)
  have hP0n := recip_nonneg P0
  have hQ0n := recip_nonneg Q0
  rcases hstrict with hP | hQ
  · have hlt := recip_lt_of_ssubset h.1 hP0 hP
    calc (∑ p ∈ P0, (p : ℚ)⁻¹) * (∑ q ∈ Q0, (q : ℚ)⁻¹)
        ≤ (∑ p ∈ P0, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := mul_le_mul_of_nonneg_left hQ0le hP0n
      _ < (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := mul_lt_mul_of_pos_right hlt hQpos
      _ = 1 := heq
  · have hlt := recip_lt_of_ssubset h.2.1 hQ0 hQ
    calc (∑ p ∈ P0, (p : ℚ)⁻¹) * (∑ q ∈ Q0, (q : ℚ)⁻¹)
        ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q0, (q : ℚ)⁻¹) := mul_le_mul_of_nonneg_right hP0le hQ0n
      _ < (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := mul_lt_mul_of_pos_left hlt hPpos
      _ = 1 := heq

/-- The parabola: if `z(s - z) < 1` with `s = t + 1/t`, `t ≥ 1`, then `z` is outside `[1/t, t]`. -/
lemma outside_window {z s t : ℚ} (ht : 1 ≤ t) (hs : t + 1 / t = s) (hz : z * (s - z) < 1) :
    z < 1 / t ∨ t < z := by
  have ht0 : 0 < t := by linarith
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hu : t * (1 / t) = 1 := by field_simp
  have hprod : 0 ≤ (t - z) * (z - 1 / t) := mul_nonneg (by linarith) (by linarith)
  have e : (t - z) * (z - 1 / t) = z * ((t + 1 / t) - z) - t * (1 / t) := by ring
  rw [e, hu, hs] at hprod
  linarith

/-- **`cor:splitbalance`.** For a solution with `U = P ∪ Q`, any `S ⊊ U` (at level 61: the 59 smallest
elements), `P₀ = P ∩ S`, `Q₀ = Q ∩ S`, and `t₀ ≥ 1` with `t₀ + 1/t₀ = σ(S)`:
`σ(P₀) + σ(Q₀) = σ(S)`, `σ(P₀)σ(Q₀) < 1`, and `σ(P₀) ∉ [1/t₀, t₀]`. -/
theorem splitbalance_full {P Q S : Finset ℕ} (h : Sol P Q) (hSU : S ⊆ P ∪ Q) (hSne : S ≠ P ∪ Q)
    {t0 : ℚ} (ht0 : 1 ≤ t0) (hroot : t0 + 1 / t0 = ∑ p ∈ S, (p : ℚ)⁻¹) :
    (∑ p ∈ P ∩ S, (p : ℚ)⁻¹) + (∑ q ∈ Q ∩ S, (q : ℚ)⁻¹) = ∑ p ∈ S, (p : ℚ)⁻¹ ∧
      (∑ p ∈ P ∩ S, (p : ℚ)⁻¹) * (∑ q ∈ Q ∩ S, (q : ℚ)⁻¹) < 1 ∧
      ((∑ p ∈ P ∩ S, (p : ℚ)⁻¹) < 1 / t0 ∨ t0 < ∑ p ∈ P ∩ S, (p : ℚ)⁻¹) := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hsplit : S = (P ∩ S) ∪ (Q ∩ S) := by
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · intro hx
      rcases mem_union.mp (hSU hx) with h1 | h1
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨h1, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hdisj' : Disjoint (P ∩ S) (Q ∩ S) :=
    Disjoint.mono inter_subset_left inter_subset_left hdisj
  have hsum : (∑ p ∈ P ∩ S, (p : ℚ)⁻¹) + (∑ q ∈ Q ∩ S, (q : ℚ)⁻¹) = ∑ p ∈ S, (p : ℚ)⁻¹ := by
    conv_rhs => rw [hsplit]
    rw [sum_union hdisj']
  have hstrict : P ∩ S ≠ P ∨ Q ∩ S ≠ Q := by
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    apply hSne
    apply Subset.antisymm hSU
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rw [← h1] at hx; exact (mem_inter.mp hx).2
    · rw [← h2] at hx; exact (mem_inter.mp hx).2
  have hprod := splitbalance_product h inter_subset_left inter_subset_left hstrict
  refine ⟨hsum, hprod, ?_⟩
  apply outside_window ht0 hroot
  have e : ∑ p ∈ S, (p : ℚ)⁻¹ - ∑ p ∈ P ∩ S, (p : ℚ)⁻¹ = ∑ q ∈ Q ∩ S, (q : ℚ)⁻¹ := by linarith
  rw [e]
  exact hprod

/-- The balanced split `σ(P₀) = σ(S)/2` is excluded. -/
theorem splitbalance_midpoint {P Q S : Finset ℕ} (h : Sol P Q) (hSU : S ⊆ P ∪ Q)
    (hSne : S ≠ P ∪ Q) {t0 : ℚ} (ht0 : 1 ≤ t0) (hroot : t0 + 1 / t0 = ∑ p ∈ S, (p : ℚ)⁻¹) :
    ∑ p ∈ P ∩ S, (p : ℚ)⁻¹ ≠ (∑ p ∈ S, (p : ℚ)⁻¹) / 2 := by
  obtain ⟨-, -, hout⟩ := splitbalance_full h hSU hSne ht0 hroot
  intro heq
  rw [heq, ← hroot] at hout
  have htpos : 0 < t0 := by linarith
  have hu : t0 * (1 / t0) = 1 := by field_simp
  have hinv : 1 / t0 ≤ t0 := by nlinarith
  rcases hout with h1 | h1 <;> linarith

end SplitBalance

end Erdos307
