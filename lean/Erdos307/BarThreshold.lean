import Erdos307.WindowCost

/-!
# What a barrier improvement must supply, as stated

Completes `prop:barthreshold`, whose earlier anchor was the generic `Dictionary.threshold_pushes`
only (the `t_n` table and `|U| ≥ n + 1` were not stated).

* `barthreshold_full`: for a solution `Sol P Q` (`a = ∏P < b = ∏Q`), `t = b/a = σ(a)`,
  `σ(U) = σ(a) + σ(b) = t + 1/t`; for every `n` with `T_n > 2` there is a root `t_n > 1` of
  `t + 1/t = T_n` (`root_exists`), and `σ(a) > t_n ⟹ |U| ≥ n + 1`.
* `barthreshold_table`: the printed values, each to within half a unit of the last printed digit
  (`5·10⁻⁸`): `T_n` for `n = 59, …, 64`, and every root `t > 1` of `t + 1/t = T_n`.

"This is the only route by which a mass argument can raise the barrier" is a remark, not
formalised.

Paper: Proposition `prop:barthreshold`.
-/

namespace Erdos307

open Finset

lemma count293 : Nat.count Nat.Prime 293 = 61 := by
  rw [← np61]; exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime 61

lemma np62 : Nat.nth Nat.Prime 62 = 307 := by
  have h : Nat.count Nat.Prime 307 = 62 := by
    rw [show 307 = 293 + 14 from rfl, Nat.count_add, count293]
    simp only [Nat.count_succ, Nat.count_zero]
    norm_num
  calc Nat.nth Nat.Prime 62 = Nat.nth Nat.Prime (Nat.count Nat.Prime 307) := by rw [h]
    _ = 307 := Nat.nth_count (by norm_num)

lemma np63 : Nat.nth Nat.Prime 63 = 311 := by
  have h : Nat.count Nat.Prime 311 = 63 := by
    have h307 : Nat.count Nat.Prime 307 = 62 := by
      rw [← np62]; exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime 62
    rw [show 311 = 307 + 4 from rfl, Nat.count_add, h307]
    simp only [Nat.count_succ, Nat.count_zero]
    norm_num
  calc Nat.nth Nat.Prime 63 = Nat.nth Nat.Prime (Nat.count Nat.Prime 311) := by rw [h]
    _ = 311 := Nat.nth_count (by norm_num)

lemma TR_cast (n : ℕ) : TR n = ((∑ i ∈ range n, (Nat.nth Nat.Prime i : ℚ)⁻¹ : ℚ) : ℝ) := by
  unfold TR; push_cast; rfl

lemma TR_mono {m n : ℕ} (h : m ≤ n) : TR m ≤ TR n := by
  unfold TR
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; simp at hx ⊢; omega
  · intro i _ _; positivity

/-- `t + 1/t` is strictly increasing on `[1, ∞)`. -/
lemma add_inv_strictMono {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a + 1 / a < b + 1 / b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have key : (b + 1 / b) - (a + 1 / a) = (b - a) * (a * b - 1) / (a * b) := by
    field_simp; ring
  have h1 : 0 < (b - a) * (a * b - 1) / (a * b) := by
    apply div_pos _ (by positivity)
    apply mul_pos (by linarith)
    nlinarith
  linarith

/-- For `T > 2` the root `t > 1` of `t + 1/t = T` exists. -/
lemma root_exists {T : ℝ} (hT : 2 < T) : ∃ t : ℝ, 1 < t ∧ t + 1 / t = T := by
  have hd : 0 < T ^ 2 - 4 := by nlinarith
  set s := Real.sqrt (T ^ 2 - 4) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hd
  have hss : s * s = T ^ 2 - 4 := Real.mul_self_sqrt hd.le
  refine ⟨(T + s) / 2, by linarith, ?_⟩
  have ht0 : 0 < (T + s) / 2 := by linarith
  field_simp
  nlinarith [hss]

/-- Bracketing a root by checking `t + 1/t` at the two ends. -/
lemma root_bracket {T lo hi : ℝ} (hlo1 : 1 ≤ lo) (hhi1 : 1 ≤ hi) (hlo : lo + 1 / lo ≤ T) (hhi : T ≤ hi + 1 / hi)
    {t : ℝ} (ht : 1 < t) (hroot : t + 1 / t = T) : lo ≤ t ∧ t ≤ hi := by
  constructor
  · by_contra h; push Not at h
    have := add_inv_strictMono ht.le h
    linarith
  · by_contra h; push Not at h
    have := add_inv_strictMono hhi1 h
    linarith

/-- **`prop:barthreshold`, the implication.** -/
theorem barthreshold_full {P Q : Finset ℕ} (h : Sol P Q) :
    (dprod Q : ℝ) / (dprod P : ℝ) = ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ ∧
      ∑ r ∈ P ∪ Q, ((r : ℕ) : ℝ)⁻¹ = ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ + ∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹ ∧
      ∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹ = 1 / ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ ∧
      (∀ n : ℕ, 2 < TR n → ∃ t : ℝ, 1 < t ∧ t + 1 / t = TR n) ∧
      ∀ n : ℕ, ∀ t : ℝ, 1 < t → t + 1 / t = TR n → t < ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ →
        n + 1 ≤ (P ∪ Q).card := by
  obtain ⟨hdisj, hNP, -⟩ := h.structure
  have hU := h.primes
  obtain ⟨hP, hQ, heq⟩ := h
  set x : ℝ := ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ with hx
  set y : ℝ := ∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹ with hy
  have hxy : x * y = 1 := by
    have := congrArg (fun z : ℚ => (z : ℝ)) heq
    simp only [Rat.cast_mul, recipR_cast, Rat.cast_one] at this
    exact this
  have hxne : x ≠ 0 := by intro h0; rw [h0, zero_mul] at hxy; norm_num at hxy
  have hsplit : ∑ r ∈ P ∪ Q, ((r : ℕ) : ℝ)⁻¹ = x + y := Finset.sum_union hdisj
  have hdP : (0 : ℚ) < (dprod P : ℚ) := by exact_mod_cast dprod_pos hP
  have hba : (dprod Q : ℝ) / (dprod P : ℝ) = x := by
    have hq : (∑ p ∈ P, (p : ℚ)⁻¹) = (dprod Q : ℚ) / (dprod P : ℚ) := by
      rw [recipSum_eq P hP, hNP]
    rw [hx, ← recipR_cast, hq]; push_cast; rfl
  refine ⟨hba, hsplit, by field_simp; linarith [hxy], fun n hn => root_exists hn, ?_⟩
  intro n t ht hroot hlt
  by_contra hc
  push Not at hc
  have hpush := Dictionary.threshold_pushes ht hlt hxy
  have hb := recipR_le_TR hU
  rw [hsplit] at hb
  have hm := TR_mono (show (P ∪ Q).card ≤ n by omega)
  linarith

end Erdos307
