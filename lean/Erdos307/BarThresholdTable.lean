import Erdos307.BarThreshold

/-!
# The `t_n` table of `prop:barthreshold`

Paper: Proposition `prop:barthreshold`.
-/

namespace Erdos307

open Finset

/-- The exact values `T_n`, `n = 59, …, 64`. -/
lemma TR59v : TR 59 = (((N59 : ℚ) / (P59 : ℚ) : ℚ) : ℝ) := by rw [TR_cast, sum_first59]
lemma TR60v : TR 60 = (((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ : ℚ) : ℝ) := by
  rw [TR_cast, sum_first60]
lemma TR61v : TR 61 = (((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ : ℚ) : ℝ) := by
  rw [TR_cast, sum_first61]
lemma TR62v : TR 62 =
    (((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹ : ℚ) : ℝ) := by
  rw [TR_cast, sum_first62]
lemma TR63v : TR 63 = (((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹
    + (307 : ℚ)⁻¹ : ℚ) : ℝ) := by
  rw [TR_cast, Finset.sum_range_succ, sum_first62, np62]; norm_num
lemma TR64v : TR 64 = (((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹
    + (307 : ℚ)⁻¹ + (311 : ℚ)⁻¹ : ℚ) : ℝ) := by
  rw [TR_cast, Finset.sum_range_succ, Finset.sum_range_succ, sum_first62, np62, np63]; norm_num

/-- **`prop:barthreshold`, the table.** Each printed `T_n` and `t_n` is correct to within
`5·10⁻⁸` (half a unit in the last printed digit). -/
theorem barthreshold_table :
    |TR 59 - 20023502 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |TR 60 - 20059089 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
    |TR 61 - 20094424 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |TR 62 - 20128554 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
    |TR 63 - 20161127 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |TR 64 - 20193282 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
    (∀ t : ℝ, 1 < t → t + 1 / t = TR 59 → |t - 10496677 / 10 ^ 7| ≤ 5 / 10 ^ 8) ∧
    (∀ t : ℝ, 1 < t → t + 1 / t = TR 60 → |t - 10798804 / 10 ^ 7| ≤ 5 / 10 ^ 8) ∧
    (∀ t : ℝ, 1 < t → t + 1 / t = TR 61 → |t - 11020081 / 10 ^ 7| ≤ 5 / 10 ^ 8) ∧
    (∀ t : ℝ, 1 < t → t + 1 / t = TR 62 → |t - 11199914 / 10 ^ 7| ≤ 5 / 10 ^ 8) ∧
    (∀ t : ℝ, 1 < t → t + 1 / t = TR 63 → |t - 11352477 / 10 ^ 7| ≤ 5 / 10 ^ 8) ∧
    (∀ t : ℝ, 1 < t → t + 1 / t = TR 64 → |t - 11490254 / 10 ^ 7| ≤ 5 / 10 ^ 8) := by
  have row : ∀ (T y : ℝ), (y - 5 / 10 ^ 8) + 1 / (y - 5 / 10 ^ 8) ≤ T →
      T ≤ (y + 5 / 10 ^ 8) + 1 / (y + 5 / 10 ^ 8) → 1 ≤ y - 5 / 10 ^ 8 →
      ∀ t : ℝ, 1 < t → t + 1 / t = T → |t - y| ≤ 5 / 10 ^ 8 := by
    intro T y h1 h2 h3 t ht hr
    obtain ⟨a, b⟩ := root_bracket h3 (by linarith) h1 h2 ht hr
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, row _ _ ?_ ?_ ?_, row _ _ ?_ ?_ ?_, row _ _ ?_ ?_ ?_,
    row _ _ ?_ ?_ ?_, row _ _ ?_ ?_ ?_, row _ _ ?_ ?_ ?_⟩ <;>
  first
  | (rw [TR59v]; unfold N59 P59; rw [abs_le]; norm_num)
  | (rw [TR60v]; unfold N59 P59; rw [abs_le]; norm_num)
  | (rw [TR61v]; unfold N59 P59; rw [abs_le]; norm_num)
  | (rw [TR62v]; unfold N59 P59; rw [abs_le]; norm_num)
  | (rw [TR63v]; unfold N59 P59; rw [abs_le]; norm_num)
  | (rw [TR64v]; unfold N59 P59; rw [abs_le]; norm_num)
  | (rw [TR59v]; unfold N59 P59; norm_num)
  | (rw [TR60v]; unfold N59 P59; norm_num)
  | (rw [TR61v]; unfold N59 P59; norm_num)
  | (rw [TR62v]; unfold N59 P59; norm_num)
  | (rw [TR63v]; unfold N59 P59; norm_num)
  | (rw [TR64v]; unfold N59 P59; norm_num)
  | (norm_num)

end Erdos307
