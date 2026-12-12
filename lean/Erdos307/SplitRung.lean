import Erdos307.GiantTable
import Erdos307.SectorBarrier
import Erdos307.SolutionCorollaries
import Erdos307.Dictionary

/-!
# `T₁₄₁₂ < 5/2 < T₁₄₁₃`: `prop:split` and `prop:rungcount`

The numerics. `mass_lt_five_halves`: every set of at most `1412` primes has reciprocal sum `< 5/2`
(the fixed-point table `GiantTable.mass_le_acc` at the cut `L = 11789`, the `1413`-th prime, gives
`σ(B) ≤ 2.499935867155 - (1412 - |B|)/11789`). `mass_C1413`: the `1413` integers below `11790` that
survive trial division by `d < 109` are primes (`candB_prime`, since `11790 < 109²`) and their
reciprocal sum exceeds `5/2` (the same table with floors: `σ ≥ (S - 1413)/10¹² = 2.50002069…`). Hence
`TR 1412 < 5/2 < TR 1413` (`TR1412_lt`, `TR1413_gt`) and `T_n ≥ 5/2` forces `n ≥ 1413`.

* `split_full` (`prop:split`): for a solution `Sol P Q` (a two-cycle, `thm:bridge`) and
  `k = min(|P|, |Q|)`: `k = 1 ⇒ |U| ≥ 1413`, `k = 2 ⇒ |U| ≥ 69`, `k ≥ 3 ⇒ |U| ≥ 59`, and
  `|U| ≤ 68 ⇒ k ≥ 3`. The clause "and the last is attained" is not a statement about two-cycles that
  can be proved (a two-cycle with `|U| = 59` is unknown); for the mass relaxation it is
  `sectorbarrier_witnesses` (`SectorBarrier.lean`). See the log of lean_work9.
* `rungcount_full` (`prop:rungcount`): for a Pythagorean pair on disjoint prime sets
  (`a = ∏A < b = ∏B`, parameter `k`: `a' = b + ak`, `b' = a - bk`; `A ≠ ∅` is derived), with
  `t = b/a`, `n = |A ∪ B|` and `t_n ≥ 1`, `t_n + 1/t_n = T_n`: `-t < k ≤ 0`; `k` lies in the
  `⌈t⌉`-element set `[1 - ⌈t⌉, 0]`; `t ≤ t_n`; `k` lies in the `⌈t_n⌉`-element set `[1 - ⌈t_n⌉, 0]`;
  `n ≤ 1412 ⇒ k ∈ {0, -1}`. `tn_gt_iff`: `t_n > m ⟺ T_n > m + 1/m` for real `m ≥ 1`.
  `third_rung`: `t_n < 2` for `n ≤ 1412` and `t_n > 2` for `n ≥ 1413`.

Paper: Proposition `prop:split`, Proposition `prop:rungcount`.
-/

namespace Erdos307

namespace SplitRung

open Finset

/-! ### Trial division below `109²` is a primality test -/

theorem candB_prime {n : ℕ} (h : candB n = true) (hn : n < 109 * 109) : n.Prime := by
  have h2 := candB_two_le h
  by_contra hp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
  have hlt : n.minFac < 109 := by
    by_contra hc
    push Not at hc
    have : 109 * 109 ≤ n.minFac ^ 2 := by nlinarith
    omega
  have hmn : n.minFac < n := by
    rcases (Nat.minFac_le (by omega : 0 < n)).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (h' ▸ hm) hp
  unfold candB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h.2 n.minFac (List.mem_range.mpr hlt) with (h1 | h1) | h1
  · have := hm.two_le; omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### `σ < 5/2` on `1412` primes -/

theorem mass_lt_five_halves {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (hc : B.card ≤ 1412) :
    mass B < 5 / 2 := by
  have h := mass_le_acc (B := B) (L := 11789) (by norm_num) hB
  rw [acc_values.2.2.2.2.2.2] at h
  have hc' : (B.card : ℚ) ≤ 1412 := by exact_mod_cast hc
  norm_num at h
  linarith

theorem card_ge_1413 {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (hm : 5 / 2 ≤ mass B) :
    1413 ≤ B.card := by
  by_contra h
  push Not at h
  have := mass_lt_five_halves hB (by omega)
  linarith

/-! ### `σ > 5/2` on the `1413` primes below `11790` -/

/-- The survivors of `candB` below `11790`: the primes `< 11790`. -/
def C1413 : Finset ℕ := (range 11790).filter (fun n => candB n = true)

theorem acc_11790 : accFrom 0 11790 (0, 0) = (2500020691992, 1413) := by
  rw [show 11790 = 11789 + 1 by rfl, accFrom_add, acc_values.2.2.2.2.2.2]
  decide +kernel

lemma C1413_prime : ∀ p ∈ C1413, p.Prime := by
  intro p hp
  rw [C1413, mem_filter, mem_range] at hp
  exact candB_prime hp.2 (by omega)

lemma acc_fst (L : ℕ) :
    (accFrom 0 L (0, 0)).1 = ∑ p ∈ (range L).filter (fun n => candB n = true), uD p := by
  rw [accFrom_spec, Finset.sum_filter]
  simp

lemma acc_snd (L : ℕ) :
    (accFrom 0 L (0, 0)).2 = ((range L).filter (fun n => candB n = true)).card := by
  rw [accFrom_spec, Finset.card_filter]
  simp

lemma C1413_acc : C1413.card = 1413 ∧ ∑ p ∈ C1413, uD p = 2500020691992 := by
  have hS := acc_fst 11790
  have hc := acc_snd 11790
  rw [acc_11790] at hS hc
  exact ⟨hc.symm, hS.symm⟩

lemma inv_ge_uD {p : ℕ} (hp : 0 < p) : ((uD p : ℚ) - 1) / 10 ^ 12 ≤ (p : ℚ)⁻¹ := by
  have h1 : uD p * p ≤ 10 ^ 12 + p - 1 := by unfold uD; exact Nat.div_mul_le_self _ _
  have h1' : uD p * p + 1 ≤ 10 ^ 12 + p := by
    generalize uD p * p = m at h1
    omega
  have h2 : (uD p : ℚ) * p + 1 ≤ 10 ^ 12 + p := by exact_mod_cast h1'
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 12), inv_mul_eq_div, le_div_iff₀ hpq]
  have e : ((uD p : ℚ) - 1) * p = (uD p : ℚ) * p - p := by ring
  rw [e]
  linarith

theorem mass_C1413 : 5 / 2 < mass C1413 := by
  have hsum : ∑ p ∈ C1413, (((uD p : ℚ) - 1) / 10 ^ 12) ≤ mass C1413 :=
    sum_le_sum (fun p hp => inv_ge_uD (C1413_prime p hp).pos)
  have hS : ∑ p ∈ C1413, (uD p : ℚ) = 2500020691992 := by exact_mod_cast C1413_acc.2
  have hval : ∑ p ∈ C1413, (((uD p : ℚ) - 1) / 10 ^ 12) = (2500020691992 - 1413) / 10 ^ 12 := by
    rw [← sum_div, sum_sub_distrib, sum_const, C1413_acc.1, hS]
    norm_num
  rw [hval] at hsum
  linarith

/-! ### `T₁₄₁₂ < 5/2 < T₁₄₁₃` -/

theorem TR1412_lt : TR 1412 < 5 / 2 := by
  have hinj : ∀ x ∈ range 1412, ∀ y ∈ range 1412, Nat.nth Nat.Prime x = Nat.nth Nat.Prime y → x = y :=
    fun x _ y _ h => Nat.nth_injective Nat.infinite_setOf_prime h
  have hcard : ((range 1412).image (Nat.nth Nat.Prime)).card = 1412 := by
    rw [card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h), card_range]
  have hB : ∀ p ∈ (range 1412).image (Nat.nth Nat.Prime), p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact Nat.prime_nth_prime i
  have hm := mass_lt_five_halves hB hcard.le
  have e : mass ((range 1412).image (Nat.nth Nat.Prime))
      = ∑ i ∈ range 1412, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ := by
    unfold mass
    rw [sum_image hinj]
  rw [e] at hm
  have hcast : ((∑ i ∈ range 1412, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)
      = ∑ i ∈ range 1412, ((Nat.nth Nat.Prime i : ℕ) : ℝ)⁻¹ := by push_cast; rfl
  have h3 : ((∑ i ∈ range 1412, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) < ((5 / 2 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hm
  rw [hcast] at h3
  have h4 : ((5 / 2 : ℚ) : ℝ) = 5 / 2 := by norm_num
  unfold TR
  linarith

theorem TR1413_gt : 5 / 2 < TR 1413 := by
  have h := recipR_le_TR C1413_prime
  rw [C1413_acc.1] at h
  have hm := mass_C1413
  unfold mass at hm
  have hcast : ((∑ p ∈ C1413, (p : ℚ)⁻¹ : ℚ) : ℝ) = ∑ p ∈ C1413, ((p : ℕ) : ℝ)⁻¹ := by
    push_cast; rfl
  have hm' : ((5 / 2 : ℚ) : ℝ) < ((∑ p ∈ C1413, (p : ℚ)⁻¹ : ℚ) : ℝ) := by exact_mod_cast hm
  rw [hcast] at hm'
  push_cast at hm'
  linarith

lemma TR_mono {m n : ℕ} (h : m ≤ n) : TR m ≤ TR n := by
  unfold TR
  apply sum_le_sum_of_subset_of_nonneg (by intro x hx; rw [mem_range] at hx ⊢; omega)
  intro i _ _; positivity

/-! ### `prop:split` -/

lemma one_side {P Q : Finset ℕ} (h : Sol P Q) (hP1 : P.card = 1) : 1413 ≤ (P ∪ Q).card := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hU := h.primes
  obtain ⟨hP, hQ, heq⟩ := h
  obtain ⟨p, rfl⟩ := card_eq_one.mp hP1
  have hp := hP p (mem_singleton_self p)
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  rw [sum_singleton] at heq
  have hσQ : ∑ q ∈ Q, (q : ℚ)⁻¹ = p := by
    rw [inv_mul_eq_div, div_eq_one_iff_eq hp0] at heq
    exact heq
  have hm : mass ({p} ∪ Q) = (p : ℚ)⁻¹ + p := by
    unfold mass
    rw [sum_union hdisj, sum_singleton, hσQ]
  have key : (5 : ℚ) / 2 ≤ (p : ℚ)⁻¹ + p := by
    have hy : 0 < (p : ℚ)⁻¹ := inv_pos.mpr (by linarith)
    have hyp : (p : ℚ)⁻¹ * p = 1 := inv_mul_cancel₀ hp0
    have hint := mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hp2))
      (show (0 : ℚ) ≤ p - 1 / 2 by linarith)
    have e : (p : ℚ)⁻¹ * ((p : ℚ) - 2) * ((p : ℚ) - 1 / 2)
        = ((p : ℚ)⁻¹ * p) * p - 5 / 2 * ((p : ℚ)⁻¹ * p) + (p : ℚ)⁻¹ := by ring
    rw [e, hyp] at hint
    linarith
  exact card_ge_1413 hU (by rw [hm]; exact key)

lemma Sol.nonempty_left {P Q : Finset ℕ} (h : Sol P Q) : P.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have := h.2.2
  simp at this

/-- **`prop:split`.** For a solution (a two-cycle) and `k = min(|P|, |Q|)`. -/
theorem split_full {P Q : Finset ℕ} (h : Sol P Q) :
    (min P.card Q.card = 1 → 1413 ≤ (P ∪ Q).card) ∧
      (min P.card Q.card = 2 → 69 ≤ (P ∪ Q).card) ∧
      (3 ≤ min P.card Q.card → 59 ≤ (P ∪ Q).card) ∧
      ((P ∪ Q).card ≤ 68 → 3 ≤ min P.card Q.card) := by
  have hs := Sol.swap h
  have hcomm : (Q ∪ P) = (P ∪ Q) := union_comm Q P
  have k1 : min P.card Q.card = 1 → 1413 ≤ (P ∪ Q).card := by
    intro hk
    rcases Nat.le_total P.card Q.card with hle | hle
    · exact one_side h (by omega)
    · rw [← hcomm]; exact one_side hs (by omega)
  have k2 : min P.card Q.card = 2 → 69 ≤ (P ∪ Q).card := by
    intro hk
    rcases Nat.le_total P.card Q.card with hle | hle
    · exact (sectorbarrier_two h (by omega)).1
    · rw [← hcomm]; exact (sectorbarrier_two hs (by omega)).1
  have k3 : 59 ≤ (P ∪ Q).card := (erdos307_barrier_sharp h.1 h.2.1 h.2.2).1
  refine ⟨k1, k2, fun _ => k3, fun h68 => ?_⟩
  have hP := (Sol.nonempty_left h).card_pos
  have hQ := (Sol.nonempty_left hs).card_pos
  by_contra hc
  push Not at hc
  have : min P.card Q.card = 1 ∨ min P.card Q.card = 2 := by omega
  rcases this with h1 | h2
  · have := k1 h1; omega
  · have := k2 h2; omega

/-! ### `prop:rungcount` -/

lemma add_inv_lt {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : x + 1 / x < y + 1 / y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxu : x * (1 / x) = 1 := by field_simp
  have hyv : y * (1 / y) = 1 := by field_simp
  have hu : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hv : 1 / y < 1 := by rw [div_lt_one hy0]; linarith
  have hv0 : 0 < 1 / y := by positivity
  have huv : (1 / x) * (1 / y) < 1 := by
    calc (1 / x) * (1 / y) ≤ 1 * (1 / y) := mul_le_mul_of_nonneg_right hu hv0.le
      _ = 1 / y := one_mul _
      _ < 1 := hv
  have hpos := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr huv)
  have e : (y - x) * (1 - 1 / x * (1 / y)) = y - x - (y * (1 / y)) * (1 / x) + (x * (1 / x)) * (1 / y) := by
    ring
  rw [e, hxu, hyv] at hpos
  linarith

lemma add_inv_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : x + 1 / x ≤ y + 1 / y := by
  rcases hxy.lt_or_eq with h | h
  · exact (add_inv_lt hx h).le
  · rw [h]

/-- `t_n > m ⟺ T_n > m + 1/m` for `m ≥ 1`, where `t_n ≥ 1` and `t_n + 1/t_n = T_n`. -/
theorem tn_gt_iff {m tn T : ℝ} (hm : 1 ≤ m) (htn : 1 ≤ tn) (hroot : tn + 1 / tn = T) :
    m < tn ↔ m + 1 / m < T := by
  rw [← hroot]
  constructor
  · intro h; exact add_inv_lt hm h
  · intro h
    by_contra hc
    push Not at hc
    have := add_inv_le htn hc
    linarith

/-- The third rung opens exactly at `n = 1413`: `t_n < 2` for `n ≤ 1412`, `t_n > 2` for `n ≥ 1413`. -/
theorem third_rung {n : ℕ} {tn : ℝ} (htn : 1 ≤ tn) (hroot : tn + 1 / tn = TR n) :
    (n ≤ 1412 → tn < 2) ∧ (1413 ≤ n → 2 < tn) := by
  constructor
  · intro hn
    have h1 := TR_mono hn
    have h2 := TR1412_lt
    by_contra hc
    push Not at hc
    have := (tn_gt_iff (m := 2) (by norm_num) htn hroot)
    rcases hc.lt_or_eq with hlt | heq
    · have := this.mp hlt; norm_num at this; linarith
    · rw [← heq] at hroot; norm_num at hroot; linarith
  · intro hn
    have h1 := TR_mono hn
    have h2 := TR1413_gt
    exact (tn_gt_iff (m := 2) (by norm_num) htn hroot).mpr (by norm_num; linarith)

lemma csum_le_card_mul (B : Finset ℕ) : csum B ≤ B.card * dprod B := by
  unfold csum
  have := Finset.sum_le_card_nsmul B (fun p => dprod B / p) (dprod B) (fun p _ => Nat.div_le_self _ _)
  simpa using this

lemma card_le_dprod {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) : B.card ≤ dprod B := by
  have h1 : 2 ^ B.card ≤ dprod B := by
    unfold dprod
    exact Finset.pow_card_le_prod _ _ _ (fun q hq => (hB q hq).two_le)
  exact (Nat.lt_two_pow_self).le.trans h1

/-- A Pythagorean pair with `a < b` has `a > 1`. -/
lemma pyth_left_nonempty {A B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) {k : ℤ}
    (h1 : (csum A : ℤ) = dprod B + dprod A * k) (h2 : (csum B : ℤ) = dprod A - dprod B * k) :
    A.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have hd : dprod (∅ : Finset ℕ) = 1 := by simp [dprod]
  have hc : csum (∅ : Finset ℕ) = 0 := by simp [csum]
  rw [hd, hc] at h1
  rw [hd] at h2
  have hk : k = -(dprod B : ℤ) := by push_cast at h1; linarith
  rw [hk] at h2
  have h3 := csum_le_card_mul B
  have h4 := card_le_dprod hB
  have h5 : csum B ≤ dprod B * dprod B := h3.trans (Nat.mul_le_mul_right _ h4)
  have h5' : (csum B : ℤ) ≤ (dprod B : ℤ) * dprod B := by exact_mod_cast h5
  push_cast at h2
  nlinarith

/-- **`prop:rungcount`.** For a Pythagorean pair on disjoint prime sets `A, B` with `a = ∏A < ∏B = b`
and parameter `k` (`a' = b + ak`, `b' = a - bk`), `t = b/a`, `n = |A ∪ B|`, and `t_n ≥ 1` with
`t_n + 1/t_n = T_n`: `-t < k ≤ 0`; `k ∈ [1 - ⌈t⌉, 0]`, a set of `⌈t⌉` integers; `t ≤ t_n`;
`k ∈ [1 - ⌈t_n⌉, 0]`, a set of `⌈t_n⌉` integers; and `n ≤ 1412 ⇒ k ∈ {0, -1}`. -/
theorem rungcount_full {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime)
    (hdisj : Disjoint A B) {k : ℤ} (hab : dprod A < dprod B)
    (h1 : (csum A : ℤ) = dprod B + dprod A * k) (h2 : (csum B : ℤ) = dprod A - dprod B * k)
    {tn : ℝ} (htn : 1 ≤ tn) (hroot : tn + 1 / tn = TR (A ∪ B).card) :
    -((dprod B : ℝ) / dprod A) < k ∧ k ≤ 0 ∧
      k ∈ Icc (1 - ⌈(dprod B : ℝ) / dprod A⌉) 0 ∧
      (Icc (1 - ⌈(dprod B : ℝ) / dprod A⌉) (0 : ℤ)).card = ⌈(dprod B : ℝ) / dprod A⌉.toNat ∧
      (dprod B : ℝ) / dprod A ≤ tn ∧
      k ∈ Icc (1 - ⌈tn⌉) 0 ∧ (Icc (1 - ⌈tn⌉) (0 : ℤ)).card = ⌈tn⌉.toNat ∧
      ((A ∪ B).card ≤ 1412 → k = 0 ∨ k = -1) := by
  have hAne := pyth_left_nonempty hB h1 h2
  obtain ⟨hk0, hkt, -⟩ := ladder_finite hA hB hAne hab h1 h2
  have ha : (0 : ℝ) < (dprod A : ℝ) := by exact_mod_cast dprod_pos hA
  have hb : (0 : ℝ) < (dprod B : ℝ) := by exact_mod_cast dprod_pos hB
  set t : ℝ := (dprod B : ℝ) / dprod A with ht
  have hkt' : -t < (k : ℝ) := by
    have : (((-k : ℤ) : ℚ) : ℝ) < (((dprod B : ℚ) / (dprod A : ℚ) : ℚ) : ℝ) := by exact_mod_cast hkt
    push_cast at this
    rw [ht]; linarith
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ ha, one_mul]; exact_mod_cast hab.le
  -- the mass identity `σ(A) + σ(B) = t + 1/t`
  have hU : ∀ p ∈ A ∪ B, p.Prime := by
    intro p hp; rcases mem_union.mp hp with h | h
    · exact hA p h
    · exact hB p h
  have hσA : ∑ p ∈ A, ((p : ℕ) : ℝ)⁻¹ = t + k := by
    have e := recipSum_eq A hA
    have e' : ((∑ p ∈ A, (p : ℚ)⁻¹ : ℚ) : ℝ) = (((csum A : ℚ) / (dprod A : ℚ) : ℚ) : ℝ) := by rw [e]
    push_cast at e'
    rw [e']
    have : (csum A : ℝ) = (dprod B : ℝ) + (dprod A : ℝ) * k := by exact_mod_cast h1
    rw [this, ht]; field_simp
  have hσB : ∑ p ∈ B, ((p : ℕ) : ℝ)⁻¹ = 1 / t - k := by
    have e := recipSum_eq B hB
    have e' : ((∑ p ∈ B, (p : ℚ)⁻¹ : ℚ) : ℝ) = (((csum B : ℚ) / (dprod B : ℚ) : ℚ) : ℝ) := by rw [e]
    push_cast at e'
    rw [e']
    have : (csum B : ℝ) = (dprod A : ℝ) - (dprod B : ℝ) * k := by exact_mod_cast h2
    rw [this, ht]; field_simp
  have hmass : t + 1 / t ≤ TR (A ∪ B).card := by
    have := recipR_le_TR hU
    rw [sum_union hdisj, hσA, hσB] at this
    linarith
  have httn : t ≤ tn := by
    by_contra hc
    push Not at hc
    have := add_inv_lt htn hc
    linarith
  have hkfloor : 1 - ⌈t⌉ ≤ k := Dictionary.rung_floor hkt' le_rfl
  have hkfloor' : 1 - ⌈tn⌉ ≤ k := Dictionary.rung_floor hkt' httn
  have hcard : ∀ c : ℤ, (Icc (1 - c) (0 : ℤ)).card = c.toNat := by
    intro c; rw [Int.card_Icc]; congr 1; ring
  refine ⟨hkt', hk0, mem_Icc.mpr ⟨hkfloor, hk0⟩, hcard _, httn, mem_Icc.mpr ⟨hkfloor', hk0⟩,
    hcard _, fun hn => ?_⟩
  have h2' := (third_rung htn hroot).1 hn
  have : -2 < (k : ℝ) := by linarith
  have : -2 < k := by exact_mod_cast this
  omega

end SplitRung

end Erdos307
