import Erdos307.Sectors

/-!
# The prime table behind `prop:giant`, in fixed point

For a set `B` of primes and a cut `L > 0`,
`σ(B) ≤ S_L / 10¹² - c_L / L + |B| / L`, where `c_L` counts the `n < L` that pass the trial
division `candB` (no divisor `d` with `2 ≤ d < min(n, 109)`) and `S_L = ∑ ⌈10¹²/n⌉` over them
(`mass_le_acc`). Every prime passes `candB` (`candB_of_prime`), so no list of primes and no
completeness certificate is needed; for `n < 11789 < 109²` the survivors are exactly the primes,
so the bound is the paper's table `T_{N-2}` up to `1412 · 10⁻¹²`.

The kernel evaluates `S_L, c_L` by the tail-recursive `accFrom` in 17 chunks of at most 1000
integers (`acc_293`, …, `acc_11789`), all in `Nat` arithmetic; no `Rat` is reduced by the kernel.
(The earlier draft reduced a 1412-term rational sum and a 1412-element membership test per
integer, and peaked at 9.7 GB.)

Paper: Proposition `prop:giant` (the table bound; the proposition is in `Giant.lean`).
-/

namespace Erdos307

open Finset

/-- Trial division by `2 ≤ d < min(n, 109)`. -/
def candB (n : ℕ) : Bool :=
  2 ≤ n && (List.range 109).all (fun d => d < 2 || n ≤ d || n % d != 0)

theorem candB_of_prime {n : ℕ} (hp : n.Prime) : candB n = true := by
  unfold candB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl (Or.inl h2)
  by_cases hn : n ≤ d
  · exact Or.inl (Or.inr hn)
  right
  intro hmod
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

theorem candB_two_le {n : ℕ} (h : candB n = true) : 2 ≤ n := by
  unfold candB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- `⌈10¹²/n⌉`. -/
def uD (n : ℕ) : ℕ := (10 ^ 12 + n - 1) / n

theorem le_mul_uD {n : ℕ} (hn : 0 < n) : 10 ^ 12 ≤ uD n * n := by
  unfold uD
  have h := Nat.lt_div_mul_add (a := 10 ^ 12 + n - 1) hn
  generalize (10 ^ 12 + n - 1) / n * n = m at h
  omega

/-- One step of the accumulation: `(sum, count)`. -/
def accStep (n : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  if candB n then (r.1 + uD n, r.2 + 1) else r

/-- Accumulate over `a, a+1, …, a+len-1` (tail recursive). -/
def accFrom (a : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, r => r
  | len + 1, r => accFrom (a + 1) len (accStep a r)

theorem accFrom_add (a l1 l2 : ℕ) (r : ℕ × ℕ) :
    accFrom a (l1 + l2) r = accFrom (a + l1) l2 (accFrom a l1 r) := by
  induction l1 generalizing a r with
  | zero => simp [accFrom]
  | succ l ih =>
    rw [show l + 1 + l2 = (l + l2) + 1 by omega]
    simp only [accFrom]
    rw [ih]
    congr 1
    omega

theorem accFrom_spec (a len : ℕ) (r : ℕ × ℕ) :
    accFrom a len r =
      (r.1 + ∑ i ∈ range len, (if candB (a + i) then uD (a + i) else 0),
       r.2 + ∑ i ∈ range len, (if candB (a + i) then 1 else 0)) := by
  induction len generalizing a r with
  | zero => simp [accFrom]
  | succ l ih =>
    simp only [accFrom]
    rw [ih, Finset.sum_range_succ', Finset.sum_range_succ']
    unfold accStep
    by_cases hc : candB a = true
    · simp only [hc, if_true, add_zero, Prod.mk.injEq]
      constructor
      · rw [add_assoc]; congr 1; rw [add_comm]; congr 1
        apply Finset.sum_congr rfl; intro i _; rw [show a + (i + 1) = a + 1 + i by omega]
      · rw [add_assoc]; congr 1; rw [add_comm]; congr 1
        apply Finset.sum_congr rfl; intro i _; rw [show a + (i + 1) = a + 1 + i by omega]
    · simp only [hc, Bool.false_eq_true, if_false, add_zero, Prod.mk.injEq]
      constructor
      · congr 1; apply Finset.sum_congr rfl; intro i _
        rw [show a + (i + 1) = a + 1 + i by omega]
      · congr 1; apply Finset.sum_congr rfl; intro i _
        rw [show a + (i + 1) = a + 1 + i by omega]

/-! ### The kernel evaluations, in chunks of at most 1000 integers -/

theorem acc_293 : accFrom 0 293 (0, 0) = (2009442439250, 61) := by decide +kernel
theorem acc_337 : accFrom 293 44 (2009442439250, 61) = (2028698781958, 67) := by decide +kernel
theorem acc_347 : accFrom 337 10 (2028698781958, 67) = (2031666141009, 68) := by decide +kernel
theorem acc_431 : accFrom 347 84 (2031666141009, 68) = (2068477211586, 82) := by decide +kernel
theorem acc_739 : accFrom 431 308 (2068477211586, 82) = (2153871190648, 130) := by decide +kernel
theorem acc_1739 : accFrom 739 1000 (2153871190648, 130) = (2274789173135, 270) := by
  decide +kernel
theorem acc_2739 : accFrom 1739 1000 (2274789173135, 270) = (2333212620924, 399) := by
  decide +kernel
theorem acc_3739 : accFrom 2739 1000 (2333212620924, 399) = (2371073728492, 521) := by
  decide +kernel
theorem acc_4739 : accFrom 3739 1000 (2371073728492, 521) = (2399043443560, 639) := by
  decide +kernel
theorem acc_5119 : accFrom 4739 380 (2399043443560, 639) = (2408153991969, 684) := by
  decide +kernel
theorem acc_6119 : accFrom 5119 1000 (2408153991969, 684) = (2428294372776, 797) := by
  decide +kernel
theorem acc_7119 : accFrom 6119 1000 (2428294372776, 797) = (2445575910620, 911) := by
  decide +kernel
theorem acc_8119 : accFrom 7119 1000 (2445575910620, 911) = (2460027268287, 1021) := by
  decide +kernel
theorem acc_9119 : accFrom 8119 1000 (2460027268287, 1021) = (2472681262426, 1130) := by
  decide +kernel
theorem acc_10119 : accFrom 9119 1000 (2472681262426, 1130) = (2484351369126, 1242) := by
  decide +kernel
theorem acc_11119 : accFrom 10119 1000 (2484351369126, 1242) = (2494254376773, 1347) := by
  decide +kernel
theorem acc_11789 : accFrom 11119 670 (2494254376773, 1347) = (2499935867155, 1412) := by
  decide +kernel

/-- The seven cuts used by `prop:giant`. -/
theorem acc_values :
    accFrom 0 293 (0, 0) = (2009442439250, 61) ∧
    accFrom 0 337 (0, 0) = (2028698781958, 67) ∧
    accFrom 0 347 (0, 0) = (2031666141009, 68) ∧
    accFrom 0 431 (0, 0) = (2068477211586, 82) ∧
    accFrom 0 739 (0, 0) = (2153871190648, 130) ∧
    accFrom 0 5119 (0, 0) = (2408153991969, 684) ∧
    accFrom 0 11789 (0, 0) = (2499935867155, 1412) := by
  have e337 : accFrom 0 337 (0, 0) = (2028698781958, 67) := by
    rw [show 337 = 293 + 44 by rfl, accFrom_add, acc_293]; exact acc_337
  have e347 : accFrom 0 347 (0, 0) = (2031666141009, 68) := by
    rw [show 347 = 337 + 10 by rfl, accFrom_add, e337]; exact acc_347
  have e431 : accFrom 0 431 (0, 0) = (2068477211586, 82) := by
    rw [show 431 = 347 + 84 by rfl, accFrom_add, e347]; exact acc_431
  have e739 : accFrom 0 739 (0, 0) = (2153871190648, 130) := by
    rw [show 739 = 431 + 308 by rfl, accFrom_add, e431]; exact acc_739
  have e1739 : accFrom 0 1739 (0, 0) = (2274789173135, 270) := by
    rw [show 1739 = 739 + 1000 by rfl, accFrom_add, e739]; exact acc_1739
  have e2739 : accFrom 0 2739 (0, 0) = (2333212620924, 399) := by
    rw [show 2739 = 1739 + 1000 by rfl, accFrom_add, e1739]; exact acc_2739
  have e3739 : accFrom 0 3739 (0, 0) = (2371073728492, 521) := by
    rw [show 3739 = 2739 + 1000 by rfl, accFrom_add, e2739]; exact acc_3739
  have e4739 : accFrom 0 4739 (0, 0) = (2399043443560, 639) := by
    rw [show 4739 = 3739 + 1000 by rfl, accFrom_add, e3739]; exact acc_4739
  have e5119 : accFrom 0 5119 (0, 0) = (2408153991969, 684) := by
    rw [show 5119 = 4739 + 380 by rfl, accFrom_add, e4739]; exact acc_5119
  have e6119 : accFrom 0 6119 (0, 0) = (2428294372776, 797) := by
    rw [show 6119 = 5119 + 1000 by rfl, accFrom_add, e5119]; exact acc_6119
  have e7119 : accFrom 0 7119 (0, 0) = (2445575910620, 911) := by
    rw [show 7119 = 6119 + 1000 by rfl, accFrom_add, e6119]; exact acc_7119
  have e8119 : accFrom 0 8119 (0, 0) = (2460027268287, 1021) := by
    rw [show 8119 = 7119 + 1000 by rfl, accFrom_add, e7119]; exact acc_8119
  have e9119 : accFrom 0 9119 (0, 0) = (2472681262426, 1130) := by
    rw [show 9119 = 8119 + 1000 by rfl, accFrom_add, e8119]; exact acc_9119
  have e10119 : accFrom 0 10119 (0, 0) = (2484351369126, 1242) := by
    rw [show 10119 = 9119 + 1000 by rfl, accFrom_add, e9119]; exact acc_10119
  have e11119 : accFrom 0 11119 (0, 0) = (2494254376773, 1347) := by
    rw [show 11119 = 10119 + 1000 by rfl, accFrom_add, e10119]; exact acc_11119
  have e11789 : accFrom 0 11789 (0, 0) = (2499935867155, 1412) := by
    rw [show 11789 = 11119 + 670 by rfl, accFrom_add, e11119]; exact acc_11789
  exact ⟨acc_293, e337, e347, e431, e739, e5119, e11789⟩

/-! ### The table bound -/

/-- **The table bound.** A set `B` of primes has
`σ(B) ≤ S_L/10¹² - c_L/L + |B|/L` with `(S_L, c_L) = accFrom 0 L (0, 0)`. -/
theorem mass_le_acc {B : Finset ℕ} {L : ℕ} (hL0 : 0 < L) (hB : ∀ p ∈ B, p.Prime) :
    mass B ≤ ((accFrom 0 L (0, 0)).1 : ℚ) / 10 ^ 12 - ((accFrom 0 L (0, 0)).2 : ℚ) / L +
      (B.card : ℚ) / L := by
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL0
  set f : ℕ → ℚ := fun p => (p : ℚ)⁻¹ - (L : ℚ)⁻¹ with hf
  set C := (range L).filter (fun n => candB n = true) with hC
  have e : mass B = ∑ p ∈ B, f p + (B.card : ℚ) / L := by
    unfold mass
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun p => p < L) f
  have hneg : ∑ p ∈ B.filter (fun p => ¬ p < L), f p ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    rw [Finset.mem_filter] at hp
    have h1 : (L : ℚ) ≤ p := by exact_mod_cast (not_lt.mp hp.2)
    simp only [hf, sub_nonpos]
    exact inv_anti₀ hLq h1
  have hsub : B.filter (fun p => p < L) ⊆ C := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [hC, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, candB_of_prime (hB p hp.1)⟩
  have hnn : ∀ p ∈ C, p ∉ B.filter (fun p => p < L) → 0 ≤ f p := by
    intro p hp _
    rw [hC, Finset.mem_filter, Finset.mem_range] at hp
    have h0 : (0 : ℚ) < p := by
      have := candB_two_le hp.2
      exact_mod_cast (by omega : 0 < p)
    have h1 : (p : ℚ) ≤ L := by exact_mod_cast hp.1.le
    simp only [hf, sub_nonneg]
    exact inv_anti₀ h0 h1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  -- `∑_C f ≤ S/10¹² - |C|/L`
  have hCf : ∑ p ∈ C, f p ≤ (∑ p ∈ C, (uD p : ℚ)) / 10 ^ 12 - (C.card : ℚ) / L := by
    have h1 : ∑ p ∈ C, f p = ∑ p ∈ C, (p : ℚ)⁻¹ - (C.card : ℚ) / L := by
      simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1, Finset.sum_div]
    have h2 : ∑ p ∈ C, (p : ℚ)⁻¹ ≤ ∑ p ∈ C, (uD p : ℚ) / 10 ^ 12 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [hC, Finset.mem_filter] at hp
      have hp0 : 0 < p := by have := candB_two_le hp.2; omega
      have hpq : (0 : ℚ) < p := by exact_mod_cast hp0
      have hm : ((10 ^ 12 : ℕ) : ℚ) ≤ (uD p : ℚ) * p := by exact_mod_cast le_mul_uD hp0
      rw [inv_eq_one_div, div_le_div_iff₀ hpq (by norm_num)]
      push_cast at hm
      linarith
    linarith
  have hS : (accFrom 0 L (0, 0)).1 = ∑ p ∈ C, uD p := by
    rw [accFrom_spec, hC, Finset.sum_filter]
    simp
  have hc : (accFrom 0 L (0, 0)).2 = C.card := by
    rw [accFrom_spec, hC, Finset.card_filter]
    simp
  rw [hS, hc]
  push_cast
  linarith

end Erdos307
