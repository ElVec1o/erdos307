import Erdos307.BarrierSharp
import Erdos307.LiveSlot

/-!
# The symbol factorisation for odd moduli; the live-slot threshold on a support

* `lem:symbolfact` (`symbolfact_full`): for `m = ∏S` squarefree (`S` a set of primes) and `r` odd
  with `gcd(m, r) = 1`, `σ_r(m) = ∑_{p∈S} p⁻¹ ∈ ℤ/r`: `m' ≡ m σ_r(m) (mod r)`, and
  `((m' - 2m)/r) = (m/r)((σ_r(m) - 2)/r)` (Jacobi symbols; the last symbol is that of any integer
  representing `σ_r(m) - 2`). `NormalForm.symbolfact` was the multiplicativity alone and
  `Frame.csum_eq_mul_recipSum` the congruence for a prime modulus only.
* `prop:liveslot` (`liveslot_full`): for `N₀ = ∏U` (`U` a set of primes), `A = 2N₀ - N₀'`,
  `B = 2N₀ + N₀'`: if `A s² + B d² = 4N₀²` and the slot `r = (s² - N₀)/B` has `r ≥ 2`, then
  `σ(N₀) ≥ 3/2`, `ω(N₀) ≥ 10` and `N₀ ≥ Π₁₀ = 6,469,693,230`. (`LiveSlot.live_slot_threshold` is
  the real-variable core, assembled here.)

Paper: Lemma `lem:symbolfact`, Proposition `prop:liveslot`.
-/

namespace Erdos307

open Finset

/-- `m' ≡ m·σ_r(m) (mod r)` for any modulus `r` coprime to `m = ∏S`. -/
theorem csum_eq_mul_recip_mod {S : Finset ℕ} {r : ℕ} (hcop : Nat.Coprime (dprod S) r) :
    ((csum S : ℕ) : ZMod r) = ((dprod S : ℕ) : ZMod r) * ∑ p ∈ S, ((p : ℕ) : ZMod r)⁻¹ := by
  simp only [csum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdvd : p ∣ dprod S := Finset.dvd_prod_of_mem _ hp
  have hpc : Nat.Coprime p r := Nat.Coprime.coprime_dvd_left hdvd hcop
  have hinv : ((p : ℕ) : ZMod r) * ((p : ℕ) : ZMod r)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one p hpc
  have hsplit : ((dprod S : ℕ) : ZMod r) = ((dprod S / p : ℕ) : ZMod r) * ((p : ℕ) : ZMod r) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [hsplit, mul_assoc, hinv, mul_one]

/-- **`lem:symbolfact`.** -/
theorem symbolfact_full {S : Finset ℕ} {r : ℕ} (hcop : Nat.Coprime (dprod S) r) {t : ℤ}
    (ht : ((t : ℤ) : ZMod r) = (∑ p ∈ S, ((p : ℕ) : ZMod r)⁻¹) - 2) :
    ((csum S : ℕ) : ZMod r) = ((dprod S : ℕ) : ZMod r) * ∑ p ∈ S, ((p : ℕ) : ZMod r)⁻¹ ∧
      jacobiSym ((csum S : ℤ) - 2 * (dprod S : ℤ)) r
        = jacobiSym (dprod S : ℤ) r * jacobiSym t r := by
  have hc := csum_eq_mul_recip_mod hcop
  refine ⟨hc, ?_⟩
  rw [← jacobiSym.mul_left]
  have hres : (((csum S : ℤ) - 2 * (dprod S : ℤ) : ℤ) : ZMod r) = (((dprod S : ℤ) * t : ℤ) : ZMod r) := by
    push_cast
    rw [ht]
    rw [hc]; ring
  rw [jacobiSym.mod_left, jacobiSym.mod_left ((dprod S : ℤ) * t)]
  rw [(ZMod.intCast_eq_intCast_iff' _ _ r).mp hres]

/-- `T₉ < 3/2 ≤ T₁₀` and `Π₁₀ = 6469693230`. -/
lemma sum_first9 : ∑ i ∈ range 9, (Nat.nth Nat.Prime i : ℚ)⁻¹ < 3 / 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, np0, np1, np2, np3, np4, np5, np6, np7,
    np8]
  norm_num

lemma prod_first10 : ∏ i ∈ range 10, (Nat.nth Nat.Prime i : ℚ) = 6469693230 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7,
    np8, np9]
  norm_num

/-- **`prop:liveslot`.** -/
theorem liveslot_full {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) {s d : ℝ}
    (hform : (2 * (dprod U : ℝ) - (csum U : ℝ)) * s ^ 2 + (2 * (dprod U : ℝ) + (csum U : ℝ)) * d ^ 2
      = 4 * (dprod U : ℝ) ^ 2)
    (hslot : 2 ≤ (s ^ 2 - (dprod U : ℝ)) / (2 * (dprod U : ℝ) + (csum U : ℝ))) :
    (3 / 2 : ℚ) ≤ ∑ p ∈ U, (p : ℚ)⁻¹ ∧ 10 ≤ U.card ∧ (6469693230 : ℚ) ≤ (dprod U : ℚ) := by
  have hNq : (0 : ℚ) < (dprod U : ℚ) := by exact_mod_cast dprod_pos hU
  have hN : (0 : ℝ) < (dprod U : ℝ) := by exact_mod_cast dprod_pos hU
  set σq : ℚ := ∑ p ∈ U, (p : ℚ)⁻¹ with hσq
  have hcsum : (csum U : ℚ) = (dprod U : ℚ) * σq := by
    rw [hσq, recipSum_eq U hU]; field_simp
  have hcsumR : (csum U : ℝ) = (dprod U : ℝ) * (σq : ℝ) := by exact_mod_cast hcsum
  have hσ0 : (0 : ℚ) ≤ σq := by positivity
  have hσ : (3 / 2 : ℚ) ≤ σq := by
    by_contra hlt; push Not at hlt
    have hσR0 : (0 : ℝ) ≤ (σq : ℝ) := by exact_mod_cast hσ0
    have hσR2 : (σq : ℝ) < 2 := by
      have : ((σq : ℚ) : ℝ) < ((3 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hlt
      push_cast at this
      linarith
    have hB : 0 < 2 * (dprod U : ℝ) + (csum U : ℝ) := by rw [hcsumR]; positivity
    have hlive : (dprod U : ℝ) + 2 * ((dprod U : ℝ) * (2 + (σq : ℝ))) ≤ s ^ 2 := by
      rw [le_div_iff₀ hB, hcsumR] at hslot; nlinarith
    -- the case `σ = 0` (`U = ∅`): then `A = 2N₀ = B`, and the form gives `s² ≤ 2N₀ < 5N₀`
    rcases eq_or_lt_of_le hσR0 with h0 | hpos
    · rw [← h0] at hlive
      rw [hcsumR, ← h0] at hform
      nlinarith [sq_nonneg d]
    · have := live_slot_threshold (d := d) hN hpos hσR2
        (by rw [hcsumR] at hform; linear_combination hform) hlive
      have : (3 / 2 : ℝ) ≤ (σq : ℝ) := this
      have h' : ((3 / 2 : ℚ) : ℝ) ≤ ((σq : ℚ) : ℝ) := by push_cast; linarith
      have : (3 / 2 : ℚ) ≤ σq := Rat.cast_le.mp h'
      linarith
  have hcard : 10 ≤ U.card := by
    by_contra hlt; push Not at hlt
    have h1 := recipSum_le_first_primes hU
    have hsub : range U.card ⊆ range 9 := by
      intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    have h2 : ∑ i ∈ range U.card, (Nat.nth Nat.Prime i : ℚ)⁻¹ ≤
        ∑ i ∈ range 9, (Nat.nth Nat.Prime i : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    have := sum_first9
    linarith
  have hP := dprod_ge_first hU hcard
  rw [prod_first10] at hP
  exact ⟨hσ, hcard, hP⟩

end Erdos307
