import Erdos307.Ladder
import Erdos307.Mod8
import Erdos307.Sectors

/-!
# `cor:kdetermined` in full: below mass `5/2` the rung is `0` or `-1`, and a parity decides which

`Ladder.lean` proves the parity part (`k_determined`) with `k ∈ {0, -1}` as a hypothesis. The missing
step is elementary: on a rung, `x = σ(a) − k` and `y = σ(b) + k` have `xy = 1` and `x + y = σ(a) + σ(b)`;
`k ≤ −2` gives `x > 2`, so `x + 1/x > 5/2` (`k_confined`).

`kdetermined_full` puts it together for a Pythagorean pair modelled by prime sets `A`, `B`
(`A` nonempty, `a = ∏A < b = ∏B`, the rung equations `a' = b + ak`, `b' = a − bk` with `a' = N(A)`, `b' = N(B)`,
and `σ(A) + σ(B) < 5/2`): `k ∈ {0, −1}`, and `k = 0` iff `ω(odd member)` is even when exactly one member
is even (both orders), iff `ω(a)` is odd when both are odd (`Mod8.parity_law`, `rung_parity_*`).
The remark that this makes the single-integer test equivalent to \#307 at these masses, and the
numerical range `(2, 2.00235]` of the level-59/60 masses, are prose consequences, not formalised.

Paper: Corollary `cor:kdetermined`.
-/

namespace Erdos307
open Finset

/-- **Confinement.** On a rung with `σ(a) > 0`, `k ≤ 0` and mass `< 5/2`: `k ∈ {0, −1}`. -/
theorem k_confined {s t : ℚ} {k : ℤ} (hs : 0 < s) (hk0 : k ≤ 0)
    (hrung : (s - k) * (t + k) = 1) (hmass : s + t < 5 / 2) : k = 0 ∨ k = -1 := by
  by_contra hne
  push Not at hne
  have hk2 : k ≤ -2 := by omega
  have hk2q : (k : ℚ) ≤ -2 := by exact_mod_cast hk2
  have hx : 2 < s - k := by linarith
  have hy : t + k < 5 / 2 - (s - k) := by linarith
  nlinarith [mul_pos (by linarith : (0 : ℚ) < s - k - 2) (by linarith : (0 : ℚ) < 2 * (s - k) - 1)]

lemma odd_of_prime_ne_two_set {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S) :
    ∀ p ∈ S, Odd p := fun p hp => (hS p hp).odd_of_ne_two (fun e => h2 (e ▸ hp))

/-- **`cor:kdetermined`.** -/
theorem kdetermined_full {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hAne : A.Nonempty) {k : ℤ} (hab : dprod A < dprod B)
    (h1 : (csum A : ℤ) = dprod B + dprod A * k) (h2 : (csum B : ℤ) = dprod A - dprod B * k)
    (hmass : mass A + mass B < 5 / 2) :
    (k = 0 ∨ k = -1) ∧
      (2 ∈ A → 2 ∉ B → (k = 0 ↔ Even B.card)) ∧
      (2 ∈ B → 2 ∉ A → (k = 0 ↔ Even A.card)) ∧
      (2 ∉ A → 2 ∉ B → (k = 0 ↔ Odd A.card)) := by
  have hdA := dprod_pos hA
  have hdB := dprod_pos hB
  have hBne : B.Nonempty := by
    rcases Finset.eq_empty_or_nonempty B with he | hne
    · rw [he, show dprod (∅ : Finset ℕ) = 1 by simp [dprod]] at hab; omega
    · exact hne
  have hcB : 0 < csum B := by
    unfold csum
    obtain ⟨p, hp⟩ := hBne
    apply Finset.sum_pos _ ⟨p, hp⟩
    intro q hq
    rw [dprod_div B hq (hB q hq).pos]
    exact Finset.prod_pos (fun r hr => (hB r (Finset.mem_of_mem_erase hr)).pos)
  have hk0 : k ≤ 0 := k_nonpos (a := dprod A) (b := dprod B) (bd := csum B) (by exact_mod_cast hdA)
    (by exact_mod_cast hab) (by exact_mod_cast hcB) h2
  -- the rung equation over ℚ
  have hsA : mass A = (csum A : ℚ) / dprod A := by unfold mass; exact recipSum_eq A hA
  have hsB : mass B = (csum B : ℚ) / dprod B := by unfold mass; exact recipSum_eq B hB
  have h1q : (csum A : ℚ) = dprod B + dprod A * k := by exact_mod_cast h1
  have h2q : (csum B : ℚ) = dprod A - dprod B * k := by exact_mod_cast h2
  have hAq : (0 : ℚ) < dprod A := by exact_mod_cast hdA
  have hBq : (0 : ℚ) < dprod B := by exact_mod_cast hdB
  have hrung : (mass A - k) * (mass B + k) = 1 := by
    rw [hsA, hsB, h1q, h2q]; field_simp; ring
  have hspos : 0 < mass A := by
    have hcA : 0 < csum A := by
      unfold csum
      obtain ⟨p, hp⟩ := hAne
      apply Finset.sum_pos _ ⟨p, hp⟩
      intro q hq
      rw [dprod_div A hq (hA q hq).pos]
      exact Finset.prod_pos (fun r hr => (hA r (Finset.mem_of_mem_erase hr)).pos)
    rw [hsA]; exact div_pos (by exact_mod_cast hcA) hAq
  have hconf := k_confined hspos hk0 hrung hmass
  refine ⟨hconf, ?_, ?_, ?_⟩
  · intro h2A h2B
    have hev : Even (dprod A : ℤ) := by
      rw [Int.even_coe_nat]
      exact (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem _ h2A)))
    have hod : Odd (dprod B : ℤ) := by
      rw [Int.odd_coe_nat]; exact dprod_odd (odd_of_prime_ne_two_set hB h2B)
    have hp := rung_parity_mixed hev hod h2
    have hl := parity_law hB (odd_of_prime_ne_two_set hB h2B)
    have : k % 2 = ((B.card : ℕ) : ℤ) % 2 := by
      rw [← hp]; exact_mod_cast hl
    exact k_determined hconf this
  · intro h2B h2A
    have hev : Even (dprod B : ℤ) := by
      rw [Int.even_coe_nat]
      exact (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem _ h2B)))
    have hod : Odd (dprod A : ℤ) := by
      rw [Int.odd_coe_nat]; exact dprod_odd (odd_of_prime_ne_two_set hA h2A)
    have hp : (csum A : ℤ) % 2 = k % 2 := by
      obtain ⟨n, hn⟩ := hev
      obtain ⟨m, hm⟩ := hod
      rw [h1, hn, hm]
      have e : n + n + (2 * m + 1) * k = 2 * (n + m * k) + k := by ring
      rw [e]; generalize (n + m * k) = t; omega
    have hl := parity_law hA (odd_of_prime_ne_two_set hA h2A)
    have : k % 2 = ((A.card : ℕ) : ℤ) % 2 := by
      rw [← hp]; exact_mod_cast hl
    exact k_determined hconf this
  · intro h2A h2B
    have hoA : Odd (dprod A : ℤ) := by
      rw [Int.odd_coe_nat]; exact dprod_odd (odd_of_prime_ne_two_set hA h2A)
    have hoB : Odd (dprod B : ℤ) := by
      rw [Int.odd_coe_nat]; exact dprod_odd (odd_of_prime_ne_two_set hB h2B)
    have hp := rung_parity_odd hoA hoB h1
    have hl := parity_law hA (odd_of_prime_ne_two_set hA h2A)
    have : k % 2 = ((A.card + 1 : ℕ) : ℤ) % 2 := by
      have hl' : (csum A : ℤ) % 2 = (A.card : ℤ) % 2 := by exact_mod_cast hl
      push_cast; omega
    have := k_determined hconf this
    rw [this, Nat.even_add_one, Nat.not_even_iff_odd]

end Erdos307
