import Erdos307.Ladder
import Erdos307.Mod8
import Erdos307.Frame

/-!
# An explicit Pythagorean family, and why it stops at rung `-1`

`prop:family`. Let `N₀ = ∏S` (`S` a finite set of primes, so `N₀` is squarefree) lie on the
slope-two line `N₀' = 2N₀ − 1`, and suppose `a = N₀ − 1` is prime. Then:

* `family_not_mem`: `a ∉ S` (a prime dividing `N₀` and `N₀ − 1` divides `1`), so `ab` with
  `b = N₀` is squarefree with support `S ∪ {a}`;
* `family_pyth`: `(ab)' = a² + b² = 2N₀² − 2N₀ + 1` (Leibniz, `a' = 1`): `(a, b)` is a
  Pythagorean pair;
* `family_form`: the form identity `(2N₀ − 1)² + (4N₀ − 1) = 4N₀²` and the slot
  `(s² − N₀)/E₀ = N₀ − 1` (stated as `s² − N₀ = (N₀ − 1)·E₀` with `s = 2N₀ − 1`, `E₀ = 4N₀ − 1`);
* `family_rung`: the rung equations `a' = b + a k`, `b' = a − b k` hold at `k = −1`, and `k = −1`
  is the only integer with `a' = b + a k`;
* `family_not_rung_zero`: `a' ≠ b` (that would force `N₀ = 1`);
* `family_omega_odd`: the consequence stated after the proposition: for odd `N₀`, `ω(N₀)` is odd
  (parity law `N₀' ≡ ω(N₀) (mod 2)` and `N₀' = 2N₀ − 1` odd).

Not formalised: the sentence "it arises from the form equation of Proposition `prop:form`"
beyond the two identities above (`prop:form` itself is not in this file), and the discussion
remarks (Bunyakovsky shape, `ω(N₀) ≥ 58`).

Paper: Proposition `prop:family`.
-/

namespace Erdos307
open Finset

/-- The predecessor of `N₀ = ∏S` is not in `S` when it is prime. -/
theorem family_not_mem {S : Finset ℕ} {a : ℕ} (ha : a.Prime) (hN : dprod S = a + 1) : a ∉ S := by
  intro h
  have hd : a ∣ dprod S := by unfold dprod; exact Finset.dvd_prod_of_mem (fun p => p) h
  rw [hN] at hd
  have h1 : a ∣ 1 := (Nat.dvd_add_right (dvd_refl a)).mp hd
  exact ha.one_lt.ne' (Nat.dvd_one.mp h1)

/-- **`prop:family`, the Pythagorean identity.** With `N₀ = ∏S = a + 1`, `N₀' = 2N₀ − 1` and `a`
prime: `(aN₀)' = a² + N₀²`, and `aN₀ = ∏(S ∪ {a})`. -/
theorem family_pyth {S : Finset ℕ} {a : ℕ} (ha : a.Prime) (hN : dprod S = a + 1)
    (hline : csum S + 1 = 2 * dprod S) :
    dprod (S ∪ {a}) = a * dprod S ∧ csum (S ∪ {a}) = a ^ 2 + (dprod S) ^ 2 ∧
      csum (S ∪ {a}) + 2 * dprod S = 2 * (dprod S) ^ 2 + 1 := by
  have hm := family_not_mem ha hN
  refine ⟨by rw [dprod_insert_prime hm]; ring, ?_, ?_⟩
  · rw [csum_insert_prime hm ha.pos]
    have hc : csum S = 2 * a + 1 := by omega
    rw [hc, hN]; ring
  · rw [csum_insert_prime hm ha.pos]
    have hc : csum S = 2 * a + 1 := by omega
    rw [hc, hN]; ring

/-- **`prop:family`, the form identity at the degenerate end** (`k₀ = 1`, `E₀ = 4N₀ − 1`,
`(s, d) = (2N₀ − 1, 1)`): `s² + E₀ = 4N₀²` and `s² − N₀ = (N₀ − 1) E₀`, i.e. the slot
`r = (s² − N₀)/E₀` is `N₀ − 1`. -/
theorem family_form (N : ℤ) :
    (2 * N - 1) ^ 2 + (4 * N - 1) * 1 ^ 2 = 4 * N ^ 2 ∧
      (2 * N - 1) ^ 2 - N = (N - 1) * (4 * N - 1) := by
  constructor <;> ring

/-- **`prop:family`, the rung.** With `a' = 1` (a prime), `b = N₀ = a + 1`, `b' = 2N₀ − 1`: the rung
equations hold at `k = −1`, and `k = −1` is the only integer with `a' = b + a k`. -/
theorem family_rung (a : ℤ) (ha : 0 < a) :
    (1 = (a + 1) + a * (-1) ∧ 2 * (a + 1) - 1 = a - (a + 1) * (-1)) ∧
      ∀ k : ℤ, 1 = (a + 1) + a * k → k = -1 := by
  refine ⟨⟨by ring, by ring⟩, fun k hk => ?_⟩
  have h : a * (k + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · omega
  · omega

/-- **`prop:family`, not on rung `0`.** `a` is prime, so `a' = 1`; `a' = b = N₀` would force `N₀ = 1`,
impossible as `N₀ = a + 1 ≥ 3`. -/
theorem family_not_rung_zero {S : Finset ℕ} {a : ℕ} (ha : a.Prime) (hN : dprod S = a + 1) :
    csum ({a} : Finset ℕ) = 1 ∧ csum ({a} : Finset ℕ) ≠ dprod S := by
  have h1 : csum ({a} : Finset ℕ) = 1 := by simp [csum, dprod, Nat.div_self ha.pos]
  refine ⟨h1, ?_⟩
  rw [h1, hN]
  have := ha.two_le
  omega

/-- **The parity consequence.** An odd member `N₀ = ∏S` of the line `N₀' = 2N₀ − 1` (no condition on
`N₀ − 1` needed) has `ω(N₀) = |S|` odd. -/
theorem family_omega_odd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hodd : ∀ p ∈ S, Odd p)
    (hline : csum S + 1 = 2 * dprod S) : S.card % 2 = 1 := by
  rw [← parity_law hS hodd]
  omega

end Erdos307
