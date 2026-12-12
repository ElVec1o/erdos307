import Mathlib

/-!
# The Euler-style divisor trick

Notation of the paper (paragraph before `prop:divisor`): fix `N`, `N'`, and `M = M₀ r` with
`M' = M₀' r + M₀`; `Δ₀ = M₀N − M₀'N'`, `Δ(r) = MN − M'N'`, `p_num = MN' + N²`,
`K = Δ₀N² + (M₀N')²`. All quantities are integers here (the identities are polynomial; nothing about
primality is used).

* (a) `divisor_a`: `Δ(r) = rΔ₀ − M₀N'`.
* (b) `divisor_b`: `Δ₀·p_num − M₀N'·Δ(r) = K`.
* (c) `divisor_c_imp`: `Δ(r) ∣ p_num → Δ(r) ∣ K`; `divisor_c_conv`: the converse when
  `gcd(Δ(r), Δ₀) = 1`; `divisor_c_coprime_iff`: that condition is equivalent to
  `gcd(M₀N', Δ₀) = 1`.
* (d) `divisor_d_complete`: every `r` with `Δ(r) ∣ p_num` gives a divisor `d = Δ(r)` of `K` with
  `d ≡ −M₀N' (mod Δ₀)` and `rΔ₀ = d + M₀N'`; `divisor_d_recover`: conversely such a `d` (with
  `Δ₀ ≠ 0`) determines `r = (d + M₀N')/Δ₀` with `Δ(r) = d`, and `d ∣ p_num` (so `p = p_num/d` is
  integral) when `gcd(M₀N', Δ₀) = 1`.

Paper: Proposition `prop:divisor` (a)–(d) (the positivity "positive divisor" and the exclusion of
`K ≤ 0` are the paper's restriction to genuine solutions; the algebra does not need them).
-/

namespace Erdos307

/-- **`prop:divisor` (a).** `Δ(r) = MN − M'N'` is linear in `r`. -/
theorem divisor_a (M₀ M₀' N N' r : ℤ) :
    (M₀ * r) * N - (M₀' * r + M₀) * N' = r * (M₀ * N - M₀' * N') - M₀ * N' := by ring

/-- **`prop:divisor` (b).** `Δ₀·p_num − M₀N'·Δ(r) = K`, constant in `r`. -/
theorem divisor_b (M₀ M₀' N N' r : ℤ) :
    (M₀ * N - M₀' * N') * ((M₀ * r) * N' + N ^ 2) -
        M₀ * N' * ((M₀ * r) * N - (M₀' * r + M₀) * N') =
      (M₀ * N - M₀' * N') * N ^ 2 + (M₀ * N') ^ 2 := by ring

/-- **`prop:divisor` (c), forward.** -/
theorem divisor_c_imp (M₀ M₀' N N' r : ℤ)
    (h : ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣ ((M₀ * r) * N' + N ^ 2)) :
    ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣ (M₀ * N - M₀' * N') * N ^ 2 + (M₀ * N') ^ 2 := by
  rw [← divisor_b M₀ M₀' N N' r]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)

/-- **`prop:divisor` (c), converse** under `gcd(Δ(r), Δ₀) = 1`. -/
theorem divisor_c_conv (M₀ M₀' N N' r : ℤ)
    (hcop : IsCoprime ((M₀ * r) * N - (M₀' * r + M₀) * N') (M₀ * N - M₀' * N'))
    (h : ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣ (M₀ * N - M₀' * N') * N ^ 2 + (M₀ * N') ^ 2) :
    ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣ ((M₀ * r) * N' + N ^ 2) := by
  have h2 : ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣
      (M₀ * N - M₀' * N') * ((M₀ * r) * N' + N ^ 2) := by
    have e := divisor_b M₀ M₀' N N' r
    have : (M₀ * N - M₀' * N') * ((M₀ * r) * N' + N ^ 2) =
        ((M₀ * N - M₀' * N') * N ^ 2 + (M₀ * N') ^ 2) +
          M₀ * N' * ((M₀ * r) * N - (M₀' * r + M₀) * N') := by linear_combination e
    rw [this]
    exact dvd_add h (dvd_mul_left _ _)
  exact hcop.dvd_of_dvd_mul_left h2

/-- `IsCoprime (rΔ₀ − x) Δ₀ ↔ IsCoprime x Δ₀`. -/
lemma isCoprime_mul_sub_iff (r x Δ₀ : ℤ) : IsCoprime (r * Δ₀ - x) Δ₀ ↔ IsCoprime x Δ₀ := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨-u, v + u * r, by linear_combination h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨-u, v + u * r, by linear_combination h⟩

/-- **`prop:divisor` (c), the equivalent condition.** `gcd(Δ(r), Δ₀) = 1 ↔ gcd(M₀N', Δ₀) = 1`. -/
theorem divisor_c_coprime_iff (M₀ M₀' N N' r : ℤ) :
    IsCoprime ((M₀ * r) * N - (M₀' * r + M₀) * N') (M₀ * N - M₀' * N') ↔
      IsCoprime (M₀ * N') (M₀ * N - M₀' * N') := by
  rw [divisor_a]; exact isCoprime_mul_sub_iff _ _ _

/-- **`prop:divisor` (d), completeness.** A genuine `r` (`Δ(r) ∣ p_num`) is found among the
divisors `d` of `K` with `d ≡ −M₀N' (mod Δ₀)`, as `r Δ₀ = d + M₀N'`. -/
theorem divisor_d_complete (M₀ M₀' N N' r : ℤ)
    (h : ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣ ((M₀ * r) * N' + N ^ 2)) :
    ((M₀ * r) * N - (M₀' * r + M₀) * N') ∣ (M₀ * N - M₀' * N') * N ^ 2 + (M₀ * N') ^ 2 ∧
      ((M₀ * r) * N - (M₀' * r + M₀) * N') ≡ -(M₀ * N') [ZMOD (M₀ * N - M₀' * N')] ∧
      r * (M₀ * N - M₀' * N') = ((M₀ * r) * N - (M₀' * r + M₀) * N') + M₀ * N' := by
  refine ⟨divisor_c_imp M₀ M₀' N N' r h, ?_, by rw [divisor_a]; ring⟩
  rw [divisor_a, Int.modEq_iff_dvd]
  exact ⟨-r, by ring⟩

/-- **`prop:divisor` (d), recovery.** If `rΔ₀ = d + M₀N'` then `Δ(r) = d`; if moreover `d ∣ K` and
`gcd(M₀N', Δ₀) = 1`, then `d ∣ p_num`. A class `d ≡ −M₀N' (mod Δ₀)` gives such an `r`. -/
theorem divisor_d_recover (M₀ M₀' N N' r d : ℤ)
    (hr : r * (M₀ * N - M₀' * N') = d + M₀ * N') :
    ((M₀ * r) * N - (M₀' * r + M₀) * N') = d ∧
      (d ∣ (M₀ * N - M₀' * N') * N ^ 2 + (M₀ * N') ^ 2 →
        IsCoprime (M₀ * N') (M₀ * N - M₀' * N') → d ∣ ((M₀ * r) * N' + N ^ 2)) := by
  have hΔ : ((M₀ * r) * N - (M₀' * r + M₀) * N') = d := by
    rw [divisor_a]; linear_combination hr
  refine ⟨hΔ, fun hK hc => ?_⟩
  rw [← hΔ]
  rw [← divisor_c_coprime_iff M₀ M₀' N N' r] at hc
  exact divisor_c_conv M₀ M₀' N N' r hc (by rw [hΔ]; exact hK)

theorem divisor_d_class (M₀ M₀' N N' d : ℤ)
    (hd : d ≡ -(M₀ * N') [ZMOD (M₀ * N - M₀' * N')]) :
    ∃ r : ℤ, r * (M₀ * N - M₀' * N') = d + M₀ * N' := by
  rw [Int.modEq_iff_dvd] at hd
  obtain ⟨c, hc⟩ := hd
  exact ⟨-c, by linear_combination hc⟩

end Erdos307
