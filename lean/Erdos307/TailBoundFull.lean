import Erdos307.TailBound
import Erdos307.TailQuadratic
import Erdos307.Numeral

/-!
# The Pythagorean tail prime is bounded: the assembled statement

Assembles `prop:tailbound` from the pieces of `TailBound.lean` and `TailQuadratic.lean`, whose
hypotheses (`x + y = q m`, `x - y = c`) were the output of a step left in prose, and adds the parts
not stated before: the case split on which factor `q` divides, `m ∣ 4D`, the parameter `k`, `α ∣ D`,
strict monotonicity in `α`, the `tD + O(1)` form with an explicit `O(1)`, and the level-59 numbers.

`D, N : ℤ` with `0 < D`, `2D < N` (for a base `S`: `D = ∏S`, `N = csum S`; only these two facts are
used), `A = N + 2D`, `B = N - 2D`, `q` a prime with `q ∤ 2D`, `Aq + D = x²`, `Bq + D = y²`.

* `tailbound_full` : there are `m, c` with `mc = 4D`, `q²m² - 4Nq + c² - 4D = 0`,
  `(qm² - 2N)² = 4(AB + Dm²)`, `m ∣ 4D`, and `k` with `k² = AB + Dm²`, `q m² = 2(N + k)` (the sign
  of `k` carries the `±`); `m = 2α` is even, `α ∣ D`, `β = D/α` satisfies
  `α²q² - Nq + (β² - D) = 0`, `q = (N ± √(N² - 4D² + 4α²D))/(2α²)`, hence
  `q ≤ (N + √(N² - 4D² + 4α²D))/(2α²) ≤ (N + √(N² - 4D² + 4D))/2`.
* `tail_root_strictAnti` : the larger root is strictly decreasing in `α² ≥ 1`.
* `tail_tD` : with `σ = N/D`, `t = (σ + √(σ² - 4))/2`: `tD = (N + √(N² - 4D²))/2` and
  `0 ≤ (N + √(N² - 4D² + 4D))/2 - tD ≤ D/√(N² - 4D²) = 1/√(σ² - 4)`.
* `tail59` : for the first 59 primes (`D = Π₅₉`, `N = N₅₉`, `σ = T₅₉`), the bound is
  `9.207·10¹¹² = 1.0497 D` and `4N` is `7.63` times it (to the printed digits).

Note on the printed text: "`q` is a root of `α²q² - Nq + (β² - D) = 0`, so
`q = (N + √(…))/(2α²)`" does not exclude the smaller root: both roots are positive when `α² < D`.
What follows (and what is used) is `q ≤ (N + √(…))/(2α²)`; Lean proves `q = (N ± √(…))/(2α²)`.

Paper: Proposition `prop:tailbound`.
-/

namespace Erdos307

/-- **The larger root is strictly decreasing in `α²`.** -/
theorem tail_root_strictAnti {N D u v : ℝ} (hD : 0 < D) (hN : 2 * D ≤ N)
    (hu : 1 ≤ u) (huv : u < v) :
    (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * v * D)) / (2 * v)
      < (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * u * D)) / (2 * u) := by
  have hupos : (0 : ℝ) < u := lt_of_lt_of_le one_pos hu
  have hvpos : (0 : ℝ) < v := lt_trans hupos huv
  set C := N ^ 2 - 4 * D ^ 2 with hC
  have hCnn : 0 ≤ C := by rw [hC]; nlinarith [hD, hN]
  have hv0 : 0 ≤ C + 4 * v * D := by positivity
  have hu0 : 0 ≤ C + 4 * u * D := by positivity
  have hkey : u * Real.sqrt (C + 4 * v * D) < v * Real.sqrt (C + 4 * u * D) := by
    have hsq : (u * Real.sqrt (C + 4 * v * D)) ^ 2 < (v * Real.sqrt (C + 4 * u * D)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hv0, Real.sq_sqrt hu0]
      have h1 : 0 < v - u := by linarith
      have h2 : 0 ≤ (v ^ 2 - u ^ 2) * C := mul_nonneg (by nlinarith) hCnn
      have h3 : 0 < 4 * u * v * D * (v - u) := by positivity
      nlinarith [h2, h3]
    have h1 : 0 ≤ u * Real.sqrt (C + 4 * v * D) := by positivity
    have h2 : 0 ≤ v * Real.sqrt (C + 4 * u * D) := by positivity
    by_contra hle
    push Not at hle
    nlinarith [hsq, h1, h2, hle]
  have hN0 : 0 ≤ N := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hkey, huv, hupos, hvpos, Real.sqrt_nonneg (C + 4 * v * D),
    mul_le_mul_of_nonneg_left huv.le hN0]

/-- **`tD + O(1)`, with the `O(1)` explicit.** -/
theorem tail_tD {N D : ℝ} (hD : 0 < D) (hN : 2 * D < N) :
    ((N / D + Real.sqrt ((N / D) ^ 2 - 4)) / 2) * D = (N + Real.sqrt (N ^ 2 - 4 * D ^ 2)) / 2 ∧
      0 ≤ (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D)) / 2
          - (N + Real.sqrt (N ^ 2 - 4 * D ^ 2)) / 2 ∧
      (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D)) / 2 - (N + Real.sqrt (N ^ 2 - 4 * D ^ 2)) / 2
        ≤ D / Real.sqrt (N ^ 2 - 4 * D ^ 2) ∧
      D / Real.sqrt (N ^ 2 - 4 * D ^ 2) = 1 / Real.sqrt ((N / D) ^ 2 - 4) := by
  have hDne : D ≠ 0 := hD.ne'
  set X := N ^ 2 - 4 * D ^ 2 with hX
  have hXpos : 0 < X := by rw [hX]; nlinarith
  have hw : X = D ^ 2 * ((N / D) ^ 2 - 4) := by rw [hX]; field_simp
  have hsX : Real.sqrt X = D * Real.sqrt ((N / D) ^ 2 - 4) := by
    rw [hw, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
  have hsXpos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hX4 : 0 ≤ X + 4 * D := by linarith
  have hmono : Real.sqrt X ≤ Real.sqrt (X + 4 * D) := Real.sqrt_le_sqrt (by linarith)
  have hprod : (Real.sqrt (X + 4 * D) - Real.sqrt X) * (Real.sqrt (X + 4 * D) + Real.sqrt X)
      = 4 * D := by
    have := Real.sq_sqrt hX4
    have := Real.sq_sqrt hXpos.le
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsX]; field_simp
  · linarith
  · -- the difference is `2D/(√(X+4D) + √X) ≤ D/√X`
    have hsum : 2 * Real.sqrt X ≤ Real.sqrt (X + 4 * D) + Real.sqrt X := by linarith
    have hdiff : Real.sqrt (X + 4 * D) - Real.sqrt X ≤ 2 * D / Real.sqrt X := by
      rw [le_div_iff₀ hsXpos]
      have h0 : 0 ≤ Real.sqrt (X + 4 * D) - Real.sqrt X := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsum h0]
    have : (N + Real.sqrt (X + 4 * D)) / 2 - (N + Real.sqrt X) / 2
        = (Real.sqrt (X + 4 * D) - Real.sqrt X) / 2 := by ring
    rw [this]
    have h2 : 2 * D / Real.sqrt X / 2 = D / Real.sqrt X := by field_simp
    linarith [h2]
  · rw [hsX]
    have hpos : 0 < Real.sqrt ((N / D) ^ 2 - 4) := by
      rw [← mul_lt_mul_iff_of_pos_left hD, mul_zero, ← hsX]; exact hsXpos
    field_simp

/-- **`prop:tailbound`, assembled.** -/
theorem tailbound_full {D N : ℤ} (hD : 0 < D) (hDN : 2 * D < N) {q : ℕ} (hq : q.Prime)
    (hqD : ¬ (q : ℤ) ∣ 2 * D) {x y : ℤ}
    (hx : x ^ 2 = (N + 2 * D) * q + D) (hy : y ^ 2 = (N - 2 * D) * q + D) :
    ∃ m c : ℤ, m * c = 4 * D ∧ (q : ℤ) ^ 2 * m ^ 2 - 4 * N * q + c ^ 2 - 4 * D = 0 ∧
      ((q : ℤ) * m ^ 2 - 2 * N) ^ 2 = 4 * ((N + 2 * D) * (N - 2 * D) + D * m ^ 2) ∧
      m ∣ 4 * D ∧
      (∃ k : ℤ, k ^ 2 = (N + 2 * D) * (N - 2 * D) + D * m ^ 2 ∧ (q : ℤ) * m ^ 2 = 2 * (N + k)) ∧
      ∃ α β : ℤ, m = 2 * α ∧ α * β = D ∧
        α ^ 2 * (q : ℤ) ^ 2 - N * q + (β ^ 2 - D) = 0 ∧
        ((q : ℝ) = (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * (α : ℝ) ^ 2 * D)) / (2 * (α : ℝ) ^ 2) ∨
          (q : ℝ) = (N - Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * (α : ℝ) ^ 2 * D)) / (2 * (α : ℝ) ^ 2)) ∧
        (q : ℝ) ≤ (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * (α : ℝ) ^ 2 * D)) / (2 * (α : ℝ) ^ 2) ∧
        (q : ℝ) ≤ (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D)) / 2 := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  -- `q` divides one of `x + y`, `x - y`; replacing `y` by `-y` makes it the first
  have hxy : (x + y) * (x - y) = 4 * D * q := by linear_combination hx - hy
  obtain ⟨y', m, hy', hsum⟩ : ∃ y' m : ℤ, y' ^ 2 = (N - 2 * D) * q + D ∧ x + y' = q * m := by
    have hd : (q : ℤ) ∣ (x + y) * (x - y) := ⟨4 * D, by rw [hxy]; ring⟩
    rcases hqp.dvd_or_dvd hd with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨y, m, hy, hm⟩
    · exact ⟨-y, m, by rw [neg_sq]; exact hy, by linarith⟩
  set c := x - y' with hc
  have hmc : m * c = 4 * D := tail_factor hqz hx hy' hsum rfl
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmc; omega
  have heq := tail_quadratic hm0 hqz hx hy' hsum rfl
  have hdisc := tail_discriminant heq hmc
  have hdisc' : ((q : ℤ) * m ^ 2 - 2 * N) ^ 2 = 4 * ((N + 2 * D) * (N - 2 * D) + D * m ^ 2) := by
    rw [hdisc]; ring
  -- `k`
  have h2 : (2 : ℤ) ∣ (q : ℤ) * m ^ 2 - 2 * N := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    rw [hdisc']; exact ⟨2 * ((N + 2 * D) * (N - 2 * D) + D * m ^ 2), by ring⟩
  obtain ⟨k, hk⟩ := h2
  have hk2 : k ^ 2 = (N + 2 * D) * (N - 2 * D) + D * m ^ 2 := by
    have : 4 * (k ^ 2 - ((N + 2 * D) * (N - 2 * D) + D * m ^ 2)) = 0 := by
      have := hdisc'; rw [hk] at this; linear_combination this
    have := (mul_eq_zero.mp this).resolve_left (by norm_num)
    linarith
  -- `m` even, `α ∣ D`
  have hqodd : (q : ℤ) % 2 = 1 := by
    have hq2 : q ≠ 2 := by
      rintro rfl; exact hqD ⟨D, by push_cast; ring⟩
    have := hq.eq_one_or_self_of_dvd 2
    have hodd : q % 2 = 1 := by
      rcases Nat.even_or_odd q with he | ho
      · exact absurd ((Nat.Prime.even_iff hq).mp he) hq2
      · exact Nat.odd_iff.mp ho
    omega
  have hmeven := tail_m_even hqodd hmc (by rw [hc]; linarith : (q : ℤ) * m + c = 2 * x)
  obtain ⟨α, hα⟩ : ∃ α, m = 2 * α := ⟨m / 2, by omega⟩
  obtain ⟨β, hβ⟩ : ∃ β, c = 2 * β := ⟨x - q * α, by
    have : c = 2 * x - q * m := by rw [hc]; linarith
    rw [this, hα]; ring⟩
  have hαβ : α * β = D := by
    have : 4 * (α * β) = 4 * D := by rw [← hmc, hα, hβ]; ring
    linarith
  have heqα : α ^ 2 * (q : ℤ) ^ 2 - N * q + (β ^ 2 - D) = 0 := by
    have : 4 * (α ^ 2 * (q : ℤ) ^ 2 - N * q + (β ^ 2 - D)) = 0 := by
      have heq2 : (q : ℤ) ^ 2 * (2 * α) ^ 2 - 4 * N * q + (2 * β) ^ 2 - 4 * D = 0 := by
        rw [← hα, ← hβ, hc]; exact heq
      linear_combination heq2
    have := (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact this
  have hdα := tail_discriminant_alpha hαβ heqα
  -- over the reals
  have hα0 : α ≠ 0 := by rintro rfl; simp at hαβ; omega
  have hαR : (0 : ℝ) < (α : ℝ) ^ 2 := by positivity
  set X : ℝ := (N : ℝ) ^ 2 - 4 * (D : ℝ) ^ 2 + 4 * (α : ℝ) ^ 2 * D with hX
  have hdR : (2 * (α : ℝ) ^ 2 * q - N) ^ 2 = X := by
    rw [hX]; exact_mod_cast hdα
  have hX0 : 0 ≤ X := by rw [← hdR]; positivity
  have habs : |2 * (α : ℝ) ^ 2 * q - N| = Real.sqrt X := by
    rw [← hdR, Real.sqrt_sq_eq_abs]
  have hroots : (q : ℝ) = (N + Real.sqrt X) / (2 * (α : ℝ) ^ 2) ∨
      (q : ℝ) = (N - Real.sqrt X) / (2 * (α : ℝ) ^ 2) := by
    rcases abs_eq (Real.sqrt_nonneg X) |>.mp habs with h | h
    · left; field_simp; linarith
    · right; field_simp; linarith
  have hle : (q : ℝ) ≤ (N + Real.sqrt X) / (2 * (α : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := le_abs_self (2 * (α : ℝ) ^ 2 * q - N)
    rw [habs] at this; linarith
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hNR : 2 * (D : ℝ) ≤ N := by exact_mod_cast hDN.le
  have hα1 : (1 : ℝ) ≤ (α : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ α ^ 2 := by
      have := sq_nonneg α
      rcases lt_trichotomy α 0 with h | h | h
      · nlinarith
      · exact absurd h hα0
      · nlinarith
    exact_mod_cast this
  have hmax := tail_max_at_one hDR hNR hα1
  refine ⟨m, c, hmc, heq, hdisc', ⟨c, hmc.symm⟩, ⟨k, hk2, by linarith⟩, α, β, hα, hαβ, heqα,
    hroots, hle, hle.trans hmax⟩

/-- **`prop:tailbound` at level 59.** For the first 59 primes (`D = Π₅₉`, `N = N₅₉`):
`(N + √(N² - 4D² + 4D))/2 = 9.207·10¹¹²` (in `[9.2065, 9.2075)·10¹¹²`), `= 1.0497 D` (ratio in
`[1.04965, 1.04975)`), and `4N` is `7.63` times it (in `[7.625, 7.635)`). -/
theorem tail59 :
    let D : ℝ := (P59 : ℝ)
    let N : ℝ := (N59 : ℝ)
    let v : ℝ := (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D)) / 2
    (92065 * 10 ^ 108 : ℝ) ≤ v ∧ v < 92075 * 10 ^ 108 ∧
      (104965 / 100000 : ℝ) ≤ v / D ∧ v / D < 104975 / 100000 ∧
      (7625 / 1000 : ℝ) ≤ 4 * N / v ∧ 4 * N / v < 7635 / 1000 := by
  intro D N v
  have hX0 : (0 : ℝ) ≤ N ^ 2 - 4 * D ^ 2 + 4 * D := by
    simp only [D, N]; unfold N59 P59; norm_num
  have hlo : (85070 * 10 ^ 107 : ℝ) ≤ Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D) := by
    have h : ((85070 * 10 ^ 107 : ℝ)) ^ 2 ≤ N ^ 2 - 4 * D ^ 2 + 4 * D := by
      simp only [D, N]; unfold N59 P59; norm_num
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hhi : Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D) < 85071 * 10 ^ 107 := by
    have h : N ^ 2 - 4 * D ^ 2 + 4 * D < ((85071 * 10 ^ 107 : ℝ)) ^ 2 := by
      simp only [D, N]; unfold N59 P59; norm_num
    have := Real.sqrt_lt_sqrt hX0 h
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hNv : N = (N59 : ℝ) := rfl
  have hDv : D = (P59 : ℝ) := rfl
  have hvlo : (N59 + 85070 * 10 ^ 107 : ℝ) / 2 ≤ v := by
    show _ ≤ (N + _) / 2; rw [hNv]; linarith
  have hvhi : v < (N59 + 85071 * 10 ^ 107 : ℝ) / 2 := by
    show (N + _) / 2 < _; rw [hNv]; linarith
  have hDpos : (0 : ℝ) < D := by rw [hDv]; unfold P59; norm_num
  have hvpos : (0 : ℝ) < v := lt_of_lt_of_le (by unfold N59; norm_num) hvlo
  refine ⟨le_trans (by unfold N59; norm_num) hvlo, lt_of_lt_of_le hvhi (by unfold N59; norm_num),
    ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hDpos, hDv]
    exact le_trans (by unfold N59 P59; norm_num) hvlo
  · rw [div_lt_iff₀ hDpos, hDv]
    exact lt_of_lt_of_le hvhi (by unfold N59 P59; norm_num)
  · rw [le_div_iff₀ hvpos, hNv]
    have : (7625 / 1000 : ℝ) * v < 7625 / 1000 * ((N59 + 85071 * 10 ^ 107 : ℝ) / 2) :=
      mul_lt_mul_of_pos_left hvhi (by norm_num)
    have h2 : (7625 / 1000 : ℝ) * ((N59 + 85071 * 10 ^ 107 : ℝ) / 2) ≤ 4 * (N59 : ℝ) := by
      unfold N59; norm_num
    linarith
  · rw [div_lt_iff₀ hvpos, hNv]
    have : (7635 / 1000 : ℝ) * ((N59 + 85070 * 10 ^ 107 : ℝ) / 2) ≤ 7635 / 1000 * v :=
      mul_le_mul_of_nonneg_left hvlo (by norm_num)
    have h2 : 4 * (N59 : ℝ) < (7635 / 1000 : ℝ) * ((N59 + 85070 * 10 ^ 107 : ℝ) / 2) := by
      unfold N59; norm_num
    linarith

end Erdos307
