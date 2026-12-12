import Erdos307.L61Root
import Erdos307.L61Sides
import Erdos307.Rigidity
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# `prop:l61cf` (c): the analytic reduction to continued fractions

Two tails on opposite sides: `a = g u`, `b = h v` (`g h = W`), so that `a' = b`, `b' = a` read
`g' u + g = h v`, `h' v + h = g u` (as in `l61cf_b`). Let `S = S(W) = g'/g + h'/h > 2`,
`Δ₀ = √(S² − 4)`, and `r₋ < r₊` the roots of `Y² − S Y + 1`. With `h ≤ g` and
`σ(a), σ(b) ≤ 2.01` (from `S(U) ≤ T₆₁ < 2.01`):

* `l61cf_c_core` (the proof of (c) up to the computation, over `ℝ`): if `v Δ₀ > 6.3 W` then
  `|h'/h − r| < 1/(2h²)` for a root `r`. The steps are the paper's: `(y − r₋)(y − r₊) = θ > 0` for
  `y = h'/h`, `θ = g'/(gv) + h'/(hu) + 1/(uv)`; `|y − r| < θ/Δ₀`; `h²θ v < 3.01 W`.
* `l61cf_c_u_le`: `u ≤ 2.01 v`; hence `v Δ₀ ≤ 6.3 W` gives `max(u, v) Δ₀ ≤ 12.67 W`.
* `l61cf_c_legendre`: with `gcd(h', h) = 1` (rigidity) the approximation makes `h'/h` a convergent of
  `r` (Legendre's theorem, Mathlib `Real.exists_rat_eq_convergent`).
* `l61cf_c_dichotomy`: for a solution with `|U| = 61`, `P = G ∪ {u}`, `Q = H ∪ {v}`, `W = G ∪ H`,
  `D(H) ≤ D(G)`: either `max(u, v)·Δ₀ ≤ 12.67·D(W)`, or `N(H)/D(H)` is a convergent of a root of
  `Y² − S(W) Y + 1`.
* `l61cf_c_of`: (c) follows from the named hypothesis `CFNoConvergent` (the second alternative
  never occurs for a solution), which is what the computation of the paper checks (over the
  `31,441` families left by the law modulo `4`, all convergents with `q ≤ √W`, `q ∣ W`, `p = q'`:
  no integral split).

Honest status: (c) is reduced to `CFNoConvergent`; the computation itself (the `31,441` families, the
law modulo `4` of `rem:l61modfour` that selects them, the convergent enumeration) is not formalised.
`prop:l61cf` therefore remains partial: (a), (b) proved; (c) conditional on `CFNoConvergent`.
The side condition `h ≤ g` is the paper's "exchanging the sides if necessary"; here it is a
hypothesis (`D(H) ≤ D(G)`), the other case being the same statement with `P`, `Q` exchanged.

Paper: Proposition `prop:l61cf` (c), the analytic part.
-/

namespace Erdos307
open Finset

/-- **(c), the analytic core.** Over `ℝ`. -/
theorem l61cf_c_core {g h gd hd u v S Δ : ℝ} (hg : 0 < g) (hh : 0 < h) (hgd : 0 ≤ gd) (hhd : 0 ≤ hd)
    (hu : 0 < u) (hv : 0 < v) (e1 : gd * u + g = h * v) (e2 : hd * v + h = g * u) (hhg : h ≤ g)
    (hS : S = gd / g + hd / h) (hΔ : 0 < Δ) (hΔ2 : Δ ^ 2 = S ^ 2 - 4)
    (hσ : h * v ≤ 201 / 100 * (g * u)) (hbig : 63 / 10 * (g * h) < v * Δ) :
    ∃ r : ℝ, r ^ 2 - S * r + 1 = 0 ∧ |hd / h - r| < 1 / (2 * h ^ 2) := by
  set X := gd / g with hX
  set Y := hd / h with hY
  have hXg : X * g = gd := by rw [hX]; field_simp
  have hYh : Y * h = hd := by rw [hY]; field_simp
  have hX0 : 0 ≤ X := div_nonneg hgd hg.le
  have hY0 : 0 ≤ Y := div_nonneg hhd hh.le
  -- θ = Y² − S Y + 1 = 1 − X Y
  set θ := Y ^ 2 - S * Y + 1 with hθ
  have hθXY : θ = 1 - X * Y := by rw [hθ, hS]; ring
  -- θ · (g h u v) = g² u + h² v − g h
  have hθval : θ * (g * h * u * v) = g ^ 2 * u + h ^ 2 * v - g * h := by
    rw [hθXY]
    have e1' : X * g * u + g = h * v := by rw [hXg]; exact e1
    have e2' : Y * h * v + h = g * u := by rw [hYh]; exact e2
    linear_combination (-(Y * h * v)) * e1' + (g - h * v) * e2'
  have hghuv : 0 < g * h * u * v := by positivity
  -- θ > 0: g² u + h² v − g h > 0 since g u > h (e2) and so g² u > g h
  have hθpos : 0 < θ := by
    have hgu : h ≤ g * u := by nlinarith [mul_nonneg hhd hv.le]
    have : 0 < g ^ 2 * u + h ^ 2 * v - g * h := by
      nlinarith [mul_le_mul_of_nonneg_left hgu hg.le, mul_pos (mul_pos hh hh) hv]
    rw [← hθval] at this
    exact pos_of_mul_pos_left this hghuv.le
  -- h² θ v < 3.01 g h
  have hθbound : θ * h ^ 2 * v < 301 / 100 * (g * h) := by
    -- multiply by g u > 0
    have hgu : 0 < g * u := by positivity
    have h3 : h ^ 3 * v ≤ 201 / 100 * (g ^ 2 * h * u) := by
      have hh2 : h ^ 2 ≤ g * h := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hσ (sq_nonneg h),
        mul_le_mul_of_nonneg_right hh2 (show 0 ≤ 201 / 100 * (g * u) by positivity)]
    have key : θ * h ^ 2 * v * (g * u) = h * (g ^ 2 * u + h ^ 2 * v - g * h) := by
      rw [← hθval]; ring
    have : θ * h ^ 2 * v * (g * u) < 301 / 100 * (g * h) * (g * u) := by
      rw [key]; nlinarith [mul_pos hg hh, mul_pos (mul_pos hg hh) hh]
    exact lt_of_mul_lt_mul_right this hgu.le
  -- the roots r₁ = (S − Δ)/2 < r₂ = (S + Δ)/2
  have hprod : (Y - (S - Δ) / 2) * (Y - (S + Δ) / 2) = θ := by
    rw [hθ]; linear_combination (-1 / 4 : ℝ) * hΔ2
  have hr1 : ((S - Δ) / 2) ^ 2 - S * ((S - Δ) / 2) + 1 = 0 := by linear_combination (1 / 4 : ℝ) * hΔ2
  have hr2 : ((S + Δ) / 2) ^ 2 - S * ((S + Δ) / 2) + 1 = 0 := by linear_combination (1 / 4 : ℝ) * hΔ2
  have hnear : ∃ r : ℝ, r ^ 2 - S * r + 1 = 0 ∧ |Y - r| * Δ < θ := by
    by_cases hcase : (S + Δ) / 2 < Y
    · refine ⟨(S + Δ) / 2, hr2, ?_⟩
      have hpos : 0 < Y - (S + Δ) / 2 := by linarith
      rw [abs_of_pos hpos]
      have hfar : Δ < Y - (S - Δ) / 2 := by linarith
      nlinarith [mul_lt_mul_of_pos_left hfar hpos]
    · push Not at hcase
      have hlt : Y < (S - Δ) / 2 := by
        by_contra hge
        push Not at hge
        have : (Y - (S - Δ) / 2) * (Y - (S + Δ) / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      refine ⟨(S - Δ) / 2, hr1, ?_⟩
      have hpos : 0 < (S - Δ) / 2 - Y := by linarith
      rw [abs_of_neg (by linarith)]
      have hfar : Δ < (S + Δ) / 2 - Y := by linarith
      have e : ((S - Δ) / 2 - Y) * ((S + Δ) / 2 - Y) = θ := by rw [← hprod]; ring
      have hm := mul_lt_mul_of_pos_left hfar hpos
      rw [e] at hm
      linarith
  obtain ⟨r, hr, hrΔ⟩ := hnear
  refine ⟨r, hr, ?_⟩
  have hvΔ : 0 < v * Δ := by positivity
  have hA : |Y - r| * (2 * h ^ 2) * (v * Δ) < 2 * (θ * h ^ 2 * v) := by
    have := mul_lt_mul_of_pos_right hrΔ (show 0 < 2 * h ^ 2 * v by positivity)
    calc |Y - r| * (2 * h ^ 2) * (v * Δ) = |Y - r| * Δ * (2 * h ^ 2 * v) := by ring
      _ < θ * (2 * h ^ 2 * v) := this
      _ = 2 * (θ * h ^ 2 * v) := by ring
  have hB : |Y - r| * (2 * h ^ 2) < 1 := by
    have : |Y - r| * (2 * h ^ 2) * (v * Δ) < 1 * (v * Δ) := by linarith
    exact lt_of_mul_lt_mul_right this hvΔ.le
  rw [lt_div_iff₀ (by positivity)]
  exact hB

/-- **(c), the other tail.** With `σ(b) = g u/(h v) ≤ 2.01` and `h ≤ g`: `u ≤ 2.01 v`. Hence
`v Δ₀ ≤ 6.3 W` gives `max(u, v) Δ₀ ≤ 12.67 W`. -/
theorem l61cf_c_u_le {g h u v Δ : ℝ} (hg : 0 < g) (hh : 0 < h) (hv : 0 < v) (hΔ : 0 < Δ)
    (hhg : h ≤ g) (hσ : g * u ≤ 201 / 100 * (h * v)) (hsmall : v * Δ ≤ 63 / 10 * (g * h)) :
    u ≤ 201 / 100 * v ∧ max u v * Δ ≤ 1267 / 100 * (g * h) := by
  have hu : u ≤ 201 / 100 * v := by
    have : g * u ≤ g * (201 / 100 * v) := by nlinarith
    exact le_of_mul_le_mul_left this hg
  refine ⟨hu, ?_⟩
  rcases le_total u v with h' | h'
  · rw [max_eq_right h']; nlinarith [mul_pos hg hh]
  · rw [max_eq_left h']
    have : u * Δ ≤ 201 / 100 * v * Δ := mul_le_mul_of_nonneg_right hu hΔ.le
    nlinarith [mul_pos hg hh]

/-- **(c), Legendre.** If `gcd(h', h) = 1` and `|h'/h − r| < 1/(2h²)`, then `h'/h` is a convergent
of `r`. -/
theorem l61cf_c_legendre {hd h : ℕ} (hh : 0 < h) (hcop : Nat.Coprime hd h) {r : ℝ}
    (happ : |(hd : ℝ) / h - r| < 1 / (2 * (h : ℝ) ^ 2)) :
    ∃ n, ((hd : ℚ) / h) = r.convergent n := by
  have hden : ((hd : ℚ) / h).den = h := by
    have := Rat.den_div_eq_of_coprime (a := (hd : ℤ)) (b := (h : ℤ)) (by exact_mod_cast hh)
      (by simpa using hcop)
    have h2 : (((hd : ℤ) : ℚ) / ((h : ℤ) : ℚ)).den = h := Int.natCast_inj.mp this
    simpa only [Int.cast_natCast] using h2
  apply Real.exists_rat_eq_convergent
  rw [hden, abs_sub_comm]
  push_cast
  exact happ

/-- The named computational statement of (c): for a solution with `|U| = 61` and two tails on
opposite sides (`P = G ∪ {u}`, `Q = H ∪ {v}`, `D(H) ≤ D(G)`), `N(H)/D(H)` is never a convergent of a
root of `Y² − S(W) Y + 1`, `W = G ∪ H`. The paper checks this by computation over the `31,441`
families left by the law modulo `4`; it is not proved here. -/
def CFNoConvergent : Prop :=
  ∀ P Q G H : Finset ℕ, ∀ u v : ℕ, Sol P Q → (P ∪ Q).card = 61 →
    u ∉ G → v ∉ H → P = G ∪ {u} → Q = H ∪ {v} → dprod H ≤ dprod G →
    ∀ r : ℝ, r ^ 2 - ((mass G + mass H : ℚ) : ℝ) * r + 1 = 0 →
      ∀ n, ((csum H : ℚ) / dprod H) ≠ r.convergent n

lemma mass_eq_div {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : mass S = (csum S : ℚ) / dprod S := by
  unfold mass; exact recipSum_eq S hS

/-- `σ ≤ 2.01` for a side at `|U| = 61`, in the form `100 D(Q) ≤ 201 D(P)`. -/
lemma side_mass_le {P Q : Finset ℕ} (hs : Sol P Q) (hc : (P ∪ Q).card = 61) :
    100 * dprod Q ≤ 201 * dprod P := by
  obtain ⟨hdisj, h1, -⟩ := hs.structure
  have hT : T61 < 201 / 100 := by unfold T61 N59 P59; norm_num
  have hMU := mass_le_T61 hs.primes hc
  have hmU : mass (P ∪ Q) = mass P + mass Q := by unfold mass; exact Finset.sum_union hdisj
  have hmQ : 0 ≤ mass Q := by unfold mass; positivity
  have hm : mass P = (dprod Q : ℚ) / dprod P := by rw [mass_eq_div hs.1, h1]
  have hle : (dprod Q : ℚ) / dprod P ≤ 201 / 100 := by rw [← hm]; linarith
  have hpos : (0 : ℚ) < dprod P := by exact_mod_cast dprod_pos hs.1
  rw [div_le_iff₀ hpos] at hle
  have : (100 : ℚ) * dprod Q ≤ 201 * dprod P := by linarith
  exact_mod_cast this

/-- **(c), the dichotomy for a solution.** `|U| = 61`, `P = G ∪ {u}`, `Q = H ∪ {v}` (tails on
opposite sides), `D(H) ≤ D(G)`, `Δ₀ > 0` with `Δ₀² = S(W)² − 4`: either
`max(u, v)·Δ₀ ≤ 12.67·D(G)D(H)`, or `N(H)/D(H)` is a convergent of a root of `Y² − S(W) Y + 1`. -/
theorem l61cf_c_dichotomy {P Q G H : Finset ℕ} {u v : ℕ} (hs : Sol P Q) (hc : (P ∪ Q).card = 61)
    (huG : u ∉ G) (hvH : v ∉ H) (hP : P = G ∪ {u}) (hQ : Q = H ∪ {v}) (hHG : dprod H ≤ dprod G)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ2 : Δ ^ 2 = ((mass G + mass H : ℚ) : ℝ) ^ 2 - 4) :
    (max (u : ℝ) v * Δ ≤ 1267 / 100 * ((dprod G : ℝ) * dprod H)) ∨
      ∃ r : ℝ, r ^ 2 - ((mass G + mass H : ℚ) : ℝ) * r + 1 = 0 ∧
        ∃ n, ((csum H : ℚ) / dprod H) = r.convergent n := by
  obtain ⟨hdisj, h1, h2⟩ := hs.structure
  have huP : u ∈ P := by rw [hP]; simp
  have hvQ : v ∈ Q := by rw [hQ]; simp
  have hup := hs.1 u huP
  have hvp := hs.2.1 v hvQ
  have hG : ∀ p ∈ G, p.Prime := fun p hp => hs.1 p (by rw [hP]; exact Finset.mem_union_left _ hp)
  have hH : ∀ p ∈ H, p.Prime := fun p hp => hs.2.1 p (by rw [hQ]; exact Finset.mem_union_left _ hp)
  have hcP := csum_insert_prime huG hup.pos
  have hdP := dprod_insert_prime huG
  have hcQ := csum_insert_prime hvH hvp.pos
  have hdQ := dprod_insert_prime hvH
  rw [← hP] at hcP hdP
  rw [← hQ] at hcQ hdQ
  have e1n : csum G * u + dprod G = dprod H * v := by rw [← hdQ, ← h1, hcP]; ring
  have e2n : csum H * v + dprod H = dprod G * u := by rw [← hdP, ← h2, hcQ]; ring
  have hg : (0 : ℝ) < dprod G := by exact_mod_cast dprod_pos hG
  have hh : (0 : ℝ) < dprod H := by exact_mod_cast dprod_pos hH
  have e1 : (csum G : ℝ) * u + dprod G = dprod H * v := by exact_mod_cast e1n
  have e2 : (csum H : ℝ) * v + dprod H = dprod G * u := by exact_mod_cast e2n
  have hhg : (dprod H : ℝ) ≤ dprod G := by exact_mod_cast hHG
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hup.pos
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hvp.pos
  have hσa : (dprod H : ℝ) * v ≤ 201 / 100 * ((dprod G : ℝ) * u) := by
    have hn := side_mass_le hs hc
    rw [hdP, hdQ] at hn
    have : (100 : ℝ) * ((dprod H : ℝ) * v) ≤ 201 * ((dprod G : ℝ) * u) := by exact_mod_cast hn
    linarith
  have hσb : (dprod G : ℝ) * u ≤ 201 / 100 * ((dprod H : ℝ) * v) := by
    have hc' : (Q ∪ P).card = 61 := by rw [Finset.union_comm]; exact hc
    have hn := side_mass_le hs.symm hc'
    rw [hdP, hdQ] at hn
    have : (100 : ℝ) * ((dprod G : ℝ) * u) ≤ 201 * ((dprod H : ℝ) * v) := by exact_mod_cast hn
    linarith
  have hS : (((mass G + mass H : ℚ)) : ℝ) = (csum G : ℝ) / dprod G + (csum H : ℝ) / dprod H := by
    rw [mass_eq_div hG, mass_eq_div hH]; push_cast; rfl
  by_cases hsmall : (v : ℝ) * Δ ≤ 63 / 10 * ((dprod G : ℝ) * dprod H)
  · left
    exact (l61cf_c_u_le hg hh hv0 hΔ hhg hσb hsmall).2
  · right
    push Not at hsmall
    obtain ⟨r, hr, happ⟩ := l61cf_c_core hg hh (by positivity) (by positivity) hu0 hv0 e1 e2 hhg hS
      hΔ hΔ2 hσa hsmall
    exact ⟨r, hr, l61cf_c_legendre (dprod_pos hH) (rigidity_coprime H hH) happ⟩

/-- **`prop:l61cf` (c), conditional on `CFNoConvergent`.** Two tails on opposite sides with
`D(H) ≤ D(G)`: `max(u, v)·Δ₀ ≤ 12.67·W`. -/
theorem l61cf_c_of (hCF : CFNoConvergent) {P Q G H : Finset ℕ} {u v : ℕ} (hs : Sol P Q)
    (hc : (P ∪ Q).card = 61) (huG : u ∉ G) (hvH : v ∉ H) (hP : P = G ∪ {u}) (hQ : Q = H ∪ {v})
    (hHG : dprod H ≤ dprod G) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔ2 : Δ ^ 2 = ((mass G + mass H : ℚ) : ℝ) ^ 2 - 4) :
    max (u : ℝ) v * Δ ≤ 1267 / 100 * ((dprod G : ℝ) * dprod H) := by
  rcases l61cf_c_dichotomy hs hc huG hvH hP hQ hHG hΔ hΔ2 with h | ⟨r, hr, n, hn⟩
  · exact h
  · exact absurd hn (hCF P Q G H u v hs hc huG hvH hP hQ hHG r hr n)

end Erdos307
