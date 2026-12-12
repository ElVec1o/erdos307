import Erdos307.PairForm
import Erdos307.Extremal
import Erdos307.Numeral
import Erdos307.Gap
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The Gaussian multiplier, the co-ladder, and the deviation half-plane

`prop:multiplier`, `prop:coladder`, `prop:halfplane`. Throughout `a = ∏P`, `b = ∏Q` for disjoint
prime sets (coprime squarefree), `a' = csum P`, `b' = csum Q`, `(ab)' = csum (P ∪ Q)`.

## `prop:multiplier` (`z = a + bi`, `𝒟z = a' + b'i` in `GaussianInt`)
* `mult_identity`: `z·𝒟z = (aa' − bb') + i(a'b + ab')`; with Leibniz (`mult_identity_sets`) the
  imaginary part is `(ab)'`.
* `mult_pyth_iff`: `(a, b)` is Pythagorean iff `𝒟z = μ z̄` with `μ = k + i` for an integer `k`
  (via `pair_form_iff`); on the rung, `aa' − bb' = k(a² + b²)` (`mult_k`), the norm identity
  `a'² + b'² = (k² + 1)(a² + b²)` (`mult_norm`), `gcd(a', b') ∣ k² + 1` (`mult_gcd`).
* `mult_unit_iff`: `k + i` is a unit of `ℤ[i]` iff `k = 0`; `mult_isometry_iff`: `𝒟` preserves
  the norm iff `k = 0`, and otherwise expands it by `k² + 1 > 1`. (The words "and so cannot be
  periodic" are a gloss on this expansion, not a separate statement.)

## `prop:coladder`
* `coladder_RW`: with the quotient rule `(a/b)' := (a'b − ab')/b²` (the arithmetic derivative of a
  rational in lowest terms), `u = a/b` satisfies `u' = 1 − u²` iff `a'b − ab' = b² − a²`.
* `coladder_WL`: for coprime `a ≠ 0`, (W) iff `∃ k, a' = b + ak ∧ b' = a + bk`.
* `coladder_inv`: (iii) (W) for `(a, b)` is (W) for `(b, a)`, i.e. `(1/u)' = 1 − (1/u)²`.
* `coladder_k_nonneg`, `coladder_mass`, `coladder_card`: (i) `k ≥ 0`, `σ(a) + σ(b) = a/b + b/a + 2k
  > 2`, hence `ω(ab) ≥ 59`; `coladder_k_pos`: if `k ≥ 1` (and `a < b`) then `σ(a) > 2`,
  `ω(a) ≥ 59`, `a ≥ Π₅₉ > 8.77·10¹¹²`. Also `P59_gt`.
* `coladder_cycle`, `coladder_forms`: (ii) a two-cycle is the common point of the two ladders at
  `k = 0`; the multiplier forms `𝒟z = kz + i z̄` (norm `(k² + 1)N(z) + 4kab`) and `𝒟z = (k + i)z̄`.

## `prop:halfplane`
* `halfplane_mass`: for an integral pair at `(s, t)`, `σ(a) + σ(b) = a/b + b/a + s + t > 2 + s + t`;
  `halfplane_card`: `s + t ≥ 0` gives `ω(ab) ≥ 59` and `ab ≥ Π₅₉`.
* `chain_iff`: the `(0, −1)` stratum with `b = a'` is `a'' + a' = a`, equivalently
  `σ(a)(1 + σ(a')) = 1`; `chain_of_ppn`: a primary pseudoperfect `a` (`a' = a − 1`) with `a − 1`
  prime solves it; `halfplane_chain_6`, `halfplane_chain_42`, `halfplane_chain_47058`, `halfplane_chain_15590`: the four listed solutions
  are solutions (`15590' = 10923 = 3·11·331`, `10923' = 4667`).

Not formalised (`prop:halfplane`): the census (21 strata over `ab ≤ 10⁷`, the strata `(1, −13)` etc.,
"its solutions up to `10⁷` are exactly ..."), the OEIS remark, and that `1806`, `2` fail. So
`prop:halfplane` is formalised except its census.

Paper: Proposition `prop:multiplier`, Proposition `prop:coladder`, Proposition `prop:halfplane`.
-/

namespace Erdos307
open Finset

/-! ### `prop:multiplier` -/

/-- **`prop:multiplier`, the identity.** `(a + bi)(a' + b'i) = (aa' − bb') + i(ab' + a'b)`. -/
theorem mult_identity (a b ad bd : ℤ) :
    (⟨a, b⟩ : GaussianInt) * ⟨ad, bd⟩ = ⟨a * ad - b * bd, a * bd + ad * b⟩ := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- The imaginary part is `(ab)'` (Leibniz). -/
theorem mult_identity_sets {P Q : Finset ℕ} (hd : Disjoint P Q) :
    (⟨dprod P, dprod Q⟩ : GaussianInt) * ⟨csum P, csum Q⟩ =
      ⟨dprod P * csum P - dprod Q * csum Q, csum (P ∪ Q)⟩ := by
  rw [mult_identity]
  have h := csum_union_eq hd
  ext
  · rfl
  · show (dprod P : ℤ) * csum Q + csum P * dprod Q = csum (P ∪ Q)
    rw [h]; push_cast; ring

/-- **`prop:multiplier`, the characterisation.** Pythagorean iff `𝒟z = (k + i) z̄`. -/
theorem mult_pyth_iff {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hd : Disjoint P Q) :
    (dprod P : ℤ) ^ 2 + (dprod Q : ℤ) ^ 2 = (csum (P ∪ Q) : ℤ) ↔
      ∃ k : ℤ, (⟨csum P, csum Q⟩ : GaussianInt) = ⟨k, 1⟩ * star ⟨dprod P, dprod Q⟩ := by
  rw [pair_form_iff hP hQ hd]
  refine exists_congr fun k => ?_
  rw [Zsqrtd.ext_iff]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> [rw [h1]; rw [h2]] <;> ring
  · rintro ⟨h1, h2⟩; constructor <;> [rw [h1]; rw [h2]] <;> ring

/-- On the rung, `aa' − bb' = k(a² + b²)`. -/
theorem mult_k {a b k : ℤ} : a * (b + a * k) - b * (a - b * k) = k * (a ^ 2 + b ^ 2) := by ring

/-- The norm identity `a'² + b'² = (k² + 1)(a² + b²)`. -/
theorem mult_norm {a b k : ℤ} : (b + a * k) ^ 2 + (a - b * k) ^ 2 = (k ^ 2 + 1) * (a ^ 2 + b ^ 2) := by
  ring

/-- `gcd(a', b') ∣ k² + 1` for coprime `a`, `b`. -/
theorem mult_gcd {a b k g : ℤ} (hab : IsCoprime a b) (h1 : g ∣ b + a * k) (h2 : g ∣ a - b * k) :
    g ∣ k ^ 2 + 1 := by
  obtain ⟨u, v, huv⟩ := hab
  have ha : g ∣ a * (k ^ 2 + 1) := by
    have : a * (k ^ 2 + 1) = k * (b + a * k) + (a - b * k) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 _) h2
  have hb : g ∣ b * (k ^ 2 + 1) := by
    have : b * (k ^ 2 + 1) = (b + a * k) - k * (a - b * k) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)
  have : k ^ 2 + 1 = u * (a * (k ^ 2 + 1)) + v * (b * (k ^ 2 + 1)) := by linear_combination -(k ^ 2 + 1) * huv
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

/-- **`prop:multiplier`, the unit.** `k + i` is a unit of `ℤ[i]` iff `k = 0`. -/
theorem mult_unit_iff (k : ℤ) : IsUnit (⟨k, 1⟩ : GaussianInt) ↔ k = 0 := by
  rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), Zsqrtd.norm_def]
  simp only
  constructor
  · intro h; nlinarith [sq_nonneg k]
  · rintro rfl; norm_num

/-- **`prop:multiplier`, the isometry.** With `N(z) > 0`: `a'² + b'² = a² + b²` iff `k = 0`, and
`a'² + b'² > a² + b²` otherwise. -/
theorem mult_isometry_iff {a b k : ℤ} (h : 0 < a ^ 2 + b ^ 2) :
    ((b + a * k) ^ 2 + (a - b * k) ^ 2 = a ^ 2 + b ^ 2 ↔ k = 0) ∧
      (k ≠ 0 → a ^ 2 + b ^ 2 < (b + a * k) ^ 2 + (a - b * k) ^ 2) := by
  rw [mult_norm]
  constructor
  · constructor
    · intro he
      have : k ^ 2 * (a ^ 2 + b ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      · linarith
    · rintro rfl; ring
  · intro hk
    have : 0 < k ^ 2 := by positivity
    nlinarith

/-! ### `prop:coladder` -/

/-- **`prop:coladder`, (R) ⇔ (W).** With the quotient rule as the derivative of `u = a/b`. -/
theorem coladder_RW {a b ad bd : ℚ} (hb : b ≠ 0) :
    (ad * b - a * bd) / b ^ 2 = 1 - (a / b) ^ 2 ↔ ad * b - a * bd = b ^ 2 - a ^ 2 := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [div_pow, one_sub_div hb2, div_left_inj' hb2]

/-- **`prop:coladder`, (W) ⇔ (L)** for coprime `a, b`, `a ≠ 0`. -/
theorem coladder_WL {a b ad bd : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) :
    ad * b - a * bd = b ^ 2 - a ^ 2 ↔ ∃ k : ℤ, ad = b + a * k ∧ bd = a + b * k := by
  constructor
  · intro h
    have key : b * (ad - b) = a * (bd - a) := by linear_combination h
    have hdvd : a ∣ b * (ad - b) := ⟨_, key⟩
    obtain ⟨k, hk⟩ := hab.dvd_of_dvd_mul_left hdvd
    refine ⟨k, by linarith, ?_⟩
    have h2 : a * (bd - a) = a * (b * k) := by rw [← key, hk]; ring
    have := mul_left_cancel₀ ha h2
    linarith
  · rintro ⟨k, h1, h2⟩; rw [h1, h2]; ring

/-- **`prop:coladder` (iii).** (W) is symmetric: `(1/u)' = 1 − (1/u)²` follows from (R). -/
theorem coladder_inv {a b ad bd : ℤ} (h : ad * b - a * bd = b ^ 2 - a ^ 2) :
    bd * a - b * ad = a ^ 2 - b ^ 2 := by linear_combination -h

/-- **`prop:coladder` (i), positivity.** With `0 < a < b` and `b' = a + bk ≥ 0`: `k ≥ 0`. -/
theorem coladder_k_nonneg {a b bd k : ℤ} (ha : 0 < a) (hab : a < b) (hbd : 0 ≤ bd) (h : bd = a + b * k) :
    0 ≤ k := by
  by_contra hk
  push Not at hk
  have : b * k ≤ b * (-1) := mul_le_mul_of_nonneg_left (by omega) (by linarith)
  linarith

/-- **`prop:coladder` (i), the mass.** `σ(a) + σ(b) = a/b + b/a + 2k > 2` for `0 < a ≠ b`, `k ≥ 0`. -/
theorem coladder_mass {a b k : ℚ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hk : 0 ≤ k) :
    (b + a * k) / a + (a + b * k) / b = a / b + b / a + 2 * k ∧
      2 < (b + a * k) / a + (a + b * k) / b := by
  have e : (b + a * k) / a + (a + b * k) / b = a / b + b / a + 2 * k := by
    field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h2 : 2 < a / b + b / a := by
    rw [div_add_div _ _ hb.ne' ha.ne', lt_div_iff₀ (by positivity)]
    have : 0 < (a - b) ^ 2 := by positivity
    nlinarith
  linarith

lemma recip_union {P Q : Finset ℕ} (hd : Disjoint P Q) :
    (∑ p ∈ P ∪ Q, (p : ℚ)⁻¹) = (∑ p ∈ P, (p : ℚ)⁻¹) + ∑ p ∈ Q, (p : ℚ)⁻¹ :=
  Finset.sum_union hd

lemma primes_union {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    ∀ r ∈ P ∪ Q, r.Prime := by
  intro r hr; rcases Finset.mem_union.mp hr with h | h; exacts [hP r h, hQ r h]

/-- **`prop:coladder` (i), the barrier.** A co-ladder pair (`a < b`, `a' = b + ak`, `b' = a + bk`)
has `ω(ab) ≥ 59`. -/
theorem coladder_card {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hd : Disjoint P Q) (hlt : dprod P < dprod Q) {k : ℤ}
    (h1 : (csum P : ℤ) = dprod Q + dprod P * k) (h2 : (csum Q : ℤ) = dprod P + dprod Q * k) :
    59 ≤ (P ∪ Q).card := by
  have hk := coladder_k_nonneg (a := (dprod P : ℤ)) (by exact_mod_cast dprod_pos hP) (by exact_mod_cast hlt) (by positivity) h2
  refine card_ge_59_of_recipSum_ge_two (primes_union hP hQ) ?_
  rw [recip_union hd, recipSum_eq _ hP, recipSum_eq _ hQ]
  have ha : (0 : ℚ) < dprod P := by exact_mod_cast dprod_pos hP
  have hb : (0 : ℚ) < dprod Q := by exact_mod_cast dprod_pos hQ
  have hne : (dprod P : ℚ) ≠ dprod Q := by exact_mod_cast hlt.ne
  have h1q : (csum P : ℚ) = dprod Q + dprod P * k := by exact_mod_cast h1
  have h2q : (csum Q : ℚ) = dprod P + dprod Q * k := by exact_mod_cast h2
  rw [h1q, h2q]
  exact (coladder_mass ha hb hne (by exact_mod_cast hk)).2.le

/-- `Π₅₉ > 8.77·10¹¹²`. -/
theorem P59_gt : 877 * 10 ^ 110 < P59 := by unfold P59; norm_num

/-- A set of at least `59` primes has product at least `Π₅₉`. -/
theorem P59_le_of_card {U : Finset ℕ} (hU : ∀ q ∈ U, q.Prime) (hc : 59 ≤ U.card) : P59 ≤ dprod U := by
  have h1 := prod_first_primes_le hU
  have h2 : ∏ i ∈ Finset.range 59, Nat.nth Nat.Prime i ≤
      ∏ i ∈ Finset.range U.card, Nat.nth Nat.Prime i :=
    Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.range_subset_range.mpr hc) (fun i _ _ => (Nat.prime_nth_prime i).one_lt.le)
  rw [prod_first59_nat] at h2
  unfold dprod; omega

/-- **`prop:coladder` (i), `k ≥ 1`.** Then `σ(a) = k + b/a > 2`, so the smaller member alone has
`ω(a) ≥ 59` and `a ≥ Π₅₉ > 8.77·10¹¹²`. -/
theorem coladder_k_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {b k : ℤ} (hlt : (dprod P : ℤ) < b)
    (hk : 1 ≤ k) (h1 : (csum P : ℤ) = b + dprod P * k) :
    59 ≤ P.card ∧ P59 ≤ dprod P ∧ 877 * 10 ^ 110 < dprod P := by
  have hc : 59 ≤ P.card := by
    refine card_ge_59_of_recipSum_ge_two hP ?_
    rw [recipSum_eq _ hP]
    have ha : (0 : ℚ) < dprod P := by exact_mod_cast dprod_pos hP
    rw [le_div_iff₀ ha]
    have : (2 : ℤ) * dprod P ≤ csum P := by nlinarith
    exact_mod_cast this
  have := P59_le_of_card hP hc
  exact ⟨hc, this, lt_of_lt_of_le P59_gt this⟩

/-- **`prop:coladder` (ii).** A two-cycle is exactly the common point of the antisymmetric ladder
(`a' = b + ak`, `b' = a − bk`) and the co-ladder (`a' = b + ak'`, `b' = a + bk'`) at `k = k' = 0`. -/
theorem coladder_cycle {a b ad bd : ℤ} :
    (ad = b ∧ bd = a) ↔
      ((ad = b + a * 0 ∧ bd = a - b * 0) ∧ (ad = b + a * 0 ∧ bd = a + b * 0)) := by
  simp

/-- **`prop:coladder` (ii), multiplier forms.** Co-ladder: `𝒟z = kz + i z̄`, with norm
`(k² + 1)N(z) + 4kab`; the antisymmetric ladder: `𝒟z = (k + i) z̄`. -/
theorem coladder_forms (a b k : ℤ) :
    (⟨b + a * k, a + b * k⟩ : GaussianInt) = ⟨k, 0⟩ * ⟨a, b⟩ + ⟨0, 1⟩ * star ⟨a, b⟩ ∧
      (b + a * k) ^ 2 + (a + b * k) ^ 2 = (k ^ 2 + 1) * (a ^ 2 + b ^ 2) + 4 * k * a * b ∧
      (⟨b + a * k, a - b * k⟩ : GaussianInt) = ⟨k, 1⟩ * star ⟨a, b⟩ := by
  refine ⟨?_, by ring, ?_⟩ <;>
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] <;> ring

/-! ### `prop:halfplane` -/

/-- **`prop:halfplane`, the mass.** `a' = b + as`, `b' = a + bt`: `σ(a) + σ(b) = a/b + b/a + s + t`,
and `> 2 + s + t` for `a ≠ b`. -/
theorem halfplane_mass {a b s t : ℚ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (b + a * s) / a + (a + b * t) / b = a / b + b / a + s + t ∧
      2 + (s + t) < (b + a * s) / a + (a + b * t) / b := by
  have e : (b + a * s) / a + (a + b * t) / b = a / b + b / a + s + t := by field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h2 : 2 < a / b + b / a := by
    rw [div_add_div _ _ hb.ne' ha.ne', lt_div_iff₀ (by positivity)]
    have : 0 < (a - b) ^ 2 := by positivity
    nlinarith
  linarith

/-- **`prop:halfplane`, the protected half-plane.** An integral pair with `s + t ≥ 0` has
`ω(ab) ≥ 59` and `ab ≥ Π₅₉ > 7.9·10¹¹²`. -/
theorem halfplane_card {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hd : Disjoint P Q) (hne : dprod P ≠ dprod Q) {s t : ℤ}
    (h1 : (csum P : ℤ) = dprod Q + dprod P * s) (h2 : (csum Q : ℤ) = dprod P + dprod Q * t)
    (hst : 0 ≤ s + t) :
    59 ≤ (P ∪ Q).card ∧ P59 ≤ dprod P * dprod Q := by
  have hc : 59 ≤ (P ∪ Q).card := by
    refine card_ge_59_of_recipSum_ge_two (primes_union hP hQ) ?_
    rw [recip_union hd, recipSum_eq _ hP, recipSum_eq _ hQ]
    have ha : (0 : ℚ) < dprod P := by exact_mod_cast dprod_pos hP
    have hb : (0 : ℚ) < dprod Q := by exact_mod_cast dprod_pos hQ
    have hneq : (dprod P : ℚ) ≠ dprod Q := by exact_mod_cast hne
    have h1q : (csum P : ℚ) = dprod Q + dprod P * s := by exact_mod_cast h1
    have h2q : (csum Q : ℚ) = dprod P + dprod Q * t := by exact_mod_cast h2
    have hstq : (0 : ℚ) ≤ s + t := by exact_mod_cast hst
    rw [h1q, h2q]
    have := (halfplane_mass ha hb hneq (s := s) (t := t)).2
    linarith
  refine ⟨hc, ?_⟩
  have := P59_le_of_card (primes_union hP hQ) hc
  rwa [dprod_union_disjoint hd] at this

/-- **`prop:halfplane`, the chain equation.** With `b = a'`, the stratum `(0, −1)` (`a' = b`,
`b' = a − b`) is `a'' + a' = a`, and (for `a, a' > 0`) this is `σ(a)(1 + σ(a')) = 1`. -/
theorem chain_iff {a ad add : ℚ} (ha : 0 < a) (had : 0 < ad) :
    add + ad = a ↔ (ad / a) * (1 + add / ad) = 1 := by
  rw [mul_add, mul_one, div_mul_div_comm, mul_comm a ad, mul_div_mul_left _ _ had.ne',
    ← add_div, div_eq_one_iff_eq ha.ne', add_comm]

/-- **`prop:halfplane`, primary pseudoperfect with prime predecessor.** `a' = a − 1` with `a − 1`
prime gives `a'' = 1`, so `a'' + a' = a`. -/
theorem chain_of_ppn {A : Finset ℕ} (hline : csum A + 1 = dprod A) (hp : (csum A).Prime) :
    csum ({csum A} : Finset ℕ) + csum A = dprod A := by
  have h1 : csum ({csum A} : Finset ℕ) = 1 := by
    have g : ∀ q : ℕ, q.Prime → csum ({q} : Finset ℕ) = 1 := fun q hq => by
      simp [csum, dprod, Nat.div_self hq.pos]
    exact g _ hp
  omega

theorem halfplane_chain_6 : csum ({2, 3} : Finset ℕ) = 5 ∧ csum ({5} : Finset ℕ) + 5 = 6 ∧
    dprod ({2, 3} : Finset ℕ) = 6 := by decide

theorem halfplane_chain_42 : csum ({2, 3, 7} : Finset ℕ) = 41 ∧ csum ({41} : Finset ℕ) + 41 = 42 ∧
    dprod ({2, 3, 7} : Finset ℕ) = 42 := by decide

theorem halfplane_chain_47058 : csum ({2, 3, 11, 23, 31} : Finset ℕ) = 47057 ∧
    csum ({47057} : Finset ℕ) + 47057 = 47058 ∧ dprod ({2, 3, 11, 23, 31} : Finset ℕ) = 47058 ∧
    Nat.Prime 47057 := ⟨by decide, by decide, by decide, by norm_num⟩

/-- `15590 = 2·5·1559`, `15590' = 10923 = 3·11·331`, `10923' = 4667`, and `4667 + 10923 = 15590`:
the solution of the chain equation whose derivative is composite. -/
theorem halfplane_chain_15590 : dprod ({2, 5, 1559} : Finset ℕ) = 15590 ∧
    csum ({2, 5, 1559} : Finset ℕ) = 10923 ∧ dprod ({3, 11, 331} : Finset ℕ) = 10923 ∧
    csum ({3, 11, 331} : Finset ℕ) = 4667 ∧ 4667 + 10923 = 15590 ∧
    Nat.Prime 1559 ∧ Nat.Prime 331 := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

end Erdos307
