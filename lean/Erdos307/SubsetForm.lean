import Erdos307.Rigidity

/-!
# The subset form, and the two-member reduction

* `prop:subset`. For a support `U = P ⊔ Q` with `D = ∏U` and `Σ = ∑_{p ∈ U} D/p` (`dprod`, `csum`),
  put `A = ∑_{p ∈ P} D/p`. Then `A(Σ - A) - D² = -(1 - s_P s_Q) D²` (`subset_form_identity`), so
  the partition solves `#307` iff `A(Σ - A) = D²` (`subset_form`). Integer division `D/p` is exact
  here; the identity is stated after casting to `ℚ`.
* `prop:twoside`. For `u ≠ 0`, `β - u ≠ 0`, `β ≠ 0`: `(1/u + 1/(β - u)) · s = 1` iff
  `s = u(β - u)/β`, equivalently `β s = u(β - u)` (`twoside_iff`, `twoside_iff_D`; with
  `s = ∑_{b ∈ B} 1/b` and `β = ∏B` the latter is `D(B) = u(β - u)`).
* `prop:umass`: in the situation of `prop:twoside` the mass of `B` is `u(β - u)/β = u - u²/β`
  (`umass`, `umass_of_twoside`); it is below `u` by `u²/β` (`umass_lt`); it is symmetric in
  `u ↔ β - u` (`umass_symm`) and strictly increasing in `u` on `[0, β/2]` (`umass_strictMono`:
  "the cost is monotone in `u`"); `u = 1` gives `1 - 1/β` while `2 ≤ u ≤ β - 2` forces at least
  `2 - 4/β` (`umass_one`, `umass_ge_two`: "`u = 1` is the only cheap case"). The words "can
  therefore be short" are interpretation (a length estimate is the following paragraph of the
  paper, not part of the proposition).

Paper: Proposition `prop:subset`; Proposition `prop:twoside`; Proposition `prop:umass`.
-/

namespace Erdos307

open Finset

lemma cast_dprod_div {U : Finset ℕ} {p : ℕ} (hp : p ∈ U) (h0 : p ≠ 0) :
    ((dprod U / p : ℕ) : ℚ) = (dprod U : ℚ) * (p : ℚ)⁻¹ := by
  have hdvd : p ∣ dprod U := Finset.dvd_prod_of_mem _ hp
  rw [Nat.cast_div hdvd (by exact_mod_cast h0), div_eq_mul_inv]

/-- **`prop:subset`, the identity.** -/
theorem subset_form_identity {P Q : Finset ℕ} (hd : Disjoint P Q)
    (h0 : ∀ p ∈ P ∪ Q, p ≠ 0) :
    ((∑ p ∈ P, dprod (P ∪ Q) / p : ℕ) : ℚ) *
        ((csum (P ∪ Q) : ℚ) - ((∑ p ∈ P, dprod (P ∪ Q) / p : ℕ) : ℚ)) - (dprod (P ∪ Q) : ℚ) ^ 2 =
      -(1 - (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) * (dprod (P ∪ Q) : ℚ) ^ 2 := by
  set D : ℚ := (dprod (P ∪ Q) : ℚ) with hD
  have hA : ((∑ p ∈ P, dprod (P ∪ Q) / p : ℕ) : ℚ) = D * ∑ p ∈ P, (p : ℚ)⁻¹ := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact cast_dprod_div (Finset.mem_union_left Q hp) (h0 p (Finset.mem_union_left Q hp))
  have hS : (csum (P ∪ Q) : ℚ) = D * ((∑ p ∈ P, (p : ℚ)⁻¹) + ∑ q ∈ Q, (q : ℚ)⁻¹) := by
    unfold csum
    push_cast
    rw [← Finset.sum_union hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact cast_dprod_div hp (h0 p hp)
  rw [hA, hS]
  ring

/-- **`prop:subset`.** The partition solves `#307` iff `A(Σ - A) = D²`. -/
theorem subset_form {P Q : Finset ℕ} (hd : Disjoint P Q) (h0 : ∀ p ∈ P ∪ Q, p ≠ 0) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 ↔
      ((∑ p ∈ P, dprod (P ∪ Q) / p : ℕ) : ℚ) *
        ((csum (P ∪ Q) : ℚ) - ((∑ p ∈ P, dprod (P ∪ Q) / p : ℕ) : ℚ)) =
          (dprod (P ∪ Q) : ℚ) ^ 2 := by
  have hid := subset_form_identity hd h0
  have hD : (dprod (P ∪ Q) : ℚ) ≠ 0 := by
    unfold dprod; push_cast
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast h0 p hp)
  have hD2 : (dprod (P ∪ Q) : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  constructor
  · intro h
    rw [h] at hid
    linarith
  · intro h
    have : (1 - (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) * (dprod (P ∪ Q) : ℚ) ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hD2

/-- **`prop:twoside`.** -/
theorem twoside_iff {β u s : ℚ} (hβ : β ≠ 0) (hu : u ≠ 0) (hv : β - u ≠ 0) :
    (1 / u + 1 / (β - u)) * s = 1 ↔ s = u * (β - u) / β := by
  have e : 1 / u + 1 / (β - u) = β / (u * (β - u)) := by field_simp; ring
  rw [e]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp

/-- **`prop:twoside`**, in the form `D(B) = β s = u(β - u)`. -/
theorem twoside_iff_D {β u s : ℚ} (hβ : β ≠ 0) (hu : u ≠ 0) (hv : β - u ≠ 0) :
    (1 / u + 1 / (β - u)) * s = 1 ↔ β * s = u * (β - u) := by
  rw [twoside_iff hβ hu hv]
  constructor
  · intro h; rw [h]; field_simp
  · intro h; field_simp; linarith

/-- **`prop:umass`**, the identity. -/
theorem umass {β u : ℚ} (hβ : β ≠ 0) : u * (β - u) / β = u - u ^ 2 / β := by
  field_simp

/-- **`prop:umass`**, in the situation of `prop:twoside`: the reciprocal sum `s` of `B` is
`u - u²/β`. -/
theorem umass_of_twoside {β u s : ℚ} (hβ : β ≠ 0) (hu : u ≠ 0) (hv : β - u ≠ 0)
    (h : (1 / u + 1 / (β - u)) * s = 1) : s = u - u ^ 2 / β := by
  rw [(twoside_iff hβ hu hv).mp h, umass hβ]

/-- The mass is `u` up to `u²/β`: `u - u²/β < u` for `u ≠ 0`, `β > 0`. -/
theorem umass_lt {β u : ℚ} (hβ : 0 < β) (hu : u ≠ 0) : u - u ^ 2 / β < u := by
  have : 0 < u ^ 2 / β := div_pos (by positivity) hβ
  linarith

/-- The mass is symmetric under `u ↦ β - u` (the two members of `A`). -/
theorem umass_symm {β u : ℚ} (hβ : β ≠ 0) : (β - u) - (β - u) ^ 2 / β = u - u ^ 2 / β := by
  field_simp; ring

/-- **The cost is monotone in `u`**: for `u < v` with `u + v < β` (so on `[0, β/2]`),
`u - u²/β < v - v²/β`. -/
theorem umass_strictMono {β u v : ℚ} (hβ : 0 < β) (huv : u < v) (hsum : u + v < β) :
    u - u ^ 2 / β < v - v ^ 2 / β := by
  have e : (v - v ^ 2 / β) - (u - u ^ 2 / β) = (v - u) * (β - u - v) / β := by
    field_simp; ring
  have : 0 < (v - u) * (β - u - v) / β := div_pos (mul_pos (by linarith) (by linarith)) hβ
  linarith

/-- **`u = 1` is the only cheap case**: `u = 1` gives mass `1 - 1/β`, while every `u` with
`2 ≤ u ≤ β - 2` forces mass at least `2 - 4/β`. -/
theorem umass_one {β : ℚ} : (1 : ℚ) - 1 ^ 2 / β = 1 - 1 / β := by norm_num

theorem umass_ge_two {β u : ℚ} (hβ : 0 < β) (hu : 2 ≤ u) (hu' : u ≤ β - 2) :
    2 - 4 / β ≤ u - u ^ 2 / β := by
  have e : (u - u ^ 2 / β) - (2 - 4 / β) = (u - 2) * (β - u - 2) / β := by
    field_simp; ring
  have : 0 ≤ (u - 2) * (β - u - 2) / β :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hβ.le
  linarith

end Erdos307
