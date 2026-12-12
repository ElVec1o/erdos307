import Erdos307.L61Sides
import Erdos307.L61Eight
import Erdos307.Numeral
import Erdos307.Extremal

/-!
# Level 61, sides of `5` to `12` primes: the kernel-checkable steps

Kernel-checked parts of the computer-assisted cases of `prop:l61sides` (`k = 5, 7, … , 12`).
None of these closes a case; each removes one step from the computation, so that what remains is
stated as a smaller hypothesis. Notation as in `L61Sides.lean`: `(P, Q)` a solution with
`|U| = |P ∪ Q| = 61`, `k = |P|`, `z = max P`.

* (F1) `l61_two_mem_odd`: for odd `k`, `2 ∈ P` (with `l61_two_not_mem_even`: `2 ∈ P` iff `k` odd).
* (F2) `l61_side_size`, `l61_side_size_odd`: `D(Q) = N(P) ≤ k z^(k−1)` and `D(Q)` is at least the
  product of the `61 − k` smallest primes (odd primes if `k` is odd). Hence the bounds `z ≥ Z_k`
  (`l61_Z5`, `l61_Z7`, `l61_Z8`, `l61_Z9`, `l61_Z10`, `l61_Z11`, `l61_Z12`), the least integers with
  `k Z^(k−1) ≥` that product (`2k Z^(k−1) ≥` the product of the `62 − k` smallest primes for odd `k`):
  `Z_5 = 584663745503185424782364363 > 5.84·10²⁶`, `Z_7 = 102793289834014905 > 1.02·10¹⁷`,
  `Z_8 = 84980075759470 > 8.49·10¹³`, `Z_9 = 1393572796186 > 1.39·10¹²`, `Z_10 = 19688405157 > 1.96·10¹⁰`,
  `Z_11 = 1700384808`, `Z_12 = 96737070` (the paper's values; GP `zk.gp` agrees).
* (F3) `l61_two_large`: at most two primes of `U` exceed `3000`, since `T_58 + 3/3001 < 2 < S(U)`.
* The residue step of case (I): `l61_residue_dvd`: if `P = A ∪ {z}`, `Q₀ ⊆ Q` and `z₀` satisfies the
  congruences `q² ∣ z₀(q D(A) − N(A)) − D(A)` (`q ∈ Q₀`), then `∏_{q ∈ Q₀} q² ∣ z − z₀` (CRT; a `q ∣ N(A)`
  is impossible, `local_law_kill`). `crt_unique`: `M ∣ z − z₀`, `0 ≤ z, z₀ < M` give `z = z₀`.
  `l61_residue_test`: hence, if `z ≤ z_max < M` and `0 ≤ z₀ < M`, then `z = z₀`, and `A` is excluded
  unless `z₀ ≤ z_max`. The bound `z_max(A)` (the Lagrangian bound of the paper) and the enumeration of
  the sets `A` remain computer-assisted: here they are hypotheses.

What this does not do: close any case `k ≠ 6`. `prop:l61sides` stays counted as partial (the case
`k = 6`, `L61Sides.lean`).

Paper: Proposition `prop:l61sides` (steps (F1), (F2), (F3) and the residue step of case (I)).
-/

namespace Erdos307
open Finset

/-- (F1) For odd `k = |P|` at `|U| = 61`: `2 ∈ P`. -/
theorem l61_two_mem_odd {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (hodd : Odd P.card) : 2 ∈ P := by
  have h2U := l61nec_P h hc Nat.prime_two (by norm_num)
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hc' : (Q ∪ P).card = 61 := by rw [Finset.union_comm]; exact hc
  have hQe : Even Q.card := by
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have : Q.card = 61 - P.card := by omega
    rw [this]; obtain ⟨m, hm⟩ := hodd; exact ⟨30 - m, by omega⟩
  have h2Q := l61_two_not_mem_even h.symm hc' hQe
  rcases Finset.mem_union.mp h2U with h' | h'
  · exact h'
  · exact absurd h' h2Q

/-- (F2), general `k`: the product of the `61 − k` smallest primes is at most `k z^(k−1)`. -/
theorem l61_side_size {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) :
    ∏ i ∈ Finset.range (61 - P.card), Nat.nth Nat.Prime i ≤ P.card * z ^ (P.card - 1) := by
  obtain ⟨hdisj, h1, -⟩ := h.structure
  have hQc : Q.card = 61 - P.card := by rw [Finset.card_union_of_disjoint hdisj] at hc; omega
  have hp := prod_first_primes_le h.2.1
  rw [hQc] at hp
  have hb := csum_le_card_mul_pow h.1 hz
  rw [h1] at hb
  exact le_trans hp hb

/-- (F2), odd `k`: `2 ∉ Q`, so the product of the `62 − k` smallest primes is at most `2k z^(k−1)`. -/
theorem l61_side_size_odd {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) (hodd : Odd P.card) :
    ∏ i ∈ Finset.range (62 - P.card), Nat.nth Nat.Prime i ≤ 2 * P.card * z ^ (P.card - 1) := by
  obtain ⟨hdisj, h1, -⟩ := h.structure
  have h2P := l61_two_mem_odd h hc hodd
  have h2Q : 2 ∉ Q := fun h2 => Finset.disjoint_left.mp hdisj h2P h2
  have hQc : Q.card = 61 - P.card := by rw [Finset.card_union_of_disjoint hdisj] at hc; omega
  have hQ2 : ∀ q ∈ Q ∪ {2}, q.Prime := by
    intro q hq
    rcases Finset.mem_union.mp hq with h' | h'
    · exact h.2.1 q h'
    · rw [Finset.mem_singleton.mp h']; exact Nat.prime_two
  have hp := prod_first_primes_le hQ2
  have hcard : (Q ∪ {2}).card = 62 - P.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr h2Q), Finset.card_singleton]
    have : P.card ≤ 61 := by rw [Finset.card_union_of_disjoint hdisj] at hc; omega
    omega
  rw [hcard] at hp
  have hprod : ∏ p ∈ Q ∪ {2}, p = dprod Q * 2 := dprod_insert_prime h2Q
  rw [hprod] at hp
  have hb := csum_le_card_mul_pow h.1 hz
  rw [h1] at hb
  calc _ ≤ dprod Q * 2 := hp
    _ ≤ P.card * z ^ (P.card - 1) * 2 := Nat.mul_le_mul_right 2 hb
    _ = 2 * P.card * z ^ (P.card - 1) := by ring

/-- The numeric step, generic: if `B ≤ c z^e` and `c (Z−1)^e < B` then `Z ≤ z`. -/
lemma z_ge_of {B c e z Z : ℕ} (hB : B ≤ c * z ^ e) (hnum : c * (Z - 1) ^ e < B) : Z ≤ z := by
  by_contra hlt
  push Not at hlt
  have : z ^ e ≤ (Z - 1) ^ e := Nat.pow_le_pow_left (by omega) e
  have := Nat.mul_le_mul_left c this
  omega

theorem l61_Z5 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 5) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 584663745503185424782364363 ≤ z := by
  have hb := l61_side_size_odd h hc hz (by rw [hk]; decide)
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

theorem l61_Z7 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 7) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 102793289834014905 ≤ z := by
  have hb := l61_side_size_odd h hc hz (by rw [hk]; decide)
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

theorem l61_Z9 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 9) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 1393572796186 ≤ z := by
  have hb := l61_side_size_odd h hc hz (by rw [hk]; decide)
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

theorem l61_Z11 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 11) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 1700384808 ≤ z := by
  have hb := l61_side_size_odd h hc hz (by rw [hk]; decide)
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

theorem l61_Z8 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 8) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 84980075759470 ≤ z := by
  have hb := l61_side_size h hc hz
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

theorem l61_Z10 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 10) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 19688405157 ≤ z := by
  have hb := l61_side_size h hc hz
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

theorem l61_Z12 {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 12) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : 96737070 ≤ z := by
  have hb := l61_side_size h hc hz
  rw [hk] at hb
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6, np7, np8, np9, np10, np11, np12, np13, np14, np15, np16, np17, np18, np19, np20, np21, np22, np23, np24, np25, np26, np27, np28, np29, np30, np31, np32, np33, np34, np35, np36, np37, np38, np39, np40, np41, np42, np43, np44, np45, np46, np47, np48, np49, np50, np51, np52, np53, np54, np55, np56] at hb
  exact z_ge_of hb (by norm_num)

/-! ### (F3) at most two primes above `3000` -/

/-- `T_58 + 3/3001 = 1.99974… < 2`. -/
lemma T58_three : (N58 : ℚ) / (P58 : ℚ) + 3 / 3001 < 2 := by
  unfold N58 P58; norm_num

/-- **(F3).** At `|U| = 61` at most two primes of `U` exceed `3000`. -/
theorem l61_two_large {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {B : Finset ℕ}
    (hB : B ⊆ P ∪ Q) (hlarge : ∀ b ∈ B, 3000 < b) : B.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨C, hCB, hC3⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
  have hCU : C ⊆ P ∪ Q := hCB.trans hB
  have hM := l61nec_M h
  have hsplit : mass (P ∪ Q) = mass ((P ∪ Q) \ C) + mass C := by
    unfold mass; rw [Finset.sum_sdiff hCU]
  have hrest : mass ((P ∪ Q) \ C) ≤ (N58 : ℚ) / (P58 : ℚ) := by
    have hpr : ∀ p ∈ (P ∪ Q) \ C, p.Prime := fun p hp => h.primes p (Finset.mem_sdiff.mp hp).1
    have h1 := recipSum_le_first_primes hpr
    rw [Finset.card_sdiff_of_subset hCU, hc, hC3, sum_first58] at h1
    exact h1
  have hCm : mass C ≤ 3 / 3001 := by
    have hterm : ∀ c ∈ C, (c : ℚ)⁻¹ ≤ 1 / 3001 := by
      intro c hc'
      have : (3001 : ℚ) ≤ c := by exact_mod_cast hlarge c (hCB hc')
      rw [one_div]; exact inv_anti₀ (by norm_num) this
    have := Finset.sum_le_card_nsmul C (fun c => (c : ℚ)⁻¹) (1 / 3001) hterm
    unfold mass
    rw [hC3, nsmul_eq_mul] at this
    linarith
  have := T58_three
  linarith

/-! ### The residue step of case (I) -/

/-- `M ∣ z − z₀` with `0 ≤ z, z₀ < M` forces `z = z₀`: at most one candidate. -/
theorem crt_unique {z z0 M : ℤ} (hM : M ∣ z - z0) (h0 : 0 ≤ z0) (h1 : z0 < M) (h2 : 0 ≤ z)
    (h3 : z < M) : z = z0 := by
  obtain ⟨t, ht⟩ := hM
  rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
  · have : M * t ≤ -M := by nlinarith
    linarith
  · subst ht0; linarith
  · have : M ≤ M * t := by nlinarith
    linarith

/-- **The residue step.** With `P = A ∪ {z}`, `Q₀ ⊆ Q`, and `z₀` satisfying the congruences of
`lem:l61local`(b) at every `q ∈ Q₀`: `∏_{q ∈ Q₀} q² ∣ z − z₀`. -/
theorem l61_residue_dvd {P Q A : Finset ℕ} (h : Sol P Q) {z : ℕ} (hzA : z ∉ A) (hP : P = A ∪ {z})
    {Q0 : Finset ℕ} (hQ0 : Q0 ⊆ Q) {z0 : ℤ}
    (hz0 : ∀ q ∈ Q0, (q : ℤ) ^ 2 ∣ z0 * ((q : ℤ) * dprod A - csum A) - dprod A) :
    (∏ q ∈ Q0, (q : ℤ) ^ 2) ∣ (z : ℤ) - z0 := by
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro q hq r hr hqr
    have hqp := h.2.1 q (hQ0 hq)
    have hrp := h.2.1 r (hQ0 hr)
    have hcop : Nat.Coprime (q ^ 2) (r ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.coprime_primes hqp hrp).mpr hqr)
    have := Nat.isCoprime_iff_coprime.mpr hcop
    simpa [Function.onFun] using this
  · intro q hq
    have hqQ := hQ0 hq
    have hqp := h.2.1 q hqQ
    have hsplit := local_law_split h hqQ hzA hP
    have hnd : ¬ (q : ℤ) ∣ (q : ℤ) * dprod A - csum A := by
      intro hd
      have h2 : (q : ℤ) ∣ (csum A : ℤ) := by
        have := dvd_sub (dvd_mul_right (q : ℤ) (dprod A : ℤ)) hd
        simpa using this
      exact local_law_kill h hqQ hzA hP (Int.natCast_dvd_natCast.mp h2)
    have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
    have hco : IsCoprime ((q : ℤ) ^ 2) ((q : ℤ) * dprod A - csum A) :=
      ((Prime.coprime_iff_not_dvd hprime).mpr hnd).pow_left
    have hmul : (q : ℤ) ^ 2 ∣ ((z : ℤ) - z0) * ((q : ℤ) * dprod A - csum A) := by
      have := dvd_sub hsplit (hz0 q hq)
      have e : (z : ℤ) * ((q : ℤ) * dprod A - csum A) - dprod A -
          (z0 * ((q : ℤ) * dprod A - csum A) - dprod A) =
          ((z : ℤ) - z0) * ((q : ℤ) * dprod A - csum A) := by ring
      rwa [e] at this
    exact hco.dvd_of_dvd_mul_right hmul

/-- **The residue test of case (I).** If moreover `0 ≤ z₀ < M = ∏_{q ∈ Q₀} q²` and `z ≤ z_max < M`
(the Lagrangian bound, a hypothesis here), then `z = z₀`; so `A` is excluded unless `z₀ ≤ z_max`. -/
theorem l61_residue_test {P Q A : Finset ℕ} (h : Sol P Q) {z : ℕ} (hzA : z ∉ A) (hP : P = A ∪ {z})
    {Q0 : Finset ℕ} (hQ0 : Q0 ⊆ Q) {z0 zmax : ℤ}
    (hz0 : ∀ q ∈ Q0, (q : ℤ) ^ 2 ∣ z0 * ((q : ℤ) * dprod A - csum A) - dprod A)
    (h0 : 0 ≤ z0) (h1 : z0 < ∏ q ∈ Q0, (q : ℤ) ^ 2)
    (hzmax : (z : ℤ) ≤ zmax) (hmax : zmax < ∏ q ∈ Q0, (q : ℤ) ^ 2) :
    (z : ℤ) = z0 ∧ z0 ≤ zmax := by
  have hd := l61_residue_dvd h hzA hP hQ0 hz0
  have he := crt_unique hd h0 h1 (by positivity) (lt_of_le_of_lt hzmax hmax)
  exact ⟨he, he ▸ hzmax⟩

end Erdos307
