import Erdos307.L61Nec
import Erdos307.Mod8
import Erdos307.Numeral
import Erdos307.L61Cores

/-!
# Level 61: the side of six primes, and the local law

Notation: `(P, Q)` a solution (`Sol P Q`), `U = P ⊔ Q`, `σ(X) = mass X = ∑_{p ∈ X} 1/p`,
`N(X) = csum X = ∑_{p ∈ X} ∏X/p`, `D(X) = dprod X = ∏X`, so `σ(X) = N(X)/D(X)`, and the two-cycle
equations are `N(P) = D(Q)`, `N(Q) = D(P)` (`Sol.structure`).

## The side of six primes (`l61_no_side_six`)

No solution with `|U| = 61` has a side of exactly six primes. Three facts, nothing else:
* parity: if `2 ∈ P` then `Q` is odd and `N(Q) = D(P)` is even, so `|Q|` is even
  (`omega_even_of_even_derivative`); with `|P| = 6`, `|Q| = 55`. Hence `2 ∉ P`;
* six primes avoiding `2` have `σ(P) ≤ 1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 = 0.902846…`
  (extremality applied to `P ∪ {2}`, `mass_add_omitted_le`);
* the small side is heavy (`l61_small_side`): `σ(P) + 1/σ(P) = S(U) ≤ T_61`, where
  `T_61 = 2.0094424…` is the sum of the reciprocals of the first `61` primes. So `σ(P)` is at least
  `r₋(T_61) = (T_61 - √(T_61² - 4))/2 = 0.9074343…`, the smaller root of `t + 1/t = T_61`
  (the lower bound forced on the side of mass `≤ 1`). The file proves `σ(P) > 0.90743` without
  square roots: `f(t) = t² - T_61 t + 1 ≤ 0`, and `f(t) ≥ f(a) > 0` for `0 < t ≤ a = 0.90743`.
  (The note `sides_2026_12_12` writes `0.90744 ≤ r₋(T_61)`; the fifth decimal is rounded the wrong
  way, `r₋(T_61) = 0.907434…`. The argument needs only `0.902846… < r₋(T_61)`.)
  At `a = 0.902846…` itself, `f(a) = a·(a + 1/a - T_61) ≈ 0.00091 > 0`.

Uses neither (M) nor `cor:l61n167`: only `|U| = 61`, parity and `T_61`.

## The local law (F6)

For `q ∈ Q`: `σ(P) = 1/σ(Q) ≡ q (mod q²)`; in integers (`local_law_eq`)
`q·D(P) − N(P) = q²·N(Q ∖ q)`, so `q² ∣ q·D(P) − N(P)`. With `P = A ∪ {z}`, `z ∉ A`
(`local_law_split`): `q² ∣ z·(q·D(A) − N(A)) − D(A)`, the congruence that fixes `z` modulo `q²`
from `A` alone. If `q ∣ N(A)` there is no solution (`local_law_kill`): `q ∣ D(Q) = N(P) =
z·N(A) + D(A)` forces `q ∣ D(A)`, so `q ∈ A ⊆ P`, against `P ∩ Q = ∅`. `local_law_kill_Q0` is the
form used with the primes `Q0 = {q ≤ 167 prime} ∖ A`, given `cor:l61n167` as a hypothesis.

These two results are from the side-bound work of 2026-12-12.

Paper: Lemma `lem:l61local` (a), (b) (`local_law_eq`, `local_law_dvd`, `local_law_split`, `local_law_kill`), and (c)
in the form used at `|U| = 61` (`l61_two_not_mem_even`); Proposition `prop:l61sides`, the case `k = 6` only
(`l61_no_side_six`). The other cases of `prop:l61sides` are computer-assisted and not formalised.
-/

namespace Erdos307
open Finset

lemma Sol.symm {P Q : Finset ℕ} (h : Sol P Q) : Sol Q P :=
  ⟨h.2.1, h.1, by rw [mul_comm]; exact h.2.2⟩

/-! ### The numerals -/

/-- `T_7 = 1/2 + 1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17`. -/
lemma sum_first7 : ∑ i ∈ Finset.range 7, (Nat.nth Nat.Prime i : ℚ)⁻¹ =
    1 / 2 + (1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, np0, np1, np2, np3, np4, np5, np6]
  norm_num

/-- `T_61`, the sum of the reciprocals of the first `61` primes. -/
noncomputable def T61 : ℚ := (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹

/-- `σ(U) ≤ T_61` for `61` primes. -/
lemma mass_le_T61 {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hc : U.card = 61) : mass U ≤ T61 := by
  have h := recipSum_le_first_primes hU
  rw [hc, sum_first61] at h
  unfold mass T61; exact h

lemma T61_gt : (19 : ℚ) / 10 < T61 := by unfold T61 N59 P59; norm_num

/-- `f(0.90743) > 0` for `f(t) = t² - T_61 t + 1`, i.e. `0.90743 < r₋(T_61)`. -/
lemma f_a_pos : 0 < ((90743 : ℚ) / 100000) ^ 2 - T61 * (90743 / 100000) + 1 := by
  unfold T61 N59 P59; norm_num

/-- `f(c) > 0` at `c = 1/3 + … + 1/17`, i.e. `c < r₋(T_61)`. -/
lemma f_c_pos : 0 < ((1 : ℚ) / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) ^ 2 -
    T61 * (1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) + 1 := by
  unfold T61 N59 P59; norm_num

/-- If `0 < t ≤ a`, `t + a ≤ T`, `t + 1/t ≤ T` then `a² - T a + 1 ≤ 0`. -/
lemma quad_aux {t T a : ℚ} (ht : 0 < t) (hsum : t + 1 / t ≤ T) (hta : t ≤ a) (hTa : t + a ≤ T) :
    a ^ 2 - T * a + 1 ≤ 0 := by
  have h1 : t ^ 2 + 1 ≤ T * t := by
    have e : t * (t + 1 / t) = t ^ 2 + 1 := by field_simp
    have := mul_le_mul_of_nonneg_left hsum ht.le
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hta) (sub_nonneg.2 hTa)]

/-! ### The small side -/

lemma Sol.mass_pos {P Q : Finset ℕ} (h : Sol P Q) : 0 < mass P := by
  have hne : mass P ≠ 0 := by
    intro h0
    have := h.2.2
    change mass P * mass Q = 1 at this
    rw [h0, zero_mul] at this; norm_num at this
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun p _ => by positivity)) (Ne.symm hne)

/-- `σ(P) + 1/σ(P) = S(U) ≤ T_61` at `|U| = 61`. -/
lemma Sol.mass_add_inv_le {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) :
    mass P + 1 / mass P ≤ T61 := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hpos := h.mass_pos
  have hm : mass P * mass Q = 1 := h.2.2
  have hQ : mass Q = 1 / mass P := by rw [eq_div_iff hpos.ne']; linarith
  have hU : mass (P ∪ Q) = mass P + mass Q := by unfold mass; exact Finset.sum_union hdisj
  have := mass_le_T61 h.primes hc
  rw [hU, hQ] at this; exact this

/-- **The small side is heavy.** At `|U| = 61`, each side has mass greater than `0.90743`
(the true bound is `r₋(T_61) = 0.9074343…`; only the side of mass `≤ 1` is near it). -/
theorem l61_small_side {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) :
    (90743 : ℚ) / 100000 < mass P := by
  by_contra hlt
  push Not at hlt
  have := quad_aux h.mass_pos (h.mass_add_inv_le hc) hlt (by linarith [T61_gt])
  linarith [f_a_pos]

/-! ### Six primes -/

/-- Six primes avoiding `2` have mass at most `1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17`. -/
lemma mass_six_odd_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h6 : P.card = 6) (h2 : 2 ∉ P) :
    mass P ≤ 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 := by
  have h := mass_add_omitted_le hP Nat.prime_two h2
  rw [h6, sum_first7] at h
  have e : ((2 : ℕ) : ℚ)⁻¹ = 1 / 2 := by norm_num
  linarith

/-- Parity: at `|U| = 61` a side with an even number of primes omits `2`. -/
lemma l61_two_not_mem_even {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (hev : Even P.card) : 2 ∉ P := by
  intro h2P
  obtain ⟨hdisj, -, h2⟩ := h.structure
  have hQodd : ∀ q ∈ Q, Odd q := fun q hq =>
    (h.2.1 q hq).odd_of_ne_two (fun e => Finset.disjoint_right.mp hdisj hq (e ▸ h2P))
  have hQev : Even Q.card := by
    apply omega_even_of_even_derivative h.2.1 hQodd
    rw [h2]; exact (even_iff_two_dvd).mpr (Finset.dvd_prod_of_mem _ h2P)
  rw [Finset.card_union_of_disjoint hdisj] at hc
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := hQev
  omega

/-- **No side of six primes at level 61.** -/
theorem l61_no_side_six {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (h6 : P.card = 6) : False := by
  have h2 := l61_two_not_mem_even h hc (by rw [h6]; decide)
  have hm := mass_six_odd_le h.1 h6 h2
  have := quad_aux h.mass_pos (h.mass_add_inv_le hc) hm (by linarith [T61_gt])
  linarith [f_c_pos]

/-- The same, for both sides and bare hypotheses. -/
theorem l61_no_side_six' {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (hc : (P ∪ Q).card = 61) :
    P.card ≠ 6 ∧ Q.card ≠ 6 := by
  have hs : Sol P Q := ⟨hP, hQ, heq⟩
  refine ⟨fun h6 => l61_no_side_six hs hc h6, fun h6 => ?_⟩
  exact l61_no_side_six hs.symm (by rw [Finset.union_comm]; exact hc) h6

/-! ### The local law (F6) -/

/-- **Local law, integer form.** For `q ∈ Q`: `q·D(P) − N(P) = q²·N(Q ∖ q)`. -/
theorem local_law_eq {P Q : Finset ℕ} (h : Sol P Q) {q : ℕ} (hq : q ∈ Q) :
    (q : ℤ) * dprod P - csum P = (q : ℤ) ^ 2 * csum (Q.erase q) := by
  obtain ⟨-, h1, h2⟩ := h.structure
  have hq0 : 0 < q := (h.2.1 q hq).pos
  have hn : q ∉ Q.erase q := Finset.notMem_erase q Q
  have hQ : Q.erase q ∪ {q} = Q := union_erase_singleton hq
  have hc := csum_insert_prime hn hq0
  have hd := dprod_insert_prime hn (p := q)
  rw [hQ] at hc hd
  rw [h2] at hc
  rw [← h1] at hd
  have hc' : (dprod P : ℤ) = q * csum (Q.erase q) + dprod (Q.erase q) := by exact_mod_cast hc
  have hd' : (csum P : ℤ) = dprod (Q.erase q) * q := by exact_mod_cast hd
  rw [hc', hd']; ring

/-- `q² ∣ q·D(P) − N(P)` for `q ∈ Q`. -/
theorem local_law_dvd {P Q : Finset ℕ} (h : Sol P Q) {q : ℕ} (hq : q ∈ Q) :
    (q : ℤ) ^ 2 ∣ (q : ℤ) * dprod P - csum P :=
  ⟨_, local_law_eq h hq⟩

/-- With `P = A ∪ {z}`, `z ∉ A`: `q² ∣ z·(q·D(A) − N(A)) − D(A)` for `q ∈ Q`. -/
theorem local_law_split {P Q A : Finset ℕ} (h : Sol P Q) {q z : ℕ} (hq : q ∈ Q) (hzA : z ∉ A)
    (hP : P = A ∪ {z}) :
    (q : ℤ) ^ 2 ∣ (z : ℤ) * ((q : ℤ) * dprod A - csum A) - dprod A := by
  have hz : z ∈ P := by rw [hP]; simp
  have hz0 : 0 < z := (h.1 z hz).pos
  have hc : csum P = z * csum A + dprod A := by rw [hP]; exact csum_insert_prime hzA hz0
  have hd : dprod P = dprod A * z := by rw [hP]; exact dprod_insert_prime hzA
  have e : (z : ℤ) * ((q : ℤ) * dprod A - csum A) - dprod A = (q : ℤ) * dprod P - csum P := by
    rw [hc, hd]; push_cast; ring
  rw [e]; exact local_law_dvd h hq

/-- **`q ∣ N(A)` kills.** With `P = A ∪ {z}`, `z ∉ A`, no `q ∈ Q` divides `N(A)`. -/
theorem local_law_kill {P Q A : Finset ℕ} (h : Sol P Q) {q z : ℕ} (hq : q ∈ Q) (hzA : z ∉ A)
    (hP : P = A ∪ {z}) (hdiv : q ∣ csum A) : False := by
  obtain ⟨hdisj, h1, -⟩ := h.structure
  have hz : z ∈ P := by rw [hP]; simp
  have hz0 : 0 < z := (h.1 z hz).pos
  have hAP : ∀ a ∈ A, a ∈ P := fun a ha => by rw [hP]; exact Finset.mem_union_left _ ha
  have hc : csum P = z * csum A + dprod A := by rw [hP]; exact csum_insert_prime hzA hz0
  have hqN : q ∣ csum P := by rw [h1]; exact Finset.dvd_prod_of_mem _ hq
  rw [hc] at hqN
  have hqD : q ∣ dprod A := (Nat.dvd_add_right (Dvd.dvd.mul_left hdiv z)).mp hqN
  by_cases hqA : q ∈ A
  · exact Finset.disjoint_left.mp hdisj (hAP q hqA) hq
  · exact not_dvd_dprod (fun a ha => h.1 a (hAP a ha)) (h.2.1 q hq) hqA hqD

/-- The form used by the side programs: `Q0 = {q ≤ 167 prime} ∖ A`, `z > 167`, and `cor:l61n167`
as a hypothesis (it is the conclusion of `cor_l61n167_of`). Then `q ∈ Q`, so `q ∤ N(A)`. -/
theorem local_law_kill_Q0 {P Q A : Finset ℕ} (h : Sol P Q)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) {q z : ℕ} (hqp : q.Prime) (hq167 : q ≤ 167)
    (hqA : q ∉ A) (hz : 167 < z) (hzA : z ∉ A) (hP : P = A ∪ {z}) : ¬ q ∣ csum A := by
  intro hdiv
  have hqQ : q ∈ Q := by
    rcases Finset.mem_union.mp (h167 q hqp hq167) with hqP | hqQ
    · rw [hP] at hqP
      rcases Finset.mem_union.mp hqP with h' | h'
      · exact absurd h' hqA
      · rw [Finset.mem_singleton] at h'; omega
    · exact hqQ
  exact local_law_kill h hqQ hzA hP hdiv

end Erdos307
