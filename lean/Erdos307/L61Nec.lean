import Erdos307.Level60Sectors
import Erdos307.NormalForm

/-!
# Necessary conditions at level 61

Let `(a,b)` be a solution (`a = ∏P`, `b = ∏Q`, `U = P ⊔ Q`, `N = ∏U`, `N' = ∑ N/p`). Then
* (M) `S(U) > 2` (`l61nec_M`);
* (Q) `N' ± 2N = (a ± b)²` (`l61nec_Q`);
* (L) for every `ℓ ∈ U`, `(N/ℓ | ℓ) = +1` (`l61nec_L`; the paper states it for odd `ℓ`, the proof
  works for every `ℓ ∈ U`);
* (P) if `|U| = 61`, every prime `ℓ ≤ 73` lies in `U` (`l61nec_P`).

Only (P) uses `|U| = 61`. `mass_add_omitted_le` (extremality applied to `insert ℓ V`) is the
general omission bound used again in `L61Assembly`.

Paper: Lemma `lem:l61nec`.
-/

namespace Erdos307
open Finset

/-- The standing hypotheses of a solution (the hypotheses of `erdos307_sixty`). -/
def Sol (P Q : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

lemma Sol.primes {P Q : Finset ℕ} (h : Sol P Q) : ∀ r ∈ P ∪ Q, r.Prime := by
  intro r hr
  rcases Finset.mem_union.mp hr with h' | h'
  · exact h.1 r h'
  · exact h.2.1 r h'

/-- `P ⊔ Q`, `P' = ∏Q`, `Q' = ∏P` for the given `P, Q` (the body of `cycle_of_solution`, kept
with the names). -/
lemma Sol.structure {P Q : Finset ℕ} (h : Sol P Q) :
    Disjoint P Q ∧ csum P = dprod Q ∧ csum Q = dprod P := by
  obtain ⟨hP, hQ, heq⟩ := h
  have hdP : (0 : ℚ) < (dprod P : ℚ) := by exact_mod_cast dprod_pos hP
  have hdQ : (0 : ℚ) < (dprod Q : ℚ) := by exact_mod_cast dprod_pos hQ
  have heq' : (csum P : ℚ) / (dprod P : ℚ) * ((csum Q : ℚ) / (dprod Q : ℚ)) = 1 := by
    rw [← recipSum_eq P hP, ← recipSum_eq Q hQ]; exact heq
  obtain ⟨h1, h2⟩ :=
    solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
      (by exact_mod_cast hdP.ne') (by exact_mod_cast hdQ.ne') heq'
  exact ⟨solution_disjoint hP hQ h2, h1, h2⟩

/-! ### (M) -/

/-- (M): `S(U) > 2`, strictly. `s ≠ 1` because `s = 1` would give `csum P = dprod P`, against
`gcd(csum P, dprod P) = 1` unless `dprod P = 1`, i.e. `P = ∅`, i.e. `s = 0`. -/
theorem l61nec_M {P Q : Finset ℕ} (h : Sol P Q) : 2 < mass (P ∪ Q) := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  obtain ⟨hP, hQ, heq⟩ := h
  have hs0 : (∑ p ∈ P, (p : ℚ)⁻¹) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq; norm_num at heq
  have hs_pos : 0 < ∑ p ∈ P, (p : ℚ)⁻¹ :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun p _ => by positivity)) (Ne.symm hs0)
  have hs1 : (∑ p ∈ P, (p : ℚ)⁻¹) ≠ 1 := by
    intro h1s
    have hdP : (dprod P : ℚ) ≠ 0 := by exact_mod_cast (dprod_pos hP).ne'
    rw [recipSum_eq P hP, div_eq_one_iff_eq hdP] at h1s
    have hce : csum P = dprod P := by exact_mod_cast h1s
    have hcop := rigidity_coprime P hP
    rw [hce] at hcop
    have hd1 : dprod P = 1 := by simpa [Nat.Coprime] using hcop
    rcases P.eq_empty_or_nonempty with he | ⟨p, hp⟩
    · simp [he] at hs0
    · have hpd : p ∣ dprod P := Finset.dvd_prod_of_mem _ hp
      rw [hd1] at hpd
      exact (hP p hp).one_lt.ne' (Nat.dvd_one.mp hpd)
  unfold mass
  rw [Finset.sum_union hdisj]
  exact reciprocal_sum_gt_two hs_pos heq hs1

/-! ### (Q) -/

/-- (Q), in integers: `N' + 2N = (a+b)²` and `N' - 2N = (a-b)²` with `a = ∏P`, `b = ∏Q`,
`N = ∏U`, `N' = csum U`. The first is `plus_square`. -/
theorem l61nec_Q {P Q : Finset ℕ} (h : Sol P Q) :
    (csum (P ∪ Q) : ℤ) + 2 * dprod (P ∪ Q) = ((dprod P : ℤ) + dprod Q) ^ 2 ∧
    (csum (P ∪ Q) : ℤ) - 2 * dprod (P ∪ Q) = ((dprod P : ℤ) - dprod Q) ^ 2 := by
  obtain ⟨hdisj, h1, h2⟩ := h.structure
  have hcs : csum (P ∪ Q) = dprod Q * csum P + dprod P * csum Q := csum_union_eq hdisj
  have hdu : dprod (P ∪ Q) = dprod P * dprod Q := by
    unfold dprod; exact Finset.prod_union hdisj
  rw [h1, h2] at hcs
  have hcs' : (csum (P ∪ Q) : ℤ) = (dprod Q : ℤ) * dprod Q + (dprod P : ℤ) * dprod P := by
    exact_mod_cast hcs
  have hdu' : (dprod (P ∪ Q) : ℤ) = (dprod P : ℤ) * dprod Q := by exact_mod_cast hdu
  constructor <;> rw [hcs', hdu'] <;> ring

/-! ### (L) -/

/-- (L): for every `ℓ ∈ U` (odd or not), `(N/ℓ | ℓ) = 1`. Proof: say `ℓ ∈ P`. Every term `N/p` of
`csum U` with `p ≠ ℓ` is divisible by `ℓ`, so `csum U ≡ N/ℓ (mod ℓ)`; and `csum U = a² + b²`
with `ℓ ∣ a`, `ℓ ∤ b` (disjointness), so `N/ℓ ≡ b²` is a nonzero square mod `ℓ`.
Mathlib: `legendreSym.eq_one_iff`. The local computation is the one in `pair_necessary`
(PairNecessary.lean) and `csum_insert_prime` (Frame.lean); expect about 60 lines. -/
lemma not_dvd_dprod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hn : ℓ ∉ S) : ¬ ℓ ∣ dprod S := by
  intro hd
  obtain ⟨q, hq, hlq⟩ := ((Nat.Prime.prime hℓ).dvd_finsetProd_iff (fun p => p)).mp hd
  have : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ (hS q hq)).mp hlq
  exact hn (this ▸ hq)

theorem l61nec_L {P Q : Finset ℕ} (h : Sol P Q) {ℓ : ℕ} [hf : Fact ℓ.Prime] (hℓ : ℓ ∈ P ∪ Q) :
    legendreSym ℓ ((dprod (P ∪ Q) / ℓ : ℕ) : ℤ) = 1 := by
  obtain ⟨hdisj, h1, h2⟩ := h.structure
  have hsq := plus_square hdisj h1 h2
  have hns : (((dprod P + dprod Q : ℕ) : ℕ) : ZMod ℓ) ≠ 0 := by
    rcases Finset.mem_union.mp hℓ with hP | hQ
    · have ha : ((dprod P : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem _ hP)
      have hb : ((dprod Q : ℕ) : ZMod ℓ) ≠ 0 := fun h0 =>
        not_dvd_dprod h.2.1 hf.out (Finset.disjoint_left.mp hdisj hP)
          ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      push_cast; rw [ha, zero_add]; exact hb
    · have hb : ((dprod Q : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem _ hQ)
      have ha : ((dprod P : ℕ) : ZMod ℓ) ≠ 0 := fun h0 =>
        not_dvd_dprod h.1 hf.out (Finset.disjoint_right.mp hdisj hQ)
          ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      push_cast; rw [hb, add_zero]; exact ha
  obtain ⟨hne, hsqr⟩ := qr_filter h.primes hℓ hsq hns
  exact (legendreSym.eq_one_iff' ℓ hne).mpr hsqr

/-! ### (P), and the general omission bounds used by the level-61 assembly -/

set_option maxRecDepth 40000 in
lemma np61 : Nat.nth Nat.Prime 61 = 293 := by
  have h : Nat.count Nat.Prime 293 = 61 := by decide
  calc Nat.nth Nat.Prime 61 = Nat.nth Nat.Prime (Nat.count Nat.Prime 293) := by rw [h]
    _ = 293 := Nat.nth_count (by norm_num)

lemma sum_first62 : ∑ i ∈ Finset.range 62, (Nat.nth Nat.Prime i : ℚ)⁻¹ =
    (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹ := by
  rw [Finset.sum_range_succ, sum_first61, np61]; norm_num

/-- A set `V` of `n` primes omitting the prime `ℓ` has `mass V + 1/ℓ ≤ T_{n+1}`
(extremality applied to `insert ℓ V`). -/
lemma mass_add_omitted_le {V : Finset ℕ} (hV : ∀ r ∈ V, r.Prime) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hn : ℓ ∉ V) :
    mass V + (ℓ : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range (V.card + 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ := by
  have hW : ∀ r ∈ insert ℓ V, r.Prime := by
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | h'
    · exact hℓ
    · exact hV r h'
  have h1 := recipSum_le_first_primes hW
  rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn] at h1
  unfold mass; linarith

/-- (P): at `|U| = 61` every prime `ℓ ≤ 73` lies in `U`, since `T_62 - 1/73 = 1.99915… < 2`. -/
theorem l61nec_P {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h73 : ℓ ≤ 73) : ℓ ∈ P ∪ Q := by
  by_contra hn
  have hM := l61nec_M h
  have h1 := mass_add_omitted_le h.primes hℓ hn
  rw [hc, sum_first62] at h1
  have hinv : (73 : ℚ)⁻¹ ≤ (ℓ : ℚ)⁻¹ := by
    have : (0 : ℚ) < ℓ := by exact_mod_cast hℓ.pos
    exact inv_anti₀ this (by exact_mod_cast h73)
  have hnum : (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ + (293 : ℚ)⁻¹ - (73 : ℚ)⁻¹ < 2 := by
    unfold N59 P59; norm_num
  linarith

end Erdos307
