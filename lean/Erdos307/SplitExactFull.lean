import Erdos307.SplitSieve
import Erdos307.SplitExact

/-!
# `cor:splitexact`: the single-tail criterion is exact, with the local form

Setting (prime-set model): `S` a finite set of primes, `T ⊆ S`, `q ∉ S` a prime with `q ≥ 3`,
`α = ∏T`, `β = ∏(S \ T)`, `D = ∏S = αβ`, `∂ = csum`, `N = α² + ∂(α)∂(β)`. The pair `a = qα`, `b = β`
is a two-cycle when `∂(a) = b` and `∂(b) = a` (`csum (T ∪ {q}) = β`, `csum (S \ T) = ∏(T ∪ {q})`).

* `splitexact_iff`: two-cycle `⟺` (`N = D` and `∂(β) = qα`), i.e. the identity and `q = ∂(β)/α`.
* `splitexact_local`: `D ∣ N ⟺` (`∑_{p ∈ S\T} p⁻¹ = 0` in `ZMod r` for every `r ∈ T`) and
  (`r ∣ α² + ∂(α)·β/r` for every `r ∈ S \ T`). Unconditional.
* `splitexact_div`: with `α² < D` and `Σ = σ(S) < 2.01`: `N = D ⇒ D ∣ N`, and `D ∣ N` together
  with `∂(β) = qα`, `q ≥ 3`, gives `N = D` (`N < 3D`, and `N = 2D` would force `q < 3`).
  The printed sentence "the identity holds iff `D ∣ N`" is proved in this form: the exclusion of
  `N = 2D` in the paper's proof uses `q = ∂(β)/α`, so the converse is proved for `T` with
  `∂(β) = qα`, `q ≥ 3` (see the lean_work9 log).
* `splitexact_parity`: with `|S|` odd and `2 ∈ S`, every two-cycle has `|T|` odd.

Paper: Corollary `cor:splitexact`.
-/

namespace Erdos307

namespace SplitExactFull

open Finset

lemma prime_not_dvd_dprod {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {r : ℕ} (hr : r.Prime)
    (hrB : r ∉ B) : ¬ r ∣ dprod B := by
  intro hd
  unfold dprod at hd
  obtain ⟨p, hp, hrp⟩ := (Nat.prime_iff.mp hr).exists_mem_finset_dvd hd
  have := (Nat.prime_dvd_prime_iff_eq hr (hB p hp)).mp hrp
  exact hrB (this ▸ hp)

lemma dprod_pos' {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) : 0 < dprod B := by
  unfold dprod; exact prod_pos (fun p hp => (hB p hp).pos)

/-- **Part (i).** The two-cycle equations are equivalent to the identity and `∂(β) = qα`. -/
theorem splitexact_iff {S T : Finset ℕ} {q : ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S)
    (hqT : q ∉ T) (hq0 : 0 < q) :
    (csum (T ∪ {q}) = dprod (S \ T) ∧ csum (S \ T) = dprod (T ∪ {q})) ↔
      (dprod T ^ 2 + csum T * csum (S \ T) = dprod S ∧ csum (S \ T) = q * dprod T) := by
  constructor
  · rintro ⟨hab, hba⟩
    refine ⟨split_criterion hT hqT hq0 hab hba, ?_⟩
    rw [hba, dprod_insert_prime hqT, mul_comm]
  · rintro ⟨hid, hq⟩
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hS p (hT hp)
    have hα : (dprod T : ℤ) ≠ 0 := by exact_mod_cast (dprod_pos' hTp).ne'
    have hD : (dprod T : ℤ) * dprod (S \ T) = dprod S := by exact_mod_cast dprod_split hT
    have hid' : (dprod T : ℤ) ^ 2 + csum T * csum (S \ T) = dprod S := by exact_mod_cast hid
    have hq' : (csum (S \ T) : ℤ) = q * dprod T := by exact_mod_cast hq
    have hβ := split_cycle_of_identity _ _ _ _ _ _ hα hD hid' hq'
    refine ⟨?_, ?_⟩
    · rw [csum_insert_prime hqT hq0]
      have : ((dprod (S \ T) : ℕ) : ℤ) = ((q * csum T + dprod T : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this.symm
    · rw [hq, dprod_insert_prime hqT, mul_comm]

/-! ### The local form -/

lemma dvd_N_of_T {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S) {r : ℕ} (hr : r ∈ T) :
    r ∣ dprod T ^ 2 + csum T * csum (S \ T) ↔
      (∑ p ∈ S \ T, ((p : ℕ) : ZMod r)⁻¹) = 0 := by
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hS p (hT hp)
  have hBp : ∀ p ∈ S \ T, p.Prime := fun p hp => hS p (mem_sdiff.mp hp).1
  have hrp : r.Prime := hTp r hr
  haveI := Fact.mk hrp
  have hrα : r ∣ dprod T := dvd_prod_of_mem _ hr
  have hrα2 : r ∣ dprod T ^ 2 := dvd_pow hrα two_ne_zero
  have hrcα : ¬ r ∣ csum T := by
    intro h
    have hc := rigidity_coprime T hTp
    have := Nat.dvd_gcd h hrα
    rw [hc.gcd_eq_one] at this
    exact hrp.one_lt.ne' (Nat.dvd_one.mp this)
  have hrβ : ¬ r ∣ dprod (S \ T) :=
    prime_not_dvd_dprod hBp hrp (fun h => (mem_sdiff.mp h).2 hr)
  -- `r ∣ N ⟺ r ∣ ∂β`
  have h1 : r ∣ dprod T ^ 2 + csum T * csum (S \ T) ↔ r ∣ csum (S \ T) := by
    rw [Nat.dvd_add_right hrα2]
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul hrp).mp h with h' | h'
      · exact absurd h' hrcα
      · exact h'
    · intro h; exact Dvd.dvd.mul_left h _
  rw [h1, ← ZMod.natCast_eq_zero_iff]
  -- `∂β ≡ β ∑ p⁻¹ (mod r)`
  have hβne : ((dprod (S \ T) : ℕ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hrβ
  have hterm : ∀ p ∈ S \ T, ((dprod (S \ T) / p : ℕ) : ZMod r)
      = ((dprod (S \ T) : ℕ) : ZMod r) * ((p : ℕ) : ZMod r)⁻¹ := by
    intro p hpm
    have hp := hBp p hpm
    have hpr : ((p : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hrp hp).mp hd
      rw [← this] at hpm
      exact (mem_sdiff.mp hpm).2 hr
    have hdiv : p ∣ dprod (S \ T) := dvd_prod_of_mem _ hpm
    have e : ((dprod (S \ T) / p : ℕ) : ZMod r) * ((p : ℕ) : ZMod r)
        = ((dprod (S \ T) : ℕ) : ZMod r) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
    rw [← e, mul_assoc, mul_inv_cancel₀ hpr, mul_one]
  have hcs : ((csum (S \ T) : ℕ) : ZMod r)
      = ((dprod (S \ T) : ℕ) : ZMod r) * ∑ p ∈ S \ T, ((p : ℕ) : ZMod r)⁻¹ := by
    unfold csum
    rw [Nat.cast_sum, mul_sum]
    exact sum_congr rfl hterm
  rw [hcs]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hβne
    · exact h'
  · intro h; rw [h, mul_zero]

lemma dvd_N_of_compl {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {r : ℕ} (hr : r ∈ S \ T) :
    r ∣ dprod T ^ 2 + csum T * csum (S \ T) ↔
      r ∣ dprod T ^ 2 + csum T * (dprod (S \ T) / r) := by
  have hBp : ∀ p ∈ S \ T, p.Prime := fun p hp => hS p (mem_sdiff.mp hp).1
  have hr0 : 0 < r := (hBp r hr).pos
  -- `∂β = β/r + E` with `r ∣ E`
  have hsplit : csum (S \ T) = dprod (S \ T) / r + ∑ p ∈ (S \ T).erase r, dprod (S \ T) / p := by
    unfold csum
    rw [← add_sum_erase _ _ hr]
  have hE : r ∣ ∑ p ∈ (S \ T).erase r, dprod (S \ T) / p := by
    apply dvd_sum
    intro p hp
    have hpB := mem_of_mem_erase hp
    have hpr := ne_of_mem_erase hp
    rw [dprod_div _ hpB (hBp p hpB).pos]
    exact dvd_prod_of_mem _ (mem_erase.mpr ⟨fun h => hpr h.symm, hr⟩)
  rw [hsplit, mul_add, ← add_assoc]
  exact (Nat.dvd_add_left (Dvd.dvd.mul_left hE _))

/-- **The local form.** `D ∣ N` iff the congruences at the primes of `T` and of `S \ T` hold. -/
theorem splitexact_local {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S) :
    dprod S ∣ dprod T ^ 2 + csum T * csum (S \ T) ↔
      (∀ r ∈ T, (∑ p ∈ S \ T, ((p : ℕ) : ZMod r)⁻¹) = 0) ∧
        (∀ r ∈ S \ T, r ∣ dprod T ^ 2 + csum T * (dprod (S \ T) / r)) := by
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · exact (dvd_N_of_T hS hT hr).mp ((dvd_prod_of_mem _ (hT hr)).trans h)
    · exact (dvd_N_of_compl hS hr).mp ((dvd_prod_of_mem _ (mem_sdiff.mp hr).1).trans h)
  · rintro ⟨h1, h2⟩
    unfold dprod
    apply Finset.prod_primes_dvd
    · intro r hr; exact (Nat.prime_iff.mp (hS r hr))
    · intro r hr
      by_cases hrT : r ∈ T
      · exact (dvd_N_of_T hS hT hrT).mpr (h1 r hrT)
      · have hrc : r ∈ S \ T := mem_sdiff.mpr ⟨hr, hrT⟩
        exact (dvd_N_of_compl hS hrc).mpr (h2 r hrc)

/-! ### Divisibility versus the identity -/

/-- **`D ∣ N` decides the identity** for `T` with `∂(β) = qα`, `q ≥ 3`, under `α² < D`, `Σ < 2.01`. -/
theorem splitexact_div {S T : Finset ℕ} {q : ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S)
    (hα : dprod T ^ 2 < dprod S) (hSig : ∑ p ∈ S, (p : ℚ)⁻¹ < 201 / 100)
    (hq3 : 3 ≤ q) (hq : csum (S \ T) = q * dprod T) :
    dprod T ^ 2 + csum T * csum (S \ T) = dprod S ↔
      dprod S ∣ dprod T ^ 2 + csum T * csum (S \ T) := by
  constructor
  · intro h; rw [h]
  · intro hdvd
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hS p (hT hp)
    have hBp : ∀ p ∈ S \ T, p.Prime := fun p hp => hS p (mem_sdiff.mp hp).1
    obtain ⟨m, hm⟩ := hdvd
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm
        have : 0 < dprod T ^ 2 := by have := dprod_pos' hTp; positivity
        omega
      · exact h0
    have ha0 : (0 : ℚ) < (dprod T : ℚ) := by exact_mod_cast dprod_pos' hTp
    have hb0 : (0 : ℚ) < (dprod (S \ T) : ℚ) := by exact_mod_cast dprod_pos' hBp
    have hcα : (csum T : ℚ) = (∑ p ∈ T, (p : ℚ)⁻¹) * (dprod T : ℚ) := by
      rw [recipSum_eq T hTp, div_mul_cancel₀ _ ha0.ne']
    have hcβ : (csum (S \ T) : ℚ) = (∑ p ∈ S \ T, (p : ℚ)⁻¹) * (dprod (S \ T) : ℚ) := by
      rw [recipSum_eq (S \ T) hBp, div_mul_cancel₀ _ hb0.ne']
    have hD : (dprod S : ℚ) = (dprod T : ℚ) * (dprod (S \ T) : ℚ) := by
      exact_mod_cast (dprod_split hT).symm
    have hsum : ∑ p ∈ S, (p : ℚ)⁻¹ = (∑ p ∈ T, (p : ℚ)⁻¹) + ∑ p ∈ S \ T, (p : ℚ)⁻¹ := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hT]
    have hαQ : (dprod T : ℚ) ^ 2 < (dprod S : ℚ) := by exact_mod_cast hα
    have hmQ : ((dprod T ^ 2 + csum T * csum (S \ T) : ℕ) : ℚ) = ((dprod S * m : ℕ) : ℚ) := by
      rw [hm]
    have hq' : (q : ℚ) * (dprod T : ℚ) = (csum (S \ T) : ℚ) := by exact_mod_cast hq.symm
    push_cast at hmQ
    rw [hcα, hcβ, hD] at hmQ
    rw [hcβ] at hq'
    rw [hsum] at hSig
    have hs1n : (0 : ℚ) ≤ ∑ p ∈ T, (p : ℚ)⁻¹ := sum_nonneg (fun p _ => by positivity)
    have hs2n : (0 : ℚ) ≤ ∑ p ∈ S \ T, (p : ℚ)⁻¹ := sum_nonneg (fun p _ => by positivity)
    rw [hD] at hαQ
    generalize (dprod T : ℚ) = a at ha0 hmQ hq' hαQ
    generalize (dprod (S \ T) : ℚ) = b at hb0 hmQ hq' hαQ
    generalize (∑ p ∈ T, (p : ℚ)⁻¹) = s1 at hmQ hSig hs1n
    generalize (∑ p ∈ S \ T, (p : ℚ)⁻¹) = s2 at hmQ hq' hSig hs2n
    have hab0 : 0 < a * b := mul_pos ha0 hb0
    have hab : a < b := by nlinarith
    have hamgm : s1 * s2 ≤ (s1 + s2) ^ 2 / 4 := by nlinarith [sq_nonneg (s1 - s2)]
    have hsq : (s1 + s2) ^ 2 < (201 / 100) ^ 2 :=
      pow_lt_pow_left₀ hSig (by linarith) two_ne_zero
    have hss : s1 * s2 < 10101 / 10000 := by nlinarith
    have hm3 : m < 3 := by
      have h1 : s1 * s2 * (a * b) < 2 * (a * b) :=
        mul_lt_mul_of_pos_right (by linarith) hab0
      have h2 : a * a < a * b := mul_lt_mul_of_pos_left hab ha0
      have h3 : a * b * (m : ℚ) < a * b * 3 := by
        have e : a * a + s1 * a * (s2 * b) = a * a + s1 * s2 * (a * b) := by ring
        nlinarith
      have h4 : (m : ℚ) < 3 := lt_of_mul_lt_mul_left h3 hab0.le
      exact_mod_cast h4
    have hm' : m = 1 ∨ m = 2 := by omega
    rcases hm' with h1 | h2
    · rw [hm, h1, mul_one]
    · exfalso
      rw [h2] at hmQ
      push_cast at hmQ
      have e1 : a * (a + s1 * s2 * b - 2 * b) = 0 := by linear_combination hmQ
      have h0 : a + s1 * s2 * b - 2 * b = 0 := by
        rcases mul_eq_zero.mp e1 with h | h
        · exact absurd h ha0.ne'
        · exact h
      have e2 : a = (2 - s1 * s2) * b := by linear_combination h0
      have e3 : (q : ℚ) * ((2 - s1 * s2) * b) = s2 * b := by rw [← e2]; exact hq'
      have e4 : (q : ℚ) * (2 - s1 * s2) = s2 :=
        mul_right_cancel₀ hb0.ne' (by linear_combination e3)
      have hq3' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
      have e5 : 3 * (2 - s1 * s2) ≤ (q : ℚ) * (2 - s1 * s2) :=
        mul_le_mul_of_nonneg_right hq3' (by linarith)
      linarith

/-! ### Parity -/

/-- **Every two-cycle has `|T|` odd** when `|S|` is odd and `2 ∈ S`. -/
theorem splitexact_parity {S T : Finset ℕ} {q : ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S)
    (hqS : q ∉ S) (hqp : q.Prime) (hq3 : 3 ≤ q) (hodd : S.card % 2 = 1) (h2 : 2 ∈ S)
    (hab : csum (T ∪ {q}) = dprod (S \ T)) (hba : csum (S \ T) = dprod (T ∪ {q})) :
    T.card % 2 = 1 := by
  have hqT : q ∉ T := fun h => hqS (hT h)
  have hcardS : T.card + (S \ T).card = S.card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hT]
  by_cases h2T : 2 ∈ T
  · -- `S \ T` is odd, `∂β = αq` is even
    have hBodd : ∀ p ∈ S \ T, Odd p := by
      intro p hp
      have hpS := (mem_sdiff.mp hp)
      rcases (hS p hpS.1).eq_two_or_odd' with h | h
      · exact absurd (h ▸ h2T) hpS.2
      · exact h
    have hpar := csum_odd_card hBodd
    have heven : csum (S \ T) % 2 = 0 := by
      rw [hba, dprod_insert_prime hqT]
      have : 2 ∣ dprod T := dvd_prod_of_mem _ h2T
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right this _)
    omega
  · -- `T` is odd, `α`, `q` odd, `β = α + q ∂α` even
    have hTodd : ∀ p ∈ T, Odd p := by
      intro p hp
      rcases (hS p (hT hp)).eq_two_or_odd' with h | h
      · exact absurd (h ▸ hp) h2T
      · exact h
    have hpar := csum_odd_card hTodd
    have hαodd : dprod T % 2 = 1 := by
      unfold dprod
      exact Nat.odd_iff.mp (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one hTodd)
    have hqodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hβeven : dprod (S \ T) % 2 = 0 := by
      have : 2 ∣ dprod (S \ T) := dvd_prod_of_mem _ (mem_sdiff.mpr ⟨h2, h2T⟩)
      exact Nat.mod_eq_zero_of_dvd this
    have hβ : dprod (S \ T) = dprod T + q * csum T := by
      rw [← hab, csum_insert_prime hqT (by omega)]; ring
    have := split_card_odd (dprod T : ℤ) (q : ℤ) (csum T : ℤ) (dprod (S \ T) : ℤ) (T.card : ℤ)
      (by exact_mod_cast hαodd) (by exact_mod_cast hqodd) (by exact_mod_cast hpar)
      (by exact_mod_cast hβ) (by exact_mod_cast hβeven)
    exact_mod_cast this

end SplitExactFull

end Erdos307
