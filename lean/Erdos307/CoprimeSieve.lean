import Erdos307.Coprime
import Erdos307.Injective

/-!
# `prop:coprimesieve`: the smoothness test for the coprime relaxation

`A` is a pairwise coprime family of positive integers, `α = ∏A`, `x = ∑_A 1/a`,
`β = ∑_A α/a`; `y_max(β) = ∑_{p^e ∥ β} 1/p^e` (`ymax`).

* `prod_eq_of_mul_one`: if a pairwise coprime family `B` of positive integers has `x·y = 1`
  (`y = ∑_B 1/b`), then `∏B = β` and `∑_B ∏B/b = α` (both fractions are in lowest terms).
* `sum_le_ymax`: for a pairwise coprime family `B` of integers `≥ 2`, `∑_B 1/b ≤ y_max(∏B)`.
* `coprimesieve_full`: hence, for `B` of integers `≥ 2`, `y_max(β) ≥ 1/x`.
* `beta_mod`: for every modulus `m` coprime to `α` (in particular `m = p^e`, `p ∤ α`),
  `β ≡ α ∑_A a⁻¹ (mod m)` in `ZMod m`.
* `coprimesieve_counter`: the printed statement is FALSE if the family `B` may contain `1`, which is
  how the paper itself uses "coprime family" in the weakened variant: `A = {2,3}`, `B = {1,5}`
  (`1 = (1/2 + 1/3)(1 + 1/5)`, the paper's own example) has `β = 5` and `y_max(5) = 1/5 < 6/5 = 1/x`.
  The statement holds with `B` a family of pairwise coprime integers `≥ 2` (the hypothesis of
  `prop:coprimeone`).

Paper: Proposition `prop:coprimesieve`.
-/

namespace Erdos307

namespace CoprimeSieve

open Finset

/-- A pairwise coprime family of positive integers. -/
def PCF (A : Finset ℕ) : Prop := (∀ a ∈ A, 0 < a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b

/-- `β = ∑_A α/a`. -/
def numer (A : Finset ℕ) : ℕ := ∑ b ∈ A, (∏ c ∈ A, c) / b

/-- `y_max(n) = ∑_{p^e ∥ n} 1/p^e`. -/
noncomputable def ymax (n : ℕ) : ℚ :=
  ∑ p ∈ n.primeFactors, (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)

lemma numer_coprime {A : Finset ℕ} (hA : PCF A) : Nat.Coprime (numer A) (∏ c ∈ A, c) :=
  Nat.Coprime.prod_right (fun a ha => Coprime.coprime_numerator hA.1 hA.2 ha)

lemma prod_pos' {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) : 0 < ∏ c ∈ A, c := prod_pos hA

lemma recip_eq {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) :
    ∑ a ∈ A, (1 : ℚ) / (a : ℚ) = (numer A : ℚ) / ((∏ c ∈ A, c : ℕ) : ℚ) := by
  have hα : (0 : ℚ) < ((∏ c ∈ A, c : ℕ) : ℚ) := by exact_mod_cast prod_pos' hA
  unfold numer
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl (fun a ha => ?_)
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast hA a ha
  have hdvd : a ∣ ∏ c ∈ A, c := dvd_prod_of_mem _ ha
  rw [Nat.cast_div hdvd ha0.ne']
  field_simp

/-- **`x·y = 1` forces `∏B = β` and `∑_B ∏B/b = α`.** -/
theorem prod_eq_of_mul_one {A B : Finset ℕ} (hA : PCF A) (hB : PCF B)
    (hxy : (∑ a ∈ A, (1 : ℚ) / a) * (∑ b ∈ B, (1 : ℚ) / b) = 1) :
    ∏ c ∈ B, c = numer A ∧ numer B = ∏ c ∈ A, c := by
  have hα : (0 : ℚ) < ((∏ c ∈ A, c : ℕ) : ℚ) := by exact_mod_cast prod_pos' hA.1
  have hγ : (0 : ℚ) < ((∏ c ∈ B, c : ℕ) : ℚ) := by exact_mod_cast prod_pos' hB.1
  rw [recip_eq hA.1, recip_eq hB.1] at hxy
  have hcross : numer A * numer B = (∏ c ∈ B, c) * (∏ c ∈ A, c) := by
    have : ((numer A * numer B : ℕ) : ℚ) = (((∏ c ∈ B, c) * (∏ c ∈ A, c) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      field_simp at hxy
      linarith
    exact_mod_cast this
  have hden : ∏ c ∈ A, c = numer B :=
    den_eq_of_coprime_cross (numer_coprime hA) (numer_coprime hB).symm hcross
  refine ⟨?_, hden.symm⟩
  rw [← hden] at hcross
  have hpos := prod_pos' hA.1
  have : numer A * (∏ c ∈ A, c) = (∏ c ∈ B, c) * (∏ c ∈ A, c) := hcross
  exact (Nat.eq_of_mul_eq_mul_right hpos this).symm

/-- In a pairwise coprime family with product `β`, a prime of `b` has the same exponent in `b` and
in `β`. -/
lemma factorization_eq {B : Finset ℕ} (hB : PCF B) {b : ℕ} (hb : b ∈ B) {p : ℕ}
    (hp : p ∈ b.primeFactors) :
    (∏ c ∈ B, c).factorization p = b.factorization p := by
  have hR0 : ∏ c ∈ B.erase b, c ≠ 0 := (prod_pos (fun c hc => hB.1 c (mem_of_mem_erase hc))).ne'
  have hb0 : b ≠ 0 := (hB.1 b hb).ne'
  have hcop : Nat.Coprime b (∏ c ∈ B.erase b, c) :=
    Nat.Coprime.prod_right (fun c hc => hB.2 b hb c (mem_of_mem_erase hc) (ne_of_mem_erase hc).symm)
  have hpR : ¬ p ∣ ∏ c ∈ B.erase b, c := by
    intro h
    have hpb := Nat.dvd_of_mem_primeFactors hp
    have := Nat.dvd_gcd hpb h
    rw [hcop.gcd_eq_one] at this
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)
  rw [← mul_prod_erase B (fun c => c) hb, Nat.factorization_mul hb0 hR0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpR, add_zero]

/-- **The maximisation.** For a pairwise coprime family `B` of integers `≥ 2`,
`∑_B 1/b ≤ y_max(∏B)`. -/
theorem sum_le_ymax {B : Finset ℕ} (hB : PCF B) (h2 : ∀ b ∈ B, 2 ≤ b) :
    ∑ b ∈ B, (1 : ℚ) / b ≤ ymax (∏ c ∈ B, c) := by
  set β := ∏ c ∈ B, c with hβ
  have hβ0 : β ≠ 0 := (prod_pos' hB.1).ne'
  set f : ℕ → ℚ := fun p => (1 : ℚ) / ((p ^ β.factorization p : ℕ) : ℚ) with hf
  have hfnn : ∀ p, 0 ≤ f p := fun p => by simp only [hf]; positivity
  -- step 1: `1/b ≤ ∑_{p ∣ b} f p`
  have h1 : ∀ b ∈ B, (1 : ℚ) / b ≤ ∑ p ∈ b.primeFactors, f p := by
    intro b hb
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by have := h2 b hb; omega : 1 < b)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hfe : f p = (1 : ℚ) / ((p ^ b.factorization p : ℕ) : ℚ) := by
      simp only [hf]; rw [factorization_eq hB hb hp]
    have hdvd : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
    have hle : ((p ^ b.factorization p : ℕ) : ℚ) ≤ (b : ℚ) := by
      exact_mod_cast Nat.le_of_dvd (hB.1 b hb) hdvd
    have hpos : (0 : ℚ) < ((p ^ b.factorization p : ℕ) : ℚ) := by
      exact_mod_cast pow_pos hpp.pos _
    calc (1 : ℚ) / b ≤ (1 : ℚ) / ((p ^ b.factorization p : ℕ) : ℚ) :=
          one_div_le_one_div_of_le hpos hle
      _ = f p := hfe.symm
      _ ≤ ∑ q ∈ b.primeFactors, f q := single_le_sum (fun q _ => hfnn q) hp
  -- step 2: the prime sets of the members are disjoint and lie in `β.primeFactors`
  have hdisj : (B : Set ℕ).PairwiseDisjoint (fun b => b.primeFactors) := by
    intro b hb c hc hbc
    exact Nat.Coprime.disjoint_primeFactors (hB.2 b hb c hc hbc)
  have hsub : B.biUnion (fun b => b.primeFactors) ⊆ β.primeFactors := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hp
    rw [Nat.mem_primeFactors] at hpb ⊢
    exact ⟨hpb.1, (hpb.2.1.trans (dvd_prod_of_mem _ hb)), hβ0⟩
  calc ∑ b ∈ B, (1 : ℚ) / b ≤ ∑ b ∈ B, ∑ p ∈ b.primeFactors, f p := sum_le_sum h1
    _ = ∑ p ∈ B.biUnion (fun b => b.primeFactors), f p := (sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ β.primeFactors, f p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hfnn p)
    _ = ymax β := rfl

/-- **`prop:coprimesieve`, the necessary condition** (with `B` a family of pairwise coprime integers
`≥ 2`): `y_max(β) ≥ 1/x`. -/
theorem coprimesieve_full {A B : Finset ℕ} (hA : PCF A) (hB : PCF B) (h2 : ∀ b ∈ B, 2 ≤ b)
    (hxy : (∑ a ∈ A, (1 : ℚ) / a) * (∑ b ∈ B, (1 : ℚ) / b) = 1) :
    1 / (∑ a ∈ A, (1 : ℚ) / a) ≤ ymax (numer A) := by
  have hy : ∑ b ∈ B, (1 : ℚ) / b = 1 / (∑ a ∈ A, (1 : ℚ) / a) := eq_one_div_of_mul_eq_one_right hxy
  rw [← hy, ← (prod_eq_of_mul_one hA hB hxy).1]
  exact sum_le_ymax hB h2

/-- **The congruence.** For `m` coprime to `α`, `β ≡ α ∑_A a⁻¹ (mod m)`. -/
theorem beta_mod {A : Finset ℕ} (_hA : PCF A) {m : ℕ} (hm : Nat.Coprime (∏ c ∈ A, c) m) :
    ((numer A : ℕ) : ZMod m) = ((∏ c ∈ A, c : ℕ) : ZMod m) * ∑ a ∈ A, ((a : ℕ) : ZMod m)⁻¹ := by
  unfold numer
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl (fun a ha => ?_)
  have hdvd : a ∣ ∏ c ∈ A, c := dvd_prod_of_mem _ ha
  have hcop : Nat.Coprime a m := Nat.Coprime.coprime_dvd_left hdvd hm
  have hinv : ((a : ℕ) : ZMod m) * ((a : ℕ) : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one a hcop
  have e : (((∏ c ∈ A, c) / a : ℕ) : ZMod m) * ((a : ℕ) : ZMod m) = ((∏ c ∈ A, c : ℕ) : ZMod m) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [← e, mul_assoc, hinv, mul_one]

/-- **The printed statement fails when `1 ∈ B` is allowed.** `A = {2,3}`, `B = {1,5}`. -/
theorem coprimesieve_counter :
    PCF ({2, 3} : Finset ℕ) ∧ PCF ({1, 5} : Finset ℕ) ∧
      (∑ a ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / a) * (∑ b ∈ ({1, 5} : Finset ℕ), (1 : ℚ) / b) = 1 ∧
      numer ({2, 3} : Finset ℕ) = 5 ∧ ymax 5 = 1 / 5 ∧
      ymax (numer ({2, 3} : Finset ℕ)) < 1 / (∑ a ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / a) := by
  have hn : numer ({2, 3} : Finset ℕ) = 5 := by decide
  have hp5 : Nat.Prime 5 := by norm_num
  have hy : ymax 5 = 1 / 5 := by
    unfold ymax
    rw [hp5.primeFactors, sum_singleton, hp5.factorization_self]
    norm_num
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by norm_num, hn, hy, ?_⟩
  rw [hn, hy]
  norm_num

end CoprimeSieve

end Erdos307
