import Erdos307.Coprime60Full

/-!
# `cor:threethirteen`: the printed equivalence is false for coprime families; true for primes

The coprime relaxation of \#307 asks for families `P, Q` of pairwise coprime integers with
`(∑_P 1/a)(∑_Q 1/b) = 1`. A two-member solution containing `1` is `P = {1, β - 1}`, `Q = B`,
`β = ∏B`; by `prop:twoside` at `u = 1` it is a solution iff `D(B) = β - 1`, i.e.
`∑_{b∈B} 1/b + 1/β = 1`.

The paper (`cor:threethirteen`, up to v1.78.2) then reads `∑_{b∈B} 1/b` as `∑_{q ∣ β} 1/q` and
concludes that these solutions are exactly the primary pseudoperfect numbers, and that \#313 is
equivalent to the relaxation having infinitely many such solutions. Both claims are FALSE when the
members of `B` may be composite, which the relaxation allows:

* `threethirteen_counter`: `B = {2, 3, 7, 43, 1807}` (`1807 = 13·139`, Sylvester's sequence) is a
  pairwise coprime family, `β = 3263442`, `({1, 3263441}, B)` solves the relaxation, but
  `∑_{q∣β} 1/q + 1/β ≠ 1`: `β` is not primary pseudoperfect.
* `relax_one_infinite`: the relaxation has infinitely many two-member solutions containing `1`
  (unconditionally: `B ↦ B ∪ {β + 1}`, Sylvester's recursion, `relax_step`), while \#313 is open.

What is true (`threethirteen_primes`): when `B` is a nonempty set of primes, `({1, β - 1}, B)` solves
the relaxation iff `β` is primary pseudoperfect (`∑_{q∣β} 1/q + 1/β = 1`); `β - 1` is then
automatically coprime to every member. So \#313 is equivalent to infinitely many such solutions
with `B` a set of primes.

Paper: Corollary `cor:threethirteen`.
-/

namespace Erdos307

open Finset

/-- The two-member relaxation solution containing `1`, `({1, β - 1}, B)`, `β = ∏B ≥ 3`, `B` a
pairwise coprime family of integers `≥ 2`. -/
def RelaxOne (B : Finset ℕ) : Prop :=
  (∀ b ∈ B, 2 ≤ b) ∧ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nat.Coprime a b) ∧ 3 ≤ dprod B ∧
    (1 + 1 / ((dprod B : ℚ) - 1)) * ∑ b ∈ B, (b : ℚ)⁻¹ = 1

/-- The relaxation equation at `u = 1` is `∑_B 1/b + 1/β = 1`. -/
lemma relax_iff {B : Finset ℕ} (h3 : 3 ≤ dprod B) :
    (1 + 1 / ((dprod B : ℚ) - 1)) * ∑ b ∈ B, (b : ℚ)⁻¹ = 1 ↔
      ∑ b ∈ B, (b : ℚ)⁻¹ + 1 / (dprod B : ℚ) = 1 := by
  have hb : (3 : ℚ) ≤ (dprod B : ℚ) := by exact_mod_cast h3
  have h1 : (dprod B : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (dprod B : ℚ) ≠ 0 := by linarith
  have e : 1 + 1 / ((dprod B : ℚ) - 1) = (dprod B : ℚ) / ((dprod B : ℚ) - 1) := by
    field_simp; ring
  rw [e]
  constructor
  · intro h
    have : ∑ b ∈ B, (b : ℚ)⁻¹ = ((dprod B : ℚ) - 1) / (dprod B : ℚ) := by
      field_simp at h ⊢; linarith
    rw [this]; field_simp; ring
  · intro h
    have : ∑ b ∈ B, (b : ℚ)⁻¹ = ((dprod B : ℚ) - 1) / (dprod B : ℚ) := by
      field_simp at h ⊢; linarith
    rw [this]; field_simp

/-- `β - 1` is coprime to every member of `B` (each divides `β`). -/
lemma relax_coprime {B : Finset ℕ} (h3 : 3 ≤ dprod B) {b : ℕ} (hb : b ∈ B) :
    Nat.Coprime (dprod B - 1) b := by
  have hdvd : b ∣ dprod B := Finset.dvd_prod_of_mem _ hb
  obtain ⟨k, hk⟩ := hdvd
  have : dprod B - 1 + 1 = b * k := by omega
  rw [Nat.coprime_comm, Nat.Coprime]
  have hg : Nat.gcd b (dprod B - 1) ∣ 1 := by
    have h1 : Nat.gcd b (dprod B - 1) ∣ b * k := Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) k
    have h2 : Nat.gcd b (dprod B - 1) ∣ dprod B - 1 := Nat.gcd_dvd_right _ _
    rw [← this] at h1
    exact (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp hg

/-- **The correct form.** For a nonempty set `B` of primes, `({1, β - 1}, B)` solves the relaxation
iff `β = ∏B` is primary pseudoperfect: `∑_{q ∣ β} 1/q + 1/β = 1`. -/
theorem threethirteen_primes {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (h3 : 3 ≤ dprod B) :
    ((1 + 1 / ((dprod B : ℚ) - 1)) * ∑ b ∈ B, (b : ℚ)⁻¹ = 1 ↔
      ∑ q ∈ (dprod B).primeFactors, (q : ℚ)⁻¹ + 1 / (dprod B : ℚ) = 1) ∧
      ∀ b ∈ B, Nat.Coprime (dprod B - 1) b := by
  have hpf : (dprod B).primeFactors = B := Nat.primeFactors_prod hB
  rw [hpf]
  exact ⟨relax_iff h3, fun b hb => relax_coprime h3 hb⟩

/-- **The counterexample.** `B = {2, 3, 7, 43, 1807}`: a pairwise coprime family of integers `≥ 2`
with `β = 3263442`; `({1, 3263441}, B)` solves the relaxation, `1807 = 13·139` is composite, and
`β` is not primary pseudoperfect (`β = 2·3·7·13·43·139`). -/
theorem threethirteen_counter :
    RelaxOne {2, 3, 7, 43, 1807} ∧ dprod {2, 3, 7, 43, 1807} = 3263442 ∧ ¬ (1807).Prime ∧
      (3263442 : ℕ).primeFactors = {2, 3, 7, 13, 43, 139} ∧
      ∑ q ∈ (3263442 : ℕ).primeFactors, (q : ℚ)⁻¹ + 1 / (3263442 : ℚ) ≠ 1 := by
  have hd : dprod ({2, 3, 7, 43, 1807} : Finset ℕ) = 3263442 := by
    unfold dprod; decide
  have hpf : (3263442 : ℕ).primeFactors = {2, 3, 7, 13, 43, 139} := by
    have e : (3263442 : ℕ) = 2 * (3 * (7 * (13 * (43 * 139)))) := by norm_num
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hd, by norm_num, hpf, ?_⟩
  · intro b hb; simp at hb; omega
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | norm_num
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · rw [hpf]; norm_num

/-- **Sylvester's step.** If `B` is a pairwise coprime family of integers `≥ 2` with
`∑_B 1/b + 1/β = 1`, so is `B ∪ {β + 1}`, with product `β(β + 1)`. -/
lemma relax_step {B : Finset ℕ} (hB : RelaxOne B) :
    RelaxOne (insert (dprod B + 1) B) ∧ dprod (insert (dprod B + 1) B) = dprod B * (dprod B + 1) := by
  obtain ⟨h2, hcop, h3, heq⟩ := hB
  have hnot : dprod B + 1 ∉ B := by
    intro hm
    have : dprod B + 1 ≤ dprod B :=
      Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem _ hm)
    omega
  have hprod : dprod (insert (dprod B + 1) B) = dprod B * (dprod B + 1) := by
    show ∏ p ∈ insert (dprod B + 1) B, p = dprod B * (dprod B + 1)
    rw [Finset.prod_insert hnot]; unfold dprod; ring
  have h3' : 3 ≤ dprod (insert (dprod B + 1) B) := by rw [hprod]; nlinarith
  refine ⟨⟨?_, ?_, h3', ?_⟩, hprod⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · omega
    · exact h2 b hb
  · have hc : ∀ b ∈ B, Nat.Coprime (dprod B + 1) b := by
      intro b hb
      have hdvd : b ∣ dprod B := Finset.dvd_prod_of_mem _ hb
      rw [Nat.coprime_comm, Nat.Coprime]
      have : Nat.gcd b (dprod B + 1) ∣ 1 :=
        (Nat.dvd_add_right (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hdvd)).mp (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_one.mp this
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact absurd rfl hab
    · exact hc b hb
    · exact (hc a ha).symm
    · exact hcop a ha b hb hab
  · rw [relax_iff h3'] at ⊢
    rw [relax_iff h3] at heq
    rw [Finset.sum_insert hnot, hprod]
    have hb : (3 : ℚ) ≤ (dprod B : ℚ) := by exact_mod_cast h3
    push_cast
    have h0 : (dprod B : ℚ) ≠ 0 := by linarith
    have h1 : (dprod B : ℚ) + 1 ≠ 0 := by linarith
    have : ∑ b ∈ B, (b : ℚ)⁻¹ = 1 - 1 / (dprod B : ℚ) := by linarith
    rw [this]; field_simp; ring

/-- **Infinitely many two-member solutions containing `1`**, unconditionally. -/
theorem relax_one_infinite : Set.Infinite {β : ℕ | ∃ B : Finset ℕ, RelaxOne B ∧ dprod B = β} := by
  have hbase : RelaxOne {2, 3} := by
    have hd : dprod ({2, 3} : Finset ℕ) = 6 := by unfold dprod; decide
    refine ⟨?_, ?_, by rw [hd]; norm_num, by rw [hd]; norm_num⟩
    · intro b hb; simp at hb; omega
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | norm_num
  have hgrow : ∀ k : ℕ, ∃ B, RelaxOne B ∧ k < dprod B := by
    intro k
    induction k with
    | zero => exact ⟨_, hbase, by have := hbase.2.2.1; omega⟩
    | succ k ih =>
      obtain ⟨B, hB, hk⟩ := ih
      obtain ⟨hB', hp⟩ := relax_step hB
      refine ⟨_, hB', ?_⟩
      rw [hp]
      have := hB.2.2.1
      nlinarith
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨B, hB, hk⟩ := hgrow M
  have := hM ⟨B, hB, rfl⟩
  omega

end Erdos307
