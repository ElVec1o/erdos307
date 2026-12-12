import Erdos307.InfZero
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# The near-miss infimum is zero, over prime sets

`InfZero.infimum_zero` is the block argument over two abstract positive sequences with small terms
and unbounded block sums. Here it is instantiated with the primes of even and odd index,
`a k = 1/p_{2k}`, `b k = 1/p_{2k+1}`. The arithmetic input that `InfZero.lean` cited (both classes
diverge) is proved: `∑ 1/p` diverges (Mathlib, `not_summable_one_div_on_primes`), and since
`1/p_{2k+1} ≤ 1/p_{2k}` and `1/p_{2k+2} ≤ 1/p_{2k+1}`, convergence of either class would force
convergence of the other and of the whole sum.

* `infzero_primes`: for every `ε > 0` there are finite disjoint prime sets `P, Q` with
  `|σ(P)σ(Q) - 1| < ε`.
* `infzero_inf`: the infimum of `|σ(P)σ(Q) - 1|` over finite disjoint prime sets is `0`, and
  (`infzero_attained_iff`) it is attained exactly when \#307 has a solution.

Paper: Proposition `prop:infzero`.
-/

namespace Erdos307

open Finset Filter

/-- `1/p_i`, the reciprocal of the `i`-th prime (`p_0 = 2`). -/
noncomputable def pr (i : ℕ) : ℝ := ((Nat.nth Nat.Prime i : ℕ) : ℝ)⁻¹

lemma pr_pos (i : ℕ) : 0 < pr i :=
  inv_pos.mpr (by exact_mod_cast (Nat.prime_nth_prime i).pos)

lemma pr_anti {i j : ℕ} (h : i ≤ j) : pr j ≤ pr i := by
  unfold pr
  apply inv_anti₀ (by exact_mod_cast (Nat.prime_nth_prime i).pos)
  exact_mod_cast Nat.nth_monotone Nat.infinite_setOf_prime h

lemma not_summable_pr : ¬ Summable pr := by
  intro hs
  apply not_summable_one_div_on_primes
  have hinj := Nat.nth_injective Nat.infinite_setOf_prime
  rw [← hinj.summable_iff (f := Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n))]
  · convert hs using 1
    funext i
    simp [pr]
  · intro x hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOf_prime] at hx
    exact Set.indicator_of_notMem hx _

lemma not_summable_even : ¬ Summable (fun k => pr (2 * k)) := by
  intro he
  apply not_summable_pr
  apply Summable.even_add_odd he
  exact Summable.of_nonneg_of_le (fun k => (pr_pos _).le)
    (fun k => pr_anti (by omega : 2 * k ≤ 2 * k + 1)) he

lemma not_summable_odd : ¬ Summable (fun k => pr (2 * k + 1)) := by
  intro ho
  apply not_summable_even
  have h : Summable (fun k => pr (2 * (k + 1))) :=
    Summable.of_nonneg_of_le (fun k => (pr_pos _).le)
      (fun k => pr_anti (by omega : 2 * k + 1 ≤ 2 * (k + 1))) ho
  exact (summable_nat_add_iff 1 (f := fun k => pr (2 * k))).mp h

lemma blocks_unbounded {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hns : ¬ Summable f) (N : ℕ) (B : ℝ) :
    ∃ M, B < ∑ i ∈ Finset.Ico N M, f i := by
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp hns
  obtain ⟨M, hM1, hM2⟩ :=
    ((ht.eventually (eventually_gt_atTop (B + ∑ i ∈ range N, f i))).and
      (eventually_ge_atTop N)).exists
  refine ⟨M, ?_⟩
  rw [Finset.sum_Ico_eq_sub f hM2]
  linarith

lemma pr_small {δ : ℝ} (hδ : 0 < δ) : ∃ N, ∀ i, N ≤ i → pr i < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun i hi => ?_⟩
  have hle : i ≤ Nat.nth Nat.Prime i := (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le i
  have hpos : (0 : ℝ) < (Nat.nth Nat.Prime i : ℕ) := by exact_mod_cast (Nat.prime_nth_prime i).pos
  unfold pr
  rw [inv_lt_comm₀ hpos hδ, ← one_div]
  calc 1 / δ < (N : ℝ) := hN
    _ ≤ (i : ℝ) := by exact_mod_cast hi
    _ ≤ _ := by exact_mod_cast hle

/-- **`prop:infzero`, the approximation.** For every `ε > 0` there are finite disjoint sets of
primes `P, Q` with `|σ(P)σ(Q) - 1| < ε`. -/
theorem infzero_primes {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧ Disjoint P Q ∧
      |(∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹) * (∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹) - 1| < ε := by
  have hinj := Nat.nth_injective Nat.infinite_setOf_prime
  obtain ⟨I, J, hIJ⟩ := infimum_zero (a := fun k => pr (2 * k)) (b := fun k => pr (2 * k + 1)) hε
    (fun i => pr_pos _) (fun i => pr_pos _)
    (fun δ hδ => by
      obtain ⟨N, hN⟩ := pr_small hδ
      exact ⟨N, fun i hi => hN _ (by omega)⟩)
    (fun δ hδ => by
      obtain ⟨N, hN⟩ := pr_small hδ
      exact ⟨N, fun i hi => hN _ (by omega)⟩)
    (blocks_unbounded (fun n => (pr_pos _).le) not_summable_even)
    (blocks_unbounded (fun n => (pr_pos _).le) not_summable_odd)
  have hinjE : Function.Injective (fun k => Nat.nth Nat.Prime (2 * k)) :=
    fun x y h => by have := hinj h; omega
  have hinjO : Function.Injective (fun k => Nat.nth Nat.Prime (2 * k + 1)) :=
    fun x y h => by have := hinj h; omega
  refine ⟨I.image (fun k => Nat.nth Nat.Prime (2 * k)), J.image (fun k => Nat.nth Nat.Prime (2 * k + 1)),
    ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp; exact Nat.prime_nth_prime _
  · intro p hp; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp; exact Nat.prime_nth_prime _
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hq
    have := hinj hl; omega
  · rw [Finset.sum_image (fun x _ y _ h => hinjE h), Finset.sum_image (fun x _ y _ h => hinjO h)]
    exact hIJ

/-- The set of near-miss values `|σ(P)σ(Q) - 1|` over finite disjoint prime sets. -/
def nearMiss : Set ℝ :=
  {x | ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧ Disjoint P Q ∧
    x = |(∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹) * (∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹) - 1|}

/-- **`prop:infzero`.** `inf { |σ(P)σ(Q) - 1| : P, Q finite disjoint prime sets } = 0`. -/
theorem infzero_inf : sInf nearMiss = 0 := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_, ∅, ∅, by simp, by simp, by simp, rfl⟩
  · rintro x ⟨P, Q, -, -, -, rfl⟩; exact abs_nonneg _
  · intro w hw
    obtain ⟨P, Q, hP, hQ, hd, h⟩ := infzero_primes hw
    exact ⟨_, ⟨P, Q, hP, hQ, hd, rfl⟩, h⟩

/-- **`prop:infzero`, the second clause.** The infimum is attained iff \#307 has a solution (over
finite disjoint prime sets). -/
theorem infzero_attained_iff : (0 : ℝ) ∈ nearMiss ↔
    ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧ Disjoint P Q ∧
      (∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹) * (∑ q ∈ Q, ((q : ℕ) : ℝ)⁻¹) = 1 := by
  constructor
  · rintro ⟨P, Q, hP, hQ, hd, h⟩
    exact ⟨P, Q, hP, hQ, hd, by
      have := h.symm; rw [abs_eq_zero, sub_eq_zero] at this; exact this⟩
  · rintro ⟨P, Q, hP, hQ, hd, h⟩
    exact ⟨P, Q, hP, hQ, hd, by rw [h]; simp⟩

end Erdos307
