import Erdos307.BarrierSharp
import Erdos307.PairForm
import Erdos307.Bridge
import Erdos307.RhoBarrier

/-!
# Solution structure in one theorem; the `ρ < 1` barrier with a proved threshold

* `thm:structure` (`structure_full`): for finite prime sets with `(N_P/D_P)(N_Q/D_Q) = 1`:
  `N_P = D_Q`, `N_Q = D_P`, `P ∩ Q = ∅`, `N_P` squarefree with prime support exactly `Q`, `N_Q`
  squarefree with support `P`, and `D_Q = s·D_P` with `s = N_P/D_P`. (`Rigidity.solution_structure`
  is the first two over coprime fractions; the rest was spread over several files.)
* `thm:rhobarrier` (`rhobarrier_sharp`, `rho_lt_one_of_small`): `n` squarefree, `n'` squarefree,
  `σ(n) > 1`, `σ(n') ≥ σ(n)` give `n n' ≥ Π₅₉ > 8.77·10¹¹²` and moreover `n² ≥ Π₅₉/T₅₉`, so
  `n > 2.09·10⁵⁶`. Hence `ρ < 1` (`σ(n') < σ(n)`) whenever `n n' < Π₅₉` or `n ≤ 2.09·10⁵⁶`.
  The paper's last clause, "`ρ < 1` for every `n < √Π₅₉`, that is `n < 10^56.5`", is NOT proved
  here and does not follow from the paper's argument (`n' > n` and `n n' ≥ Π₅₉` bound `n'`, not `n`,
  below by `√Π₅₉`); the threshold that the argument gives is `√(Π₅₉/T₅₉) = 2.0929·10⁵⁶`.

Paper: Theorem `thm:structure`, Theorem `thm:rhobarrier`.
-/

namespace Erdos307

open Finset

/-- **`thm:structure`.** -/
theorem structure_full {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (csum P : ℚ) / dprod P * ((csum Q : ℚ) / dprod Q) = 1) :
    csum P = dprod Q ∧ csum Q = dprod P ∧ Disjoint P Q ∧
      Squarefree (csum P) ∧ (csum P).primeFactors = Q ∧
      Squarefree (csum Q) ∧ (csum Q).primeFactors = P ∧
      (dprod Q : ℚ) = ((csum P : ℚ) / dprod P) * dprod P := by
  have hdP : (0 : ℚ) < (dprod P : ℚ) := by exact_mod_cast dprod_pos hP
  have hdQ : (0 : ℚ) < (dprod Q : ℚ) := by exact_mod_cast dprod_pos hQ
  obtain ⟨h1, h2⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
    (by exact_mod_cast hdP.ne') (by exact_mod_cast hdQ.ne') heq
  have hdisj : Disjoint P Q := solution_disjoint hP hQ h2
  refine ⟨h1, h2, hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact squarefree_dprod hQ
  · rw [h1]; unfold dprod; exact Nat.primeFactors_prod hQ
  · rw [h2]; exact squarefree_dprod hP
  · rw [h2]; unfold dprod; exact Nat.primeFactors_prod hP
  · rw [div_mul_cancel₀ _ hdP.ne']; exact_mod_cast h1.symm

/-- **`thm:rhobarrier`, with the threshold the argument gives.** -/
theorem rhobarrier_sharp {n : ℕ} (hn : Squarefree n)
    (hσ : 1 < ∑ p ∈ n.primeFactors, (p : ℚ)⁻¹)
    (hρ : ∑ p ∈ n.primeFactors, (p : ℚ)⁻¹ ≤ ∑ p ∈ (ad n).primeFactors, (p : ℚ)⁻¹)
    (hn' : Squarefree (ad n)) :
    (P59 : ℚ) ≤ (n : ℚ) * (ad n : ℚ) ∧ (877 * 10 ^ 110 : ℚ) < (P59 : ℚ) ∧
      C59s ≤ (n : ℚ) ^ 2 ∧ (209 * 10 ^ 54 : ℚ) < (n : ℚ) := by
  set P := n.primeFactors with hPdef
  set Q := (ad n).primeFactors with hQdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hdPn : dprod P = n := dprod_primeFactors hn
  have hdQn : dprod Q = ad n := dprod_primeFactors hn'
  have hcP : csum P = ad n := rfl
  have hcop : Nat.Coprime (ad n) n := by
    have := rigidity_coprime P hP; rwa [hcP, hdPn] at this
  have hdisj : Disjoint P Q := (Nat.Coprime.disjoint_primeFactors hcop).symm
  have hU : ∀ r ∈ P ∪ Q, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hP r h
    · exact hQ r h
  have hTsplit : (∑ r ∈ P ∪ Q, (r : ℚ)⁻¹)
      = (∑ p ∈ P, (p : ℚ)⁻¹) + (∑ q ∈ Q, (q : ℚ)⁻¹) := Finset.sum_union hdisj
  have hcard : 59 ≤ (P ∪ Q).card :=
    card_ge_59_of_recipSum_ge_two hU (by rw [hTsplit]; linarith)
  have hR : (dprod (P ∪ Q) : ℚ) = (n : ℚ) * (ad n : ℚ) := by
    have : dprod (P ∪ Q) = dprod P * dprod Q := by unfold dprod; exact Finset.prod_union hdisj
    rw [this, hdPn, hdQn]; push_cast; ring
  have hge := dprod_ge_first hU hcard
  rw [prod_first59, hR] at hge
  have hc0 : (0 : ℚ) ≤ C59s := by unfold C59s; positivity
  have hratio := ratio_of_extremal hU hc0 (hmono59s _ hcard)
  rw [hTsplit, hR] at hratio
  have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
  have had : (ad n : ℚ) = (∑ p ∈ P, (p : ℚ)⁻¹) * (n : ℚ) := by
    rw [recipSum_eq P hP, hdPn, ← hcP]; field_simp
  have hT : 0 < (∑ p ∈ P, (p : ℚ)⁻¹) + (∑ q ∈ Q, (q : ℚ)⁻¹) := by linarith
  have hsq : C59s ≤ (n : ℚ) ^ 2 := by
    have h4 : C59s * ((∑ p ∈ P, (p : ℚ)⁻¹) + (∑ q ∈ Q, (q : ℚ)⁻¹))
        ≤ (n : ℚ) ^ 2 * ((∑ p ∈ P, (p : ℚ)⁻¹) + (∑ q ∈ Q, (q : ℚ)⁻¹)) := by
      rw [had] at hratio; nlinarith [sq_nonneg (n : ℚ)]
    exact le_of_mul_le_mul_right h4 hT
  have hlt : (209 * 10 ^ 54 : ℚ) ^ 2 < C59s := by unfold C59s P59 N59; norm_num
  have hn209 : (209 * 10 ^ 54 : ℚ) < (n : ℚ) := by
    by_contra hle; push Not at hle
    have : (n : ℚ) ^ 2 ≤ (209 * 10 ^ 54 : ℚ) ^ 2 := pow_le_pow_left₀ hnpos.le hle 2
    linarith
  exact ⟨hge, by unfold P59; norm_num, hsq, hn209⟩

/-- **`thm:rhobarrier`, the consequence.** For squarefree `n` with squarefree `n'` and `σ(n) > 1`:
if `n n' < Π₅₉` or `n ≤ 2.09·10⁵⁶`, then `ρ < 1`, i.e. `σ(n') < σ(n)`. -/
theorem rho_lt_one_of_small {n : ℕ} (hn : Squarefree n) (hn' : Squarefree (ad n))
    (hσ : 1 < ∑ p ∈ n.primeFactors, (p : ℚ)⁻¹)
    (hsmall : (n : ℚ) * (ad n : ℚ) < (P59 : ℚ) ∨ (n : ℚ) ≤ 209 * 10 ^ 54) :
    ∑ p ∈ (ad n).primeFactors, (p : ℚ)⁻¹ < ∑ p ∈ n.primeFactors, (p : ℚ)⁻¹ := by
  by_contra hle; push Not at hle
  have h := rhobarrier_sharp hn hσ hle hn'
  rcases hsmall with h1 | h1
  · linarith [h.1]
  · linarith [h.2.2.2]

end Erdos307
