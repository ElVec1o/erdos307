import Erdos307.L61Nec
import Erdos307.Frame

/-!
# The composite mechanism: `|P| = 2` is one line and one primality

`prop:compositea`. For `a = 2m`, `m` odd squarefree (`m = ∏M`, `2 ∉ M`): `a' = m + 2m'`
(`compositea_deriv`). For `m = q` an odd prime the two-cycle with `P = {2, q}` (`a = 2q`) and the
other member `b = ∏Q` is equivalent to `b = q + 2` and `b' = 2b − 4` (`compositea_iff`; the
converse direction is the paper's "any such `b` is a solution", including
`σ(a)σ(b) = (1/2 + 1/q)(2 − 4/(q+2)) = 1`). Hence (`compositea`) `#307` with `P = {2, q}` for an odd
prime `q` holds iff some squarefree `b` has `b' = 2b − 4` with `b − 2` an odd prime.
(The paper writes "`b − 2` prime"; `b − 2 = 2` would give `b = 4`, not squarefree. We state the odd
form.)

Paper: Proposition `prop:compositea`.
-/

namespace Erdos307
open Finset

/-- `a = 2m`: `a' = m + 2m'`. -/
theorem compositea_deriv {M : Finset ℕ} (h2 : 2 ∉ M) :
    csum (M ∪ {2}) = dprod M + 2 * csum M ∧ dprod (M ∪ {2}) = 2 * dprod M := by
  refine ⟨?_, ?_⟩
  · rw [csum_insert_prime h2 (by norm_num)]; ring
  · rw [dprod_insert_prime h2]; ring

lemma pair_eq {q : ℕ} : ({2, q} : Finset ℕ) = {q} ∪ {2} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto

lemma csum_pair {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : csum ({2, q} : Finset ℕ) = q + 2 := by
  have h2 : 2 ∉ ({q} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [pair_eq, csum_insert_prime h2 (by norm_num)]
  have h1 : csum ({q} : Finset ℕ) = 1 := by simp [csum, dprod, Nat.div_self hq.pos]
  have h3 : dprod ({q} : Finset ℕ) = q := by simp [dprod]
  rw [h1, h3]; ring

lemma dprod_pair {q : ℕ} (hq2 : q ≠ 2) : dprod ({2, q} : Finset ℕ) = 2 * q := by
  have h2 : 2 ∉ ({q} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [pair_eq, dprod_insert_prime h2]
  have h3 : dprod ({q} : Finset ℕ) = q := by simp [dprod]
  rw [h3]; ring

/-- **`prop:compositea`, the single equation.** For an odd prime `q`, `({2, q}, Q)` is a solution iff
`b = ∏Q = q + 2` and `b' = 2b − 4`. -/
theorem compositea_iff {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {Q : Finset ℕ}
    (hQ : ∀ r ∈ Q, r.Prime) :
    Sol {2, q} Q ↔ (dprod Q = q + 2 ∧ csum Q + 4 = 2 * dprod Q) := by
  have hP : ∀ p ∈ ({2, q} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact hq
  constructor
  · intro h
    obtain ⟨-, h1, h2⟩ := h.structure
    rw [csum_pair hq hq2] at h1
    rw [dprod_pair hq2] at h2
    refine ⟨h1.symm, ?_⟩
    rw [h2, ← h1]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨hP, hQ, ?_⟩
    rw [recipSum_eq _ hP, recipSum_eq _ hQ, csum_pair hq hq2, dprod_pair hq2]
    have hc : csum Q = 2 * q := by omega
    rw [hc, h1]
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
    push_cast
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos (by linarith) (by linarith)).ne']
    ring

/-- **`prop:compositea`.** `#307` with `P = {2, q}`, `q` an odd prime, holds iff some squarefree
`b = ∏Q` has `b' = 2b − 4` with `b − 2` an odd prime. -/
theorem compositea :
    (∃ q : ℕ, ∃ Q : Finset ℕ, q.Prime ∧ q ≠ 2 ∧ Sol {2, q} Q) ↔
      ∃ Q : Finset ℕ, (∀ r ∈ Q, r.Prime) ∧ csum Q + 4 = 2 * dprod Q ∧
        (dprod Q - 2).Prime ∧ dprod Q - 2 ≠ 2 := by
  constructor
  · rintro ⟨q, Q, hq, hq2, h⟩
    obtain ⟨h1, h2⟩ := (compositea_iff hq hq2 h.2.1).mp h
    refine ⟨Q, h.2.1, h2, ?_, ?_⟩
    · rw [h1, Nat.add_sub_cancel]; exact hq
    · rw [h1, Nat.add_sub_cancel]; exact hq2
  · rintro ⟨Q, hQ, h2, hp, hp2⟩
    refine ⟨dprod Q - 2, Q, hp, hp2, (compositea_iff hp hp2 hQ).mpr ⟨?_, h2⟩⟩
    have := hp.two_le
    omega

end Erdos307
