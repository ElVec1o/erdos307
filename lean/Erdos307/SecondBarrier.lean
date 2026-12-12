import Erdos307.EmptyTestSharp

/-!
# `cor:secondbarrier`: every member of a line `N' = 2N + c`, `c ≥ 0`, exceeds `10^112.94`

`second_barrier`: for a squarefree `N = ∏U` (`U` a set of primes, `N' = csum U`) on a line
`N' = 2N + c` with `c ≥ 0` (in particular a minus-layer hit, `N' - 2N = d²`), `ω(N) ≥ 59` and
`N ≥ Π₅₉ > 10^112.94` (stated as `N^50 > 10^5647`). No AM-GM is used: `N' ≥ 2N` is `σ(N) ≥ 2`
directly (`dprod_ge_P59_of_mass`). The paper's proof reaches the same constant by another route
(the slot structure and `prop:massbound`); Lean proves the statement, not that route.

Paper: Corollary `cor:secondbarrier`.
-/

namespace Erdos307

set_option exponentiation.threshold 6000 in
theorem second_barrier {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) {c : ℕ}
    (hline : csum U = 2 * dprod U + c) :
    59 ≤ U.card ∧ (P59 : ℚ) ≤ (dprod U : ℚ) ∧ (10 : ℚ) ^ 5647 < (dprod U : ℚ) ^ 50 := by
  obtain ⟨hc, hP⟩ := dprod_ge_P59_of_mass hU (by omega)
  refine ⟨hc, hP, ?_⟩
  have h1 : (10 : ℚ) ^ 5647 < (P59 : ℚ) ^ 50 := by unfold P59; norm_num
  have h2 : (P59 : ℚ) ^ 50 ≤ (dprod U : ℚ) ^ 50 :=
    pow_le_pow_left₀ (by positivity) hP 50
  linarith

end Erdos307
