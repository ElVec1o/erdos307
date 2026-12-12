import Erdos307.Frame
import Erdos307.Capstone
import Erdos307.RhoBarrier
import Erdos307.Extremal
import Erdos307.Numeral

/-!
# Mass-defect bound on the second prime

`prop:massbound`. Let `M` be squarefree with `ω(M) ≥ 3` on the line `M' = eM + c`, `p = P⁺(M)`,
`m = M/p`, `P = P⁺(m)`, `n = m/P`. If `σ(m) < e` then

  `P (e − σ(n)) < 2 − c/m`, equivalently `P² (e n − n') < 2 P n − c`.

* `massbound_core`: the integer form, from `M = p·P·n`, `M' = p(P n' + n) + P n` (Leibniz twice)
  and `P < p`; only `0 < P`, `0 < n` are used (so `ω(M) ≥ 3` is not needed for the inequality).
* `massbound`: the same for `M = ∏(N ∪ {P} ∪ {p})` with `N` a set of primes, `P ∉ N`,
  `p ∉ N ∪ {P}`, `P < p`, in both the integer form and the rational form
  `P (e − n'/n) < 2 − c/(P n)`.
* `massbound_auto`, `massbound_auto_primorial`: for `e = 2` the hypothesis `σ(m) < 2` is automatic
  when `ω(M) ≤ 59`, in particular when `M < Π₅₉` (then `ω(M) ≤ 58`): a mass `≥ 2` needs `59` primes
  (`card_ge_59_of_recipSum_ge_two`).

* `massbound_two_reading`: the near-critical reading at `e = 2`, exactly:
  `P < 2/(2 − σ(n)) − c/(m(2 − σ(n)))` (the paper's `O(|c|/n)` is the second term).

Not formalised: the numerical verification on `M ≤ 2·10⁶` (`code/slot_massbound.rs`).
The hypothesis "`p = P⁺(M)`, `P = P⁺(m)`" is used only through `P < p`, which is how it is stated.

Paper: Proposition `prop:massbound`.
-/

namespace Erdos307
open Finset

/-- **`prop:massbound`, integer core.** With `m = P n`, `m' = P n' + n`, `M = p m`, `M' = p m' + m`,
`M' = e M + c`, `m' < e m` and `P < p`: `P² (e n − n') < 2 P n − c`. -/
theorem massbound_core {p P n nd e c : ℤ} (hP : 0 < P) (hPp : P < p)
    (hline : p * (P * nd + n) + P * n = e * (p * (P * n)) + c)
    (hsig : P * nd + n < e * (P * n)) :
    P ^ 2 * (e * n - nd) < 2 * P * n - c := by
  have hD : 0 < e * (P * n) - (P * nd + n) := by linarith
  have h1 : p * (e * (P * n) - (P * nd + n)) = P * n - c := by linarith
  have h2 : P * (e * (P * n) - (P * nd + n)) < p * (e * (P * n) - (P * nd + n)) :=
    mul_lt_mul_of_pos_right hPp hD
  nlinarith

/-- **`prop:massbound`.** For prime sets: `n = ∏N`, `m = nP`, `M = mp` with `P ∉ N`,
`p ∉ N ∪ {P}`, `P < p`. If `M' = eM + c` and `m' < e m` then `P²(e n − n') < 2Pn − c` and
`P (e − σ(n)) < 2 − c/m`. -/
theorem massbound {N : Finset ℕ} {P p : ℕ} (hP : P.Prime) (hp : p.Prime) (hPN : P ∉ N)
    (hpN : p ∉ N ∪ {P}) (hPp : P < p) (hN : ∀ q ∈ N, q.Prime) {e c : ℤ}
    (hline : (csum (N ∪ {P} ∪ {p}) : ℤ) = e * dprod (N ∪ {P} ∪ {p}) + c)
    (hsig : (csum (N ∪ {P}) : ℤ) < e * dprod (N ∪ {P})) :
    (P : ℤ) ^ 2 * (e * dprod N - csum N) < 2 * P * dprod N - c ∧
      (P : ℚ) * (e - (csum N : ℚ) / dprod N) < 2 - c / ((P : ℚ) * dprod N) := by
  have hc1 := csum_insert_prime hpN hp.pos
  have hd1 := dprod_insert_prime hpN
  have hc2 := csum_insert_prime hPN hP.pos
  have hd2 := dprod_insert_prime hPN
  have hz : (csum (N ∪ {P} ∪ {p}) : ℤ) = p * ((P : ℤ) * csum N + dprod N) + P * dprod N := by
    rw [hc1, hc2, hd2]; push_cast; ring
  have hzd : (dprod (N ∪ {P} ∪ {p}) : ℤ) = p * (P * dprod N) := by
    rw [hd1, hd2]; push_cast; ring
  have hm : (csum (N ∪ {P}) : ℤ) = P * csum N + dprod N := by rw [hc2]; push_cast; ring
  have hmd : (dprod (N ∪ {P}) : ℤ) = P * dprod N := by rw [hd2]; push_cast; ring
  rw [hz, hzd] at hline
  rw [hm, hmd] at hsig
  have hint := massbound_core (by exact_mod_cast hP.pos) (by exact_mod_cast hPp) hline hsig
  refine ⟨hint, ?_⟩
  have hn : (0 : ℚ) < dprod N := by exact_mod_cast dprod_pos hN
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP.pos
  have hq : ((P : ℚ) ^ 2 * (e * dprod N - csum N) < 2 * P * dprod N - c) := by exact_mod_cast hint
  have hPn : (0 : ℚ) < P * dprod N := mul_pos hPq hn
  have hn0 : (dprod N : ℚ) ≠ 0 := hn.ne'
  have hP0 : (P : ℚ) ≠ 0 := hPq.ne'
  have e1 : (P : ℚ) * (e - (csum N : ℚ) / dprod N) =
      ((P : ℚ) ^ 2 * (e * dprod N - csum N)) / ((P : ℚ) * dprod N) := by
    field_simp
  have e2 : (2 : ℚ) - c / ((P : ℚ) * dprod N) = (2 * P * dprod N - c) / ((P : ℚ) * dprod N) := by
    field_simp
  rw [e1, e2]
  exact div_lt_div_of_pos_right hq hPn

/-- **`prop:massbound`, the hypothesis at `e = 2`.** If `ω(M) ≤ 59` then `σ(m) < 2` for `m = M/p`:
a set of at most `58` primes has reciprocal sum below `2`. -/
theorem massbound_auto {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) (hcard : T.card ≤ 58) :
    csum T < 2 * dprod T := by
  by_contra h
  push Not at h
  have h2 : (2 : ℚ) ≤ ∑ q ∈ T, (q : ℚ)⁻¹ := by
    rw [recipSum_eq T hT, le_div_iff₀ (by exact_mod_cast dprod_pos hT)]
    exact_mod_cast h
  have := card_ge_59_of_recipSum_ge_two hT h2
  omega

/-- Below `Π₅₉` a squarefree number has at most `58` prime factors. -/
theorem card_le_58_of_lt_P59 {U : Finset ℕ} (hU : ∀ q ∈ U, q.Prime) (h : dprod U < P59) :
    U.card ≤ 58 := by
  by_contra hc
  push Not at hc
  have h1 := prod_first_primes_le hU
  have h2 : ∏ i ∈ Finset.range 59, Nat.nth Nat.Prime i ≤
      ∏ i ∈ Finset.range U.card, Nat.nth Nat.Prime i :=
    Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => (Nat.prime_nth_prime i).one_lt.le)
  rw [prod_first59_nat] at h2
  have : P59 ≤ dprod U := by unfold dprod; omega
  omega

/-- **`prop:massbound`, "automatic below `Π₅₉`".** If `M = ∏(T ∪ {p}) < Π₅₉` (with `p ∉ T`) then
`σ(m) < 2` for `m = ∏T`. -/
theorem massbound_auto_primorial {T : Finset ℕ} {p : ℕ} (hT : ∀ q ∈ T, q.Prime) (hp : p.Prime)
    (hpT : p ∉ T) (hM : dprod (T ∪ {p}) < P59) : csum T < 2 * dprod T := by
  have hU : ∀ q ∈ T ∪ {p}, q.Prime := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact hT q h
    · rw [Finset.mem_singleton.mp h]; exact hp
  have h1 := card_le_58_of_lt_P59 hU hM
  have h2 : (T ∪ {p}).card = T.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hpT),
      Finset.card_singleton]
  exact massbound_auto hT (by omega)

/-- **`prop:massbound`, the near-critical reading, exactly.** At `e = 2`, with `σ(n) < 2` (which follows
from `σ(m) < 2`): `P < 2/(2 − σ(n)) − c/(m (2 − σ(n)))`, `m = P n`. The paper's `O(|c|/n)` is the
second term. -/
theorem massbound_two_reading {P s c m : ℚ} (hs : s < 2)
    (h : P * (2 - s) < 2 - c / m) : P < 2 / (2 - s) - c / (m * (2 - s)) := by
  have h2 : 0 < 2 - s := by linarith
  have e : 2 / (2 - s) - c / (m * (2 - s)) = (2 - c / m) / (2 - s) := by rw [sub_div, div_div]
  rw [e, lt_div_iff₀ h2]
  exact h

end Erdos307
