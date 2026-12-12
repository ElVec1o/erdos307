import Erdos307.CoLadder
import Erdos307.BarrierSharp

/-!
# The co-ladder against the two-cycle barrier (`prop:coladder` (i), the comparison)

`CoLadder.lean` proves `prop:coladder` except the size comparison of (i). Here:

* `coladder_ab` : on the co-ladder (`a < b` coprime squarefree, `a' = b + ak`, `b' = a + bk`),
  `ω(ab) ≥ 59` and `ab ≥ Π₅₉ > 7.9·10¹¹²`.
* `coladder_compare` : for `k ≥ 1` the smaller member has `a ≥ Π₅₉`, and `Π₅₉` exceeds the two-cycle
  bound on the smaller member by a factor above `4·10⁵⁶`, both against the printed constant
  (`Π₅₉ > 4·10⁵⁶ · 2.09·10⁵⁶`) and against the exact constant of `thm:barrier`
  (`Π₅₉² > (4·10⁵⁶)² · Π₅₉/T₅₉`, `BarrierSharp.C59s`, the bound `(∏P)² ≥ Π₅₉/T₅₉` of
  `erdos307_barrier_sharp`).

Paper: Proposition `prop:coladder`.
-/

namespace Erdos307

theorem coladder_ab {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hd : Disjoint P Q) (hlt : dprod P < dprod Q) {k : ℤ}
    (h1 : (csum P : ℤ) = dprod Q + dprod P * k) (h2 : (csum Q : ℤ) = dprod P + dprod Q * k) :
    59 ≤ (P ∪ Q).card ∧ P59 ≤ dprod P * dprod Q ∧ 79 * 10 ^ 111 < dprod P * dprod Q := by
  have hc := coladder_card hP hQ hd hlt h1 h2
  have hle := P59_le_of_card (primes_union hP hQ) hc
  have hR : dprod (P ∪ Q) = dprod P * dprod Q := by unfold dprod; rw [Finset.prod_union hd]
  rw [hR] at hle
  refine ⟨hc, hle, lt_of_lt_of_le ?_ hle⟩
  unfold P59; norm_num

theorem coladder_compare {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {b k : ℤ}
    (hlt : (dprod P : ℤ) < b) (hk : 1 ≤ k) (h1 : (csum P : ℤ) = b + dprod P * k) :
    P59 ≤ dprod P ∧ (4 * 10 ^ 56 : ℚ) * (209 * 10 ^ 54) < (P59 : ℚ) ∧
      (4 * 10 ^ 56 : ℚ) ^ 2 * C59s < (P59 : ℚ) ^ 2 := by
  obtain ⟨-, hle, -⟩ := coladder_k_pos hP hlt hk h1
  refine ⟨hle, by unfold P59; norm_num, by unfold C59s P59 N59; norm_num⟩

end Erdos307
