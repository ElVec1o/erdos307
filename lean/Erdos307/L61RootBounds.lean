import Erdos307.L61Root

/-!
# The remaining clauses of `lem:l61root`, and `prop:l61cf` (a) from a solution

* `lem:l61root`: `0 < 2s < A + 2` (`l61root_s_bound`) and `t² ≤ B m + m`, i.e. `t ≤ √(Bm + m)`
  (`l61root_t_bound`), for `U = M ∪ {y}`, `|U| = 61`, `S(M) > 2`. Together with `L61Root.lean`
  (squares, positivity, parity, coprimality, `y < m`, `no_tail_of_roots`) this is the whole lemma.
* `prop:l61cf` (a) as stated in the paper: for `U = W ∪ {u, v}` the hypothesis
  `s² = A u v + W (u + v)` of `l61cf_a` (and its `t, B` twin) holds for a solution
  (`l61cf_squares`), and the three identities follow (`l61cf_a_of_sol`).

Paper: Lemma `lem:l61root`; Proposition `prop:l61cf` (a).
-/

namespace Erdos307

open Finset

/-- `2s < A + 2` (in fact `2s < A`) and `s > 0`. -/
theorem l61root_s_bound {P Q M : Finset ℕ} {y : ℕ} (hs : Sol P Q) (hyp : y.Prime) (hy : y ∉ M)
    (hU : P ∪ Q = M ∪ {y}) (hc : (P ∪ Q).card = 61) (hmass : 2 < mass M) :
    2 * (dprod P + dprod Q) < csum M + 2 * dprod M := by
  have hM : ∀ p ∈ M, p.Prime := fun p hp =>
    hs.primes p (by rw [hU]; exact Finset.mem_union_left _ hp)
  have hpos := l61root_pos hM hmass
  have hylt := l61root_y_lt hs hyp hy hU hc
  obtain ⟨hsq, -⟩ := l61root_squares hs hyp hy hU
  set A := csum M + 2 * dprod M with hA
  set m := dprod M with hmdef
  set s := dprod P + dprod Q with hsdef
  have hsN : s ^ 2 = m + y * A := by
    have : ((s ^ 2 : ℕ) : ℤ) = ((m + y * A : ℕ) : ℤ) := by
      rw [hsdef, hA]; push_cast; rw [hsq]; ring
    exact_mod_cast this
  have hA4 : 4 * m < A := by omega
  have hm1 : y + 1 ≤ m := hylt
  have k1 : (y + 1) * A ≤ m * A := Nat.mul_le_mul_right A hm1
  have k2 : 4 * m * A ≤ A * A := Nat.mul_le_mul_right A hA4.le
  have h4 : (2 * s) ^ 2 < A ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h4

/-- `t² ≤ B m + m`, i.e. `0 ≤ t ≤ √(Bm + m)`. -/
theorem l61root_t_bound {P Q M : Finset ℕ} {y : ℕ} (hs : Sol P Q) (hyp : y.Prime) (hy : y ∉ M)
    (hU : P ∪ Q = M ∪ {y}) (hc : (P ∪ Q).card = 61) (hmass : 2 < mass M) :
    ((dprod P : ℤ) - dprod Q) ^ 2 ≤
      ((csum M : ℤ) - 2 * dprod M) * dprod M + dprod M := by
  have hM : ∀ p ∈ M, p.Prime := fun p hp =>
    hs.primes p (by rw [hU]; exact Finset.mem_union_left _ hp)
  have hpos := l61root_pos hM hmass
  have hylt := l61root_y_lt hs hyp hy hU hc
  obtain ⟨-, htq⟩ := l61root_squares hs hyp hy hU
  rw [htq]
  have hB : (0 : ℤ) ≤ (csum M : ℤ) - 2 * dprod M := by
    have : (2 * dprod M : ℤ) < csum M := by exact_mod_cast hpos
    linarith
  have hy' : (y : ℤ) ≤ dprod M := by exact_mod_cast hylt.le
  nlinarith

/-- The plus and minus squares for `U = W ∪ {u, v}`:
`s² = A u v + W (u + v)`, `t² = B u v + W (u + v)`. -/
theorem l61cf_squares {P Q W : Finset ℕ} {u v : ℕ} (hs : Sol P Q) (hu : u.Prime) (hv : v.Prime)
    (huW : u ∉ W) (hvW : v ∉ W ∪ {u}) (hU : P ∪ Q = (W ∪ {u}) ∪ {v}) :
    ((dprod P : ℤ) + dprod Q) ^ 2 =
        ((csum W : ℤ) + 2 * dprod W) * u * v + dprod W * (u + v) ∧
      ((dprod P : ℤ) - dprod Q) ^ 2 =
        ((csum W : ℤ) - 2 * dprod W) * u * v + dprod W * (u + v) := by
  obtain ⟨h1, h2⟩ := l61root_squares hs hv hvW hU
  obtain ⟨hN, hN'⟩ := core_tail_N huW hu.pos
  have hN_z : (dprod (W ∪ {u}) : ℤ) = (dprod W : ℤ) * u := by exact_mod_cast hN
  have hN'_z : (csum (W ∪ {u}) : ℤ) = (u : ℤ) * csum W + dprod W := by exact_mod_cast hN'
  rw [hN_z, hN'_z] at h1 h2
  constructor
  · rw [h1]; ring
  · rw [h2]; ring

/-- **`prop:l61cf` (a)** for a solution with `U = W ∪ {u, v}`:
`s² + A u² = (u+v)(A u + W)`, `t² + B u² = (u+v)(B u + W)`, `(A u + W)(A v + W) = A s² + W²`. -/
theorem l61cf_a_of_sol {P Q W : Finset ℕ} {u v : ℕ} (hs : Sol P Q) (hu : u.Prime) (hv : v.Prime)
    (huW : u ∉ W) (hvW : v ∉ W ∪ {u}) (hU : P ∪ Q = (W ∪ {u}) ∪ {v}) :
    let A : ℤ := (csum W : ℤ) + 2 * dprod W
    let B : ℤ := (csum W : ℤ) - 2 * dprod W
    let s : ℤ := (dprod P : ℤ) + dprod Q
    let t : ℤ := (dprod P : ℤ) - dprod Q
    s ^ 2 + A * u ^ 2 = (u + v) * (A * u + dprod W) ∧
      t ^ 2 + B * u ^ 2 = (u + v) * (B * u + dprod W) ∧
      (A * u + dprod W) * (A * v + dprod W) = A * s ^ 2 + (dprod W : ℤ) ^ 2 := by
  intro A B s t
  obtain ⟨h1, h2⟩ := l61cf_squares hs hu hv huW hvW hU
  obtain ⟨a1, a2⟩ := l61cf_a (A := A) (W := dprod W) (u := u) (v := v) (s := s) h1
  obtain ⟨b1, -⟩ := l61cf_a (A := B) (W := dprod W) (u := u) (v := v) (s := t) h2
  exact ⟨a1, b1, a2⟩

end Erdos307
