import Erdos307.L61Nec

/-!
# The root search at level 61, and two identities for two tails

`lem:l61root`. Let `M` be a core (`S(M) > 2`) and `y ∉ M` a prime with `M ∪ {y}` the support of a
solution `(a, b)`, `|U| = 61`. With `m = ∏M`, `F = csum M`, `A = F + 2m`, `B = F - 2m`,
`s = a + b`, `t = |a - b|`:
* `s² = yA + m`, `t² = yB + m` (`l61root_squares`, from (Q) of `lem:l61nec`);
* `A > 4m`, `B > 0` (`l61root_pos`); `A, B` odd if `2 ∈ M` (`l61root_odd`); `A, B` coprime to `m`
  (`l61root_coprime`);
* `y < m` (`l61root_y_lt`), hence `2s < A`, so `s` is a square root of `m` modulo `A` below `A`
  and `y = (s² - m)/A` (`no_tail_of_roots`: the soundness statement a root-search certificate
  discharges).

`prop:l61cf` (a), (b): the identities for two tails `u, v` over `W` (`l61cf_a`, `l61cf_b`,
`l61cf_b_pos`). Part (c) is computer-assisted and is not here.

Paper: Lemma `lem:l61root`; Proposition `prop:l61cf` (a), (b).
-/

namespace Erdos307
open Finset

/-! ### `lem:l61root`, the algebra -/

/-- `N = m y` and `N' = F y + m` for `U = M ∪ {y}`. -/
lemma core_tail_N {M : Finset ℕ} {y : ℕ} (hy : y ∉ M) (hy0 : 0 < y) :
    dprod (M ∪ {y}) = dprod M * y ∧ csum (M ∪ {y}) = y * csum M + dprod M :=
  ⟨dprod_insert_prime hy, csum_insert_prime hy hy0⟩

/-- The two squares of the root search. -/
theorem l61root_squares {P Q M : Finset ℕ} {y : ℕ} (hs : Sol P Q) (hyp : y.Prime) (hy : y ∉ M)
    (hU : P ∪ Q = M ∪ {y}) :
    ((dprod P : ℤ) + dprod Q) ^ 2 =
        (y : ℤ) * ((csum M : ℤ) + 2 * dprod M) + dprod M ∧
      ((dprod P : ℤ) - dprod Q) ^ 2 =
        (y : ℤ) * ((csum M : ℤ) - 2 * dprod M) + dprod M := by
  obtain ⟨hplus, hminus⟩ := l61nec_Q hs
  obtain ⟨hN, hN'⟩ := core_tail_N hy hyp.pos
  rw [hU] at hplus hminus
  have hN_z : (dprod (M ∪ {y}) : ℤ) = (dprod M : ℤ) * y := by exact_mod_cast hN
  have hN'_z : (csum (M ∪ {y}) : ℤ) = (y : ℤ) * csum M + dprod M := by exact_mod_cast hN'
  rw [hN_z, hN'_z] at hplus hminus
  constructor
  · rw [← hplus]; ring
  · rw [← hminus]; ring

/-- `A > 4m`, `B > 0` when `mass M > 2`. (`F = m · mass M`, `recipSum_eq`.) -/
theorem l61root_pos {M : Finset ℕ} (hM : ∀ p ∈ M, p.Prime) (hmass : 2 < mass M) :
    2 * dprod M < csum M := by
  have hd : (0 : ℚ) < dprod M := by exact_mod_cast dprod_pos hM
  have h := recipSum_eq M hM
  unfold mass at hmass
  rw [h, lt_div_iff₀ hd] at hmass
  exact_mod_cast hmass

/-- `A` and `B` are odd when `2 ∈ M`: the term `m/2` of `F` is odd and every other term is
even (`csum_odd_of_two_mem`). -/
theorem l61root_odd {M : Finset ℕ} (hM : ∀ p ∈ M, p.Prime) (h2 : 2 ∈ M) (hmass : 2 < mass M) :
    Odd (csum M + 2 * dprod M) ∧ Odd (csum M - 2 * dprod M) := by
  have hF := csum_odd_of_two_mem hM h2
  have hle := (l61root_pos hM hmass).le
  have he : Even (2 * dprod M) := even_two_mul _
  exact ⟨hF.add_even he, Nat.Odd.sub_even hle hF he⟩

/-- `A` and `B` are coprime to `m` (`A ≡ B ≡ F (mod p)` for `p ∣ m`, and `p ∤ F` by rigidity). -/
theorem l61root_coprime {M : Finset ℕ} (hM : ∀ p ∈ M, p.Prime) (hmass : 2 < mass M) :
    Nat.Coprime (csum M + 2 * dprod M) (dprod M) ∧
      Nat.Coprime (csum M - 2 * dprod M) (dprod M) := by
  have hF := rigidity_coprime M hM
  have hle := (l61root_pos hM hmass).le
  refine ⟨(Nat.coprime_add_mul_right_left _ _ 2).mpr hF, ?_⟩
  rw [← Nat.coprime_add_mul_right_left _ _ 2, Nat.sub_add_cancel hle]
  exact hF

lemma prime_set_eq_empty {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h1 : dprod S = 1) : S = ∅ := by
  refine Finset.eq_empty_of_forall_notMem (fun p hp => ?_)
  have hd : p ∣ dprod S := Finset.dvd_prod_of_mem _ hp
  rw [h1] at hd
  exact (hS p hp).one_lt.ne' (Nat.dvd_one.mp hd)

lemma Sol.symm {P Q : Finset ℕ} (h : Sol P Q) : Sol Q P :=
  ⟨h.2.1, h.1, by rw [mul_comm]; exact h.2.2⟩

/-- `y < m`, the case `y ∈ P`. -/
lemma l61root_y_lt_aux {P Q M : Finset ℕ} {y : ℕ} (hs : Sol P Q) (hyp : y.Prime) (hy : y ∉ M)
    (hU : P ∪ Q = M ∪ {y}) (hc : (P ∪ Q).card = 61) (hyP : y ∈ P) :
    y < dprod M := by
  obtain ⟨hdisj, h1, h2⟩ := hs.structure
  have hP := hs.1
  have hQ := hs.2.1
  have hPe : ∀ p ∈ P.erase y, p.Prime := fun p hp => hP p (Finset.mem_of_mem_erase hp)
  have hPg : dprod P = y * dprod (P.erase y) := by
    unfold dprod; exact (Finset.mul_prod_erase P (fun x => x) hyP).symm
  have hMy : dprod M * y = dprod P * dprod Q := by
    rw [← dprod_insert_prime hy, ← hU]
    unfold dprod; exact Finset.prod_union hdisj
  have hm : dprod M = dprod (P.erase y) * dprod Q := by
    rw [hPg] at hMy
    have : y * dprod M = y * (dprod (P.erase y) * dprod Q) := by rw [mul_comm, hMy]; ring
    exact Nat.eq_of_mul_eq_mul_left hyp.pos this
  have hgpos := dprod_pos hPe
  have hhpos := dprod_pos hQ
  have hg2 : 2 ≤ dprod (P.erase y) := by
    by_contra hlt
    have hg1 : dprod (P.erase y) = 1 := by omega
    have hPe0 := prime_set_eq_empty hPe hg1
    have hPy : P = {y} := by
      rw [← Finset.insert_erase hyP, hPe0]; rfl
    have hcP : csum P = 1 := by
      rw [hPy]; simp [csum, dprod, Nat.div_self hyp.pos]
    have hQ0 := prime_set_eq_empty hQ (by rw [← h1, hcP])
    have heq := hs.2.2
    rw [hQ0] at heq
    simp at heq
  -- `y g = csum Q = h · mass Q < 2.01 h`
  have hmassQ : mass Q < 2.01 := by
    have hsub : mass Q ≤ mass (P ∪ Q) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun p _ _ => by positivity)
    have hT := recipSum_le_first_primes hs.primes
    rw [hc] at hT
    have := T61_lt
    unfold mass at hsub ⊢
    linarith
  have hcQ : (csum Q : ℚ) = (dprod Q : ℚ) * mass Q := by
    have hd : (dprod Q : ℚ) ≠ 0 := by exact_mod_cast hhpos.ne'
    unfold mass; rw [recipSum_eq Q hQ]; field_simp
  have hyg : (y : ℚ) * dprod (P.erase y) = (dprod Q : ℚ) * mass Q := by
    rw [← hcQ, h2, hPg]; push_cast; ring
  have hhQ : (0 : ℚ) < dprod Q := by exact_mod_cast hhpos
  have hgQ : (2 : ℚ) ≤ dprod (P.erase y) := by exact_mod_cast hg2
  have hy0 : (0 : ℚ) ≤ y := by positivity
  have e1 : (y : ℚ) * dprod (P.erase y) < 2.01 * dprod Q := by
    rw [hyg]; nlinarith
  have e2 : (y : ℚ) * dprod (P.erase y) * dprod (P.erase y) <
      2.01 * dprod Q * dprod (P.erase y) := mul_lt_mul_of_pos_right e1 (by linarith)
  have e3 : (y : ℚ) * 4 ≤ y * dprod (P.erase y) * dprod (P.erase y) := by nlinarith
  have : (y : ℚ) < dprod (P.erase y) * dprod Q := by nlinarith
  rw [hm]; exact_mod_cast this

/-- `y < m` at `|U| = 61`. Paper: with `a = g y`, `b = h`, `g h = m`, `g ≥ 2`,
`y = m σ(h) / g² < m` because `σ(h) < S(U) ≤ T_61 < 2.01` (`T61_lt`) and `g² ≥ 4`. -/
theorem l61root_y_lt {P Q M : Finset ℕ} {y : ℕ} (hs : Sol P Q) (hyp : y.Prime) (hy : y ∉ M)
    (hU : P ∪ Q = M ∪ {y}) (hc : (P ∪ Q).card = 61) :
    y < dprod M := by
  have hyU : y ∈ P ∪ Q := by rw [hU]; exact Finset.mem_union_right _ (Finset.mem_singleton_self y)
  rcases Finset.mem_union.mp hyU with hyP | hyQ
  · exact l61root_y_lt_aux hs hyp hy hU hc hyP
  · exact l61root_y_lt_aux hs.symm hyp hy (by rw [Finset.union_comm]; exact hU)
      (by rw [Finset.union_comm]; exact hc) hyQ

/-! ### Certificate soundness for the root search -/

/-- If every residue `r < A` with `r² ≡ m (mod A)` and `2r < A + 2` gives an `x = (r² - m)/A`
for which `x B + m` is not a square, then the core admits no tail. This is the statement a
root-search certificate must discharge; completeness of a list of roots is a separate matter. -/
theorem no_tail_of_roots {P Q M : Finset ℕ} {y : ℕ} (hs : Sol P Q) (hyp : y.Prime) (hy : y ∉ M)
    (hU : P ∪ Q = M ∪ {y}) (hc : (P ∪ Q).card = 61) (hmass : 2 < mass M)
    (hroots : ∀ r : ℕ, r < csum M + 2 * dprod M →
        (r ^ 2) % (csum M + 2 * dprod M) = dprod M % (csum M + 2 * dprod M) →
        2 * r < csum M + 2 * dprod M + 2 →
        ¬ IsSquare (((r ^ 2 - dprod M) / (csum M + 2 * dprod M)) * (csum M - 2 * dprod M)
          + dprod M)) :
    False := by
  have hM : ∀ p ∈ M, p.Prime := fun p hp =>
    hs.primes p (by rw [hU]; exact Finset.mem_union_left _ hp)
  have hpos := l61root_pos hM hmass
  have hylt := l61root_y_lt hs hyp hy hU hc
  obtain ⟨hsq, htq⟩ := l61root_squares hs hyp hy hU
  set A := csum M + 2 * dprod M with hA
  set m := dprod M with hmdef
  set s := dprod P + dprod Q with hsdef
  have hsN : s ^ 2 = m + y * A := by
    have : ((s ^ 2 : ℕ) : ℤ) = ((m + y * A : ℕ) : ℤ) := by
      rw [hsdef, hA]; push_cast; rw [hsq]; ring
    exact_mod_cast this
  have htN : IsSquare (y * (csum M - 2 * m) + m) := by
    refine ⟨Int.natAbs ((dprod P : ℤ) - dprod Q), ?_⟩
    have : ((y * (csum M - 2 * m) + m : ℕ) : ℤ) =
        ((Int.natAbs ((dprod P : ℤ) - dprod Q) * Int.natAbs ((dprod P : ℤ) - dprod Q) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpos.le, Nat.cast_mul, Nat.cast_mul,
        Int.natCast_natAbs, ← sq, sq_abs, htq]
      push_cast; ring
    exact_mod_cast this
  have hA4 : 4 * m < A := by omega
  have hm1 : y + 1 ≤ m := hylt
  have k1 : (y + 1) * A ≤ m * A := Nat.mul_le_mul_right A hm1
  have k2 : 4 * m * A ≤ A * A := Nat.mul_le_mul_right A hA4.le
  have h4 : (2 * s) ^ 2 < A ^ 2 := by nlinarith
  have h2s : 2 * s < A := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h4
  have hApos : 0 < A := by omega
  have hdiv : (s ^ 2 - m) / A = y := by
    rw [hsN, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hApos]
  apply hroots s (by omega) (by rw [hsN, Nat.add_mul_mod_self_right]) (by omega)
  rw [hdiv]; exact htN

/-! ### `prop:l61cf` (a): three identities, two tails `u, v` over a 59-set `W` -/

/-- (a) With `s² = A u v + W (u+v)` (the plus square for `N = W u v`):
`s² + A u² = (u+v)(A u + W)` and `(A u + W)(A v + W) = A s² + W²`; likewise for `t, B`. -/
theorem l61cf_a {A W u v s : ℤ} (hs : s ^ 2 = A * u * v + W * (u + v)) :
    s ^ 2 + A * u ^ 2 = (u + v) * (A * u + W) ∧
      (A * u + W) * (A * v + W) = A * s ^ 2 + W ^ 2 := by
  constructor
  · rw [hs]; ring
  · rw [hs]; ring

/-! ### `prop:l61cf` (b): two tails on opposite sides are forced -/

/-- (b) `a = g u`, `b = h v`, `g h = W`. The cycle equations `a' = b`, `b' = a` read
`g' u + g = h v` and `h' v + h = g u`. With `D = g h - g' h'`:
`D u = h² + g h'`, `D v = g² + g' h`, and `(u+v) D = g² + h² + g h' + g' h`
(which is `(g+h)² + B = (g-h)² + A` once `F = g h' + g' h`, `A = F + 2W`, `B = F - 2W`). -/
theorem l61cf_b {g h g' h' u v : ℤ}
    (e1 : g' * u + g = h * v) (e2 : h' * v + h = g * u) :
    (g * h - g' * h') * u = h ^ 2 + g * h' ∧
      (g * h - g' * h') * v = g ^ 2 + g' * h ∧
      (u + v) * (g * h - g' * h') = g ^ 2 + h ^ 2 + g * h' + g' * h := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-h') * e1 + (-h) * e2
  · linear_combination (-g) * e1 + (-g') * e2
  · linear_combination (-h' - g) * e1 + (-h - g') * e2

/-- `D > 0` in (b), from `u > 0` and `h² + g h' > 0`. -/
theorem l61cf_b_pos {g h g' h' u v : ℤ} (hu : 0 < u) (hh : 0 < h) (hg : 0 < g) (hh' : 0 ≤ h')
    (e1 : g' * u + g = h * v) (e2 : h' * v + h = g * u) :
    0 < g * h - g' * h' := by
  have := (l61cf_b e1 e2).1
  have hpos : 0 < h ^ 2 + g * h' := by positivity
  rw [← this] at hpos
  exact pos_of_mul_pos_left hpos hu.le

end Erdos307
