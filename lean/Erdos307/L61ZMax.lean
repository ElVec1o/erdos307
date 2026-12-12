import Erdos307.L61Eight
import Erdos307.L61SideLemmas
import Erdos307.L61PrimesRun

/-!
# Level 61, sides of k primes, case (I): an explicit upper bound for `z`

Setting: `(P, Q)` a solution with `|U| = 61`, every prime `≤ 167` in `U` (`cor:l61n167`, a hypothesis),
`z ∈ P` with `z > 3000`, `A = P ∖ {z}`, `F = A ∩ (167, ∞)`, `Q₀ = Q ∩ [0, 167]`.

* `l61_caseI_core`: with `E ⊆ Q` the primes of `U ∖ {z}` above `3000` (none, or one `u`) and
  `Y = (U ∖ {z} ∖ E) ∩ (167, ∞)`: `z·N(A)·D(F) < D(Q₀)·D(E)·D(Y)` (from `N(P) = D(Q)`), `|Y| + |E| = 21`,
  and `S(U) = S(S₁₆₇) + S(Y) + S(E) + 1/z > 2` (`lem:l61nec` (M)).
* `dprod_le_swap` (a Lagrangian bound with multiplier `λ = 1000`): for `h(p) = log p + λ/p`, which decreases
  below `λ` and increases above it (`h_dec`, `h_inc`), a set `Y` of primes in `(167, 3000]` has
  `Σ_Y h ≤ Σ_T h`, `T` the `|Y|` smallest primes above `167`; so `D(Y) ≤ D(T)·exp(λ(S(T) − S(Y)))`.
* `l61_zmax_noU` (no prime of `U ∖ {z}` above `3000`): `z·N(A)·D(F) < D(Q₀)·D(T₂₁)·404`
  (`exp(1000·(T₆₀ − 2 + 10⁻⁷)) ≤ e⁶ < 404`); `l61_zmax_uQ` (one, `u ∈ Q`, `u ≤ 2³⁰`):
  `z·N(A)·D(F) < D(Q₀)·D(T₂₀)·2³⁰·21` (`e³ < 21`).

These replace, for the kernel checks, the Lagrangian bounds of the paper (`dmax.gp`, floating point):
the constants are weaker but proved. With them, case (I) excludes `A` as soon as a certificate `z₀`
(the residue of `z` modulo `M = ∏_{q ∈ Q₀} q²`) satisfies `z₀ < M` and the two bounds are `≤ z₀·N(A)·D(F)`
(`L61Five.lean`).

Paper: Proposition `prop:l61sides`, case (I) (the bound `z_max(A)` of the residue test; the paper uses a
sharper, floating-point Lagrangian bound). Adds no label.
-/

namespace Erdos307
open Finset

/-! ### The primes up to 3000 (checks in `L61PrimesRun.lean`) -/

theorem prime_mem_plist3000 {n : ℕ} (hn : n ≤ 3000) (hp : n.Prime) : n ∈ P3000.plist3000 := by
  have h := P3000.plistCheck_true
  unfold P3000.plistCheck at h
  rw [List.all_eq_true] at h
  have h' := h n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h'
  rcases h' with (h2 | hc) | hm
  · exact absurd hp.two_le (by omega)
  · exfalso
    unfold P3000.hasSmallDiv55 at hc
    rw [List.any_eq_true] at hc
    obtain ⟨d, -, hdd⟩ := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdd
    obtain ⟨⟨h2d, hdn⟩, hmod⟩ := hdd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact hm

/-- The 39 primes up to 167. -/
def S167 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167}

/-- The 21 primes in `(167, 281]`. -/
def T21s : Finset ℕ := {173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281}

/-- The 20 primes in `(167, 277]`. -/
def T20s : Finset ℕ := {173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277}

lemma S167_card : S167.card = 39 := by decide
lemma T21s_card : T21s.card = 21 := by decide
lemma T20s_card : T20s.card = 20 := by decide

lemma S167l_sub : ∀ x ∈ P3000.S167l, x ∈ S167 := by decide
lemma T21l_sub : ∀ x ∈ P3000.T21l, x ∈ T21s := by decide
lemma T20l_sub : ∀ x ∈ P3000.T20l, x ∈ T20s := by decide

lemma plist_small : ∀ x ∈ P3000.plist3000, x ≤ 167 → x ∈ S167 := by
  intro x hx h
  have hc := P3000.smallCheck_true
  unfold P3000.smallCheck at hc
  rw [List.all_eq_true] at hc
  have := hc x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem] at this
  rcases this with h1 | h1
  · exact absurd h h1
  · exact S167l_sub x h1

lemma plist_T21 : ∀ x ∈ P3000.plist3000, 167 < x → x ∉ T21s → 281 < x := by
  intro x hx h1 h2
  have hc := P3000.t21Check_true
  unfold P3000.t21Check at hc
  rw [List.all_eq_true] at hc
  have := hc x hx
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  rcases this with (h3 | h3) | h3
  · omega
  · exact absurd (T21l_sub x h3) h2
  · exact h3

lemma plist_T20 : ∀ x ∈ P3000.plist3000, 167 < x → x ∉ T20s → 277 < x := by
  intro x hx h1 h2
  have hc := P3000.t20Check_true
  unfold P3000.t20Check at hc
  rw [List.all_eq_true] at hc
  have := hc x hx
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  rcases this with (h3 | h3) | h3
  · omega
  · exact absurd (T20l_sub x h3) h2
  · exact h3

lemma mem_S167 {p : ℕ} (hp : p.Prime) (h : p ≤ 167) : p ∈ S167 :=
  plist_small p (prime_mem_plist3000 (by omega) hp) h

lemma S167_le : ∀ p ∈ S167, p ≤ 167 := by decide
lemma T21s_le : ∀ p ∈ T21s, p ≤ 281 := by decide
lemma T20s_le : ∀ p ∈ T20s, p ≤ 277 := by decide

lemma S167_prime : ∀ p ∈ S167, p.Prime := by
  intro p hp
  unfold S167 at hp
  fin_cases hp <;> norm_num

lemma T21s_prime : ∀ p ∈ T21s, p.Prime := by
  intro p hp
  unfold T21s at hp
  fin_cases hp <;> norm_num

lemma T20s_sub : T20s ⊆ T21s := by decide

lemma S167_T21s_disj : Disjoint S167 T21s := by decide
lemma S167_T20s_disj : Disjoint S167 T20s := by decide

/-- `S(S₁₆₇) + S(T₂₁) ≤ T₆₀` (the first 60 primes). -/
lemma mass_S167_T21s : mass S167 + mass T21s ≤ T60 := by
  have hpr : ∀ p ∈ S167 ∪ T21s, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact S167_prime p h
    · exact T21s_prime p h
  have hc : (S167 ∪ T21s).card = 60 := by
    rw [Finset.card_union_of_disjoint S167_T21s_disj, S167_card, T21s_card]
  have := mass_le_T60 hpr hc
  unfold mass at this ⊢
  rwa [Finset.sum_union S167_T21s_disj] at this

/-- `S(S₁₆₇) + S(T₂₀) ≤ T₅₉` (the first 59 primes). -/
lemma mass_S167_T20s : mass S167 + mass T20s ≤ (N59 : ℚ) / (P59 : ℚ) := by
  have hpr : ∀ p ∈ S167 ∪ T20s, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact S167_prime p h
    · exact T21s_prime p (T20s_sub h)
  have hc : (S167 ∪ T20s).card = 59 := by
    rw [Finset.card_union_of_disjoint S167_T20s_disj, S167_card, T20s_card]
  have h1 := recipSum_le_first_primes hpr
  rw [hc, sum_first59] at h1
  unfold mass
  rwa [Finset.sum_union S167_T20s_disj] at h1

/-! ### The function `h(p) = log p + λ/p` -/

lemma h_dec {a p l : ℝ} (ha : 0 < a) (hap : a ≤ p) (hpl : p ≤ l) :
    Real.log p + l / p ≤ Real.log a + l / a := by
  have hp : 0 < p := lt_of_lt_of_le ha hap
  have h1 : Real.log p - Real.log a ≤ (p - a) / a := by
    rw [← Real.log_div hp.ne' ha.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hp ha)
    have e : p / a - 1 = (p - a) / a := by field_simp
    linarith
  have h2 : (p - a) / a ≤ l / a - l / p := by
    rw [div_sub_div _ _ ha.ne' hp.ne', div_le_div_iff₀ ha (mul_pos ha hp)]
    nlinarith [mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hap)) (sub_nonneg.mpr hpl)]
  linarith

lemma h_inc {p b l : ℝ} (hp : 0 < p) (hlp : l ≤ p) (hpb : p ≤ b) :
    Real.log p + l / p ≤ Real.log b + l / b := by
  have hb : 0 < b := lt_of_lt_of_le hp hpb
  have h1 : (b - p) / b ≤ Real.log b - Real.log p := by
    rw [← Real.log_div hb.ne' hp.ne']
    have := Real.one_sub_inv_le_log_of_pos (div_pos hb hp)
    have e : 1 - (b / p)⁻¹ = (b - p) / b := by field_simp
    linarith
  have h2 : l / p - l / b ≤ (b - p) / b := by
    rw [div_sub_div _ _ hp.ne' hb.ne', div_le_div_iff₀ (mul_pos hp hb) hb]
    nlinarith [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hpb)) (sub_nonneg.mpr hlp)]
  linarith

/-- Exchange: equal cardinalities, `f ≤ c` on `Y ∖ T`, `f ≥ c` on `T ∖ Y`. -/
lemma sum_le_of_swap {Y T : Finset ℕ} (f : ℕ → ℝ) (c : ℝ) (hc : Y.card = T.card)
    (hY : ∀ y ∈ Y \ T, f y ≤ c) (hT : ∀ t ∈ T \ Y, c ≤ f t) :
    ∑ y ∈ Y, f y ≤ ∑ t ∈ T, f t := by
  have e1 := Finset.sum_inter_add_sum_diff Y T f
  have e2 := Finset.sum_inter_add_sum_diff T Y f
  rw [Finset.inter_comm] at e2
  have k1 := Finset.card_sdiff_add_card_inter Y T
  have k2 := Finset.card_sdiff_add_card_inter T Y
  rw [Finset.inter_comm] at k2
  have hcard : (Y \ T).card = (T \ Y).card := by omega
  have s1 := Finset.sum_le_card_nsmul (Y \ T) f c hY
  have s2 := Finset.card_nsmul_le_sum (T \ Y) f c hT
  rw [nsmul_eq_mul] at s1 s2
  rw [hcard] at s1
  linarith

/-- `log(3000/281) ≤ 3 ≤ 1000(1/281 − 1/3000)`, i.e. `h(3000) ≤ h(t)` for `t = 281` and `t = 277`. -/
lemma h3000_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 281) (ht1 : 277 ≤ t) :
    Real.log 3000 + 1000 / 3000 ≤ Real.log t + 1000 / t := by
  have he : (20 : ℝ) < Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have : (20 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by
      apply pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith
  have hl : Real.log (3000 / t) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : 3000 / t ≤ 20 := by
      rw [div_le_iff₀ ht]; nlinarith
    linarith
  rw [Real.log_div (by norm_num) ht.ne'] at hl
  have : 3 + 1000 / 3000 ≤ 1000 / t := by
    rw [le_div_iff₀ ht]; nlinarith
  linarith

/-- **The Lagrangian swap.** `Y`, `T` of equal size, `T` below `tl ≤ 281`, the elements of `Y ∖ T` in
`[tl, 3000]`: `D(Y) ≤ D(T) · exp(1000 (S(T) − S(Y)))`. -/
theorem dprod_le_swap {Y T : Finset ℕ} {tl : ℕ} (hc : Y.card = T.card)
    (hYpos : ∀ y ∈ Y, 0 < y) (hTpos : ∀ t ∈ T, 0 < t)
    (hY : ∀ y ∈ Y \ T, tl ≤ y ∧ y ≤ 3000) (hT : ∀ t ∈ T, t ≤ tl) (htl1 : 277 ≤ tl) (htl2 : tl ≤ 281) :
    (dprod Y : ℝ) ≤ (dprod T : ℝ) *
      Real.exp (1000 * ((mass T : ℝ) - (mass Y : ℝ))) := by
  set f : ℕ → ℝ := fun p => Real.log p + 1000 / p with hf
  have htl0 : (0 : ℝ) < tl := by exact_mod_cast (show 0 < tl by omega)
  have hsw : ∑ y ∈ Y, f y ≤ ∑ t ∈ T, f t := by
    refine sum_le_of_swap f (f tl) hc ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := hY y hy
      have h1' : (tl : ℝ) ≤ y := by exact_mod_cast h1
      have h2' : (y : ℝ) ≤ 3000 := by exact_mod_cast h2
      by_cases hyl : (y : ℝ) ≤ 1000
      · exact h_dec htl0 h1' hyl
      · push Not at hyl
        have := h_inc (lt_trans (by norm_num) hyl) hyl.le h2'
        have h3 := h3000_le htl0 (by exact_mod_cast htl2) (by exact_mod_cast htl1)
        simp only [hf]; linarith
    · intro t ht
      have ht' := (Finset.mem_sdiff.mp ht).1
      have h0 : (0 : ℝ) < t := by exact_mod_cast hTpos t ht'
      have h1 : (t : ℝ) ≤ tl := by exact_mod_cast hT t ht'
      exact h_dec h0 h1 (by have : (tl : ℝ) ≤ 281 := by exact_mod_cast htl2
                            linarith)
  have hlogY : Real.log (dprod Y : ℝ) = ∑ y ∈ Y, Real.log y := by
    unfold dprod; push_cast
    exact Real.log_prod (fun y hy => by exact_mod_cast (hYpos y hy).ne')
  have hlogT : Real.log (dprod T : ℝ) = ∑ t ∈ T, Real.log t := by
    unfold dprod; push_cast
    exact Real.log_prod (fun t ht => by exact_mod_cast (hTpos t ht).ne')
  have hsplitY : ∑ y ∈ Y, f y = Real.log (dprod Y : ℝ) + 1000 * (mass Y : ℝ) := by
    rw [hlogY]; unfold mass; push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [hf]; ring
  have hsplitT : ∑ t ∈ T, f t = Real.log (dprod T : ℝ) + 1000 * (mass T : ℝ) := by
    rw [hlogT]; unfold mass; push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [hf]; ring
  have hYp : (0 : ℝ) < dprod Y := by
    unfold dprod; push_cast; exact Finset.prod_pos (fun y hy => by exact_mod_cast hYpos y hy)
  have hTp : (0 : ℝ) < dprod T := by
    unfold dprod; push_cast; exact Finset.prod_pos (fun t ht => by exact_mod_cast hTpos t ht)
  have hlog : Real.log (dprod Y : ℝ) ≤
      Real.log (dprod T : ℝ) + 1000 * ((mass T : ℝ) - (mass Y : ℝ)) := by
    rw [hsplitY, hsplitT] at hsw; linarith
  calc (dprod Y : ℝ) = Real.exp (Real.log (dprod Y : ℝ)) := (Real.exp_log hYp).symm
    _ ≤ Real.exp (Real.log (dprod T : ℝ) + 1000 * ((mass T : ℝ) - (mass Y : ℝ))) :=
        Real.exp_le_exp.mpr hlog
    _ = (dprod T : ℝ) * Real.exp (1000 * ((mass T : ℝ) - (mass Y : ℝ))) := by
        rw [Real.exp_add, Real.exp_log hTp]

/-! ### The structural step -/

/-- **Case (I), structure.** `E ⊆ Q` the primes of `U ∖ {z}` above `3000`, `Y` the rest above `167`. -/
theorem l61_caseI_core {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) {z : ℕ} (hzP : z ∈ P) (hz : 3000 < z)
    {E : Finset ℕ} (hEQ : E ⊆ Q) (hE : ∀ e ∈ E, 3000 < e)
    (hrest : ∀ p ∈ (P ∪ Q).erase z, p ∉ E → p ≤ 3000) :
    z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) <
        dprod (Q.filter (· ≤ 167)) * dprod E *
          dprod (((P ∪ Q).erase z \ E).filter (fun p => ¬ p ≤ 167)) ∧
      (((P ∪ Q).erase z \ E).filter (fun p => ¬ p ≤ 167)).card + E.card = 21 ∧
      2 < mass S167 + mass (((P ∪ Q).erase z \ E).filter (fun p => ¬ p ≤ 167)) + mass E + (z : ℚ)⁻¹ ∧
      (∀ y ∈ ((P ∪ Q).erase z \ E).filter (fun p => ¬ p ≤ 167), y.Prime ∧ 167 < y ∧ y ≤ 3000) := by
  obtain ⟨hdisj, hcP, -⟩ := h.structure
  set U := P ∪ Q with hU
  set A := P.erase z with hA
  set F := A.filter (fun p => ¬ p ≤ 167) with hF
  set Y := (U.erase z \ E).filter (fun p => ¬ p ≤ 167) with hY
  have hzQ : z ∉ Q := Finset.disjoint_left.mp hdisj hzP
  have hzA : z ∉ A := Finset.notMem_erase z P
  have hEU : E ⊆ U.erase z := by
    intro e he
    exact Finset.mem_erase.mpr ⟨fun h' => hzQ (h' ▸ hEQ he), Finset.mem_union_right _ (hEQ he)⟩
  have hEbig : ∀ e ∈ E, ¬ e ≤ 167 := fun e he => by have := hE e he; omega
  -- (1) z N(A) < D(Q)
  have hPA : P = A ∪ {z} := (union_erase_singleton hzP).symm
  have hzpos : 0 < z := by omega
  have hcsumP : csum P = z * csum A + dprod A := by rw [hPA]; exact csum_insert_prime hzA hzpos
  have hAp : ∀ a ∈ A, a.Prime := fun a ha => h.1 a (Finset.mem_of_mem_erase ha)
  have hdA := dprod_pos hAp
  have hlt : z * csum A < dprod Q := by rw [← hcP, hcsumP]; omega
  -- (2) D(Q) = D(Q₀) D(Q ∩ (167,∞) ∖ E) D(E)
  have hQ1 : dprod Q = dprod (Q.filter (· ≤ 167)) * dprod (Q.filter (fun p => ¬ p ≤ 167)) := by
    unfold dprod; exact (Finset.prod_filter_mul_prod_filter_not Q (· ≤ 167) (fun p => p)).symm
  have hEsub : E ⊆ Q.filter (fun p => ¬ p ≤ 167) := fun e he =>
    Finset.mem_filter.mpr ⟨hEQ he, hEbig e he⟩
  have hQ2 : dprod (Q.filter (fun p => ¬ p ≤ 167)) =
      dprod (Q.filter (fun p => ¬ p ≤ 167) \ E) * dprod E := by
    unfold dprod; exact (Finset.prod_sdiff hEsub).symm
  -- (3) Y = (Q ∩ (167,∞) ∖ E) ⊔ F
  have hYeq : Y = (Q.filter (fun p => ¬ p ≤ 167) \ E) ∪ F := by
    ext p
    simp only [hY, hF, hA, hU, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨⟨hpz, hpU⟩, hpE⟩, hp167⟩
      rcases hpU with hpP | hpQ
      · exact Or.inr ⟨⟨hpz, hpP⟩, hp167⟩
      · exact Or.inl ⟨⟨hpQ, hp167⟩, hpE⟩
    · rintro (⟨⟨hpQ, hp167⟩, hpE⟩ | ⟨⟨hpz, hpP⟩, hp167⟩)
      · exact ⟨⟨⟨fun e => hzQ (e ▸ hpQ), Or.inr hpQ⟩, hpE⟩, hp167⟩
      · refine ⟨⟨⟨hpz, Or.inl hpP⟩, fun hpE => ?_⟩, hp167⟩
        exact Finset.disjoint_left.mp hdisj hpP (hEQ hpE)
  have hYdisj : Disjoint (Q.filter (fun p => ¬ p ≤ 167) \ E) F := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpQ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).1
    have hpP := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp2).1
    exact Finset.disjoint_left.mp hdisj hpP hpQ
  have hDY : dprod Y = dprod (Q.filter (fun p => ¬ p ≤ 167) \ E) * dprod F := by
    rw [hYeq]; unfold dprod; exact Finset.prod_union hYdisj
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hFpos : 0 < dprod F := dprod_pos (fun a ha => hAp a (Finset.mem_filter.mp ha).1)
    calc z * csum A * dprod F < dprod Q * dprod F := Nat.mul_lt_mul_of_pos_right hlt hFpos
      _ = dprod (Q.filter (· ≤ 167)) * dprod E * dprod Y := by rw [hQ1, hQ2, hDY]; ring
  · -- cardinality
    have hUe : (U.erase z).card = 60 := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hzP), hc]
    have hsd : (U.erase z \ E).card = 60 - E.card := by
      rw [Finset.card_sdiff_of_subset hEU, hUe]
    have hsmall : (U.erase z \ E).filter (· ≤ 167) = S167 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨-, hpU⟩, -⟩, hp⟩
        exact mem_S167 (h.primes p hpU) hp
      · intro hp
        have hp167 := S167_le p hp
        refine ⟨⟨⟨by omega, h167 p (S167_prime p hp) hp167⟩, fun hpE => ?_⟩, hp167⟩
        exact hEbig p hpE hp167
    have hsplit : ((U.erase z \ E).filter (· ≤ 167)).card + Y.card = (U.erase z \ E).card := by
      rw [hY]; exact Finset.card_filter_add_card_filter_not (fun p => p ≤ 167)
    rw [hsmall, S167_card, hsd] at hsplit
    have hE60 : E.card ≤ 60 := by
      have := Finset.card_le_card hEU; omega
    omega
  · -- mass
    have hM := l61nec_M h
    have hzU : z ∈ U := Finset.mem_union_left _ hzP
    have h1 := mass_erase_add hzU
    have h2 : mass (U.erase z) = mass (U.erase z \ E) + mass E := by
      unfold mass; exact (Finset.sum_sdiff hEU).symm
    have hsmall : (U.erase z \ E).filter (· ≤ 167) = S167 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨-, hpU⟩, -⟩, hp⟩
        exact mem_S167 (h.primes p hpU) hp
      · intro hp
        have hp167 := S167_le p hp
        refine ⟨⟨⟨by omega, h167 p (S167_prime p hp) hp167⟩, fun hpE => ?_⟩, hp167⟩
        exact hEbig p hpE hp167
    have h3 : mass (U.erase z \ E) = mass S167 + mass Y := by
      rw [← hsmall, hY]; unfold mass
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [h1, h2, h3] at hM
    exact hM
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hy1 := Finset.mem_sdiff.mp hy'.1
    have hy2 := Finset.mem_erase.mp hy1.1
    exact ⟨h.primes y hy2.2, by omega, hrest y hy1.1 hy1.2⟩

/-! ### The two bounds -/

lemma exp6_lt : Real.exp 6 < 404 := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h2 : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have : (2.7182818286 : ℝ) ^ 6 < 404 := by norm_num
  linarith

lemma exp3_lt : Real.exp 3 < 21 := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h2 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have : (2.7182818286 : ℝ) ^ 3 < 21 := by norm_num
  linarith

/-- **Case (I), no prime of `U ∖ {z}` above `3000`:** `z·N(A)·D(F) < D(Q₀)·D(T₂₁)·404`. -/
theorem l61_zmax_noU {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) {z : ℕ} (hzP : z ∈ P) (hz : 10 ^ 7 ≤ z)
    (hall : ∀ p ∈ (P ∪ Q).erase z, p ≤ 3000) :
    z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) <
      dprod (Q.filter (· ≤ 167)) * dprod T21s * 404 := by
  obtain ⟨hlt, hcard, hmass, hYp⟩ := l61_caseI_core h hc h167 hzP (by omega)
    (E := ∅) (Finset.empty_subset _) (by simp) (fun p hp _ => hall p hp)
  set Y := ((P ∪ Q).erase z \ ∅).filter (fun p => ¬ p ≤ 167) with hY
  simp only [Finset.card_empty, add_zero] at hcard
  have hDE : dprod (∅ : Finset ℕ) = 1 := by simp [dprod]
  have hmE : mass (∅ : Finset ℕ) = 0 := by simp [mass]
  rw [hDE, mul_one] at hlt
  rw [hmE, add_zero] at hmass
  have hsw := dprod_le_swap (Y := Y) (T := T21s) (tl := 281) (by rw [hcard, T21s_card])
    (fun y hy => (hYp y hy).1.pos) (fun t ht => (T21s_prime t ht).pos)
    (fun y hy => by
      have hy' := Finset.mem_sdiff.mp hy
      obtain ⟨hyp, hy1, hy3⟩ := hYp y hy'.1
      exact ⟨(plist_T21 y (prime_mem_plist3000 hy3 hyp) hy1 hy'.2).le, hy3⟩)
    T21s_le (by norm_num) le_rfl
  have hT := mass_S167_T21s
  have hzq : (z : ℚ)⁻¹ ≤ 1 / 10 ^ 7 := by
    rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hz
  have hdq : mass T21s - mass Y ≤ 6 / 1000 := by
    have : T60 - 2 + 1 / 10 ^ 7 ≤ (6 : ℚ) / 1000 := by unfold T60 N59 P59; norm_num
    linarith
  have hdr : (1000 : ℝ) * ((mass T21s : ℝ) - (mass Y : ℝ)) ≤ 6 := by
    have : ((mass T21s - mass Y : ℚ) : ℝ) ≤ ((6 / 1000 : ℚ) : ℝ) := by exact_mod_cast hdq
    push_cast at this; linarith
  have hexp : Real.exp (1000 * ((mass T21s : ℝ) - (mass Y : ℝ))) ≤ 404 :=
    le_trans (Real.exp_le_exp.mpr hdr) exp6_lt.le
  have hTpos : (0 : ℝ) ≤ dprod T21s := by positivity
  have hQ0 : (0 : ℝ) ≤ dprod (Q.filter (· ≤ 167)) := by positivity
  have hreal : ((z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) : ℕ) : ℝ) <
      ((dprod (Q.filter (· ≤ 167)) * dprod T21s * 404 : ℕ) : ℝ) := by
    have hlt' : ((z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) : ℕ) : ℝ) <
        ((dprod (Q.filter (· ≤ 167)) * dprod Y : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt' ⊢
    calc _ < (dprod (Q.filter (· ≤ 167)) : ℝ) * dprod Y := hlt'
      _ ≤ (dprod (Q.filter (· ≤ 167)) : ℝ) * ((dprod T21s : ℝ) *
            Real.exp (1000 * ((mass T21s : ℝ) - (mass Y : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsw hQ0
      _ ≤ (dprod (Q.filter (· ≤ 167)) : ℝ) * ((dprod T21s : ℝ) * 404) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hTpos) hQ0
      _ = _ := by ring
  exact_mod_cast hreal

/-- **Case (I), one prime `u ∈ Q` of `U ∖ {z}` in `(3000, 2³⁰]`:** `z·N(A)·D(F) < D(Q₀)·D(T₂₀)·2³⁰·21`. -/
theorem l61_zmax_uQ {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) {z : ℕ} (hzP : z ∈ P) (hz : 10 ^ 7 ≤ z)
    {u : ℕ} (huQ : u ∈ Q) (hu : 3000 < u) (hu30 : u ≤ 2 ^ 30)
    (hrest : ∀ p ∈ (P ∪ Q).erase z, p ≠ u → p ≤ 3000) :
    z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) <
      dprod (Q.filter (· ≤ 167)) * dprod T20s * 2 ^ 30 * 21 := by
  obtain ⟨hlt, hcard, hmass, hYp⟩ := l61_caseI_core h hc h167 hzP (by omega)
    (E := {u}) (by simpa using huQ) (by simpa using hu)
    (fun p hp hpE => hrest p hp (by simpa using hpE))
  set Y := ((P ∪ Q).erase z \ {u}).filter (fun p => ¬ p ≤ 167) with hY
  simp only [Finset.card_singleton] at hcard
  have hDE : dprod ({u} : Finset ℕ) = u := by simp [dprod]
  have hmE : mass ({u} : Finset ℕ) = (u : ℚ)⁻¹ := by simp [mass]
  rw [hDE] at hlt
  rw [hmE] at hmass
  have hsw := dprod_le_swap (Y := Y) (T := T20s) (tl := 277) (by rw [T20s_card]; omega)
    (fun y hy => (hYp y hy).1.pos) (fun t ht => (T21s_prime t (T20s_sub ht)).pos)
    (fun y hy => by
      have hy' := Finset.mem_sdiff.mp hy
      obtain ⟨hyp, hy1, hy3⟩ := hYp y hy'.1
      exact ⟨(plist_T20 y (prime_mem_plist3000 hy3 hyp) hy1 hy'.2).le, hy3⟩)
    T20s_le le_rfl (by norm_num)
  have hT := mass_S167_T20s
  have hzq : (z : ℚ)⁻¹ ≤ 1 / 10 ^ 7 := by
    rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hz
  have huq : (u : ℚ)⁻¹ ≤ 1 / 3001 := by
    rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 3001 ≤ u by omega)
  have hdq : mass T20s - mass Y ≤ 3 / 1000 := by
    have : (N59 : ℚ) / (P59 : ℚ) - 2 + 1 / 3001 + 1 / 10 ^ 7 ≤ (3 : ℚ) / 1000 := by
      unfold N59 P59; norm_num
    linarith
  have hdr : (1000 : ℝ) * ((mass T20s : ℝ) - (mass Y : ℝ)) ≤ 3 := by
    have : ((mass T20s - mass Y : ℚ) : ℝ) ≤ ((3 / 1000 : ℚ) : ℝ) := by exact_mod_cast hdq
    push_cast at this; linarith
  have hexp : Real.exp (1000 * ((mass T20s : ℝ) - (mass Y : ℝ))) ≤ 21 :=
    le_trans (Real.exp_le_exp.mpr hdr) exp3_lt.le
  have hTpos : (0 : ℝ) ≤ dprod T20s := by positivity
  have hQ0 : (0 : ℝ) ≤ dprod (Q.filter (· ≤ 167)) := by positivity
  have hu' : (u : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hu30
  have hreal : ((z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) : ℕ) : ℝ) <
      ((dprod (Q.filter (· ≤ 167)) * dprod T20s * 2 ^ 30 * 21 : ℕ) : ℝ) := by
    have hlt' : ((z * csum (P.erase z) * dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) : ℕ) : ℝ) <
        ((dprod (Q.filter (· ≤ 167)) * u * dprod Y : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt' ⊢
    have hY0 : (0 : ℝ) ≤ dprod Y := by positivity
    calc _ < (dprod (Q.filter (· ≤ 167)) : ℝ) * u * dprod Y := hlt'
      _ ≤ (dprod (Q.filter (· ≤ 167)) : ℝ) * 2 ^ 30 * ((dprod T20s : ℝ) *
            Real.exp (1000 * ((mass T20s : ℝ) - (mass Y : ℝ)))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hu' hQ0) hsw hY0 (by positivity)
      _ ≤ (dprod (Q.filter (· ≤ 167)) : ℝ) * 2 ^ 30 * ((dprod T20s : ℝ) * 21) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hTpos) (by positivity)
      _ = _ := by ring
  exact_mod_cast hreal

end Erdos307
