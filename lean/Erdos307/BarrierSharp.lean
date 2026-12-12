import Erdos307.Level61Bound

/-!
# The barrier with the paper's constants (`thm:barrier`, `prop:close59`)

`Closed.lean` proves the barrier with the rounded constant `4·10¹¹²` (`D_P ≥ 2·10⁵⁶`). Here the same
argument (`hmono_gen`: the smallest-primes ratio `c·T_k ≤ Π_k` from `k₀` on, given at `k₀`; then
`min_side_sq_gen`, `min² ≥ ∏U / T(U) ≥ c`) is run with the exact constants of the paper:

* `thm:barrier` (`erdos307_barrier_sharp`): `|U| ≥ 59`, `∏U ≥ Π₅₉ > 8.77·10¹¹²`, and
  `(∏P)², (∏Q)² ≥ Π₅₉ / T₅₉ = P59² / N59` (the constant `c = Π₅₉/T₅₉` makes the base case an identity),
  hence `∏P, ∏Q > 2.09·10⁵⁶`.
* `prop:close59` (`erdos307_close59_sharp`): `|U| ≥ 60` (`erdos307_sixty`), `∏U ≥ Π₆₀ > 2.46·10¹¹⁵`,
  `(∏P)², (∏Q)² ≥ Π₆₀ / T₆₀`, hence `∏P, ∏Q > 3.5053·10⁵⁷`.

The statements are over prime sets `P, Q` with `S(P) S(Q) = 1`; the passage from a two-cycle `n'' = n`
to such sets is `thm:bridge` / `thm:structure` (`Bridge.lean`, `Rigidity.lean`).

Paper: Theorem `thm:barrier`, Proposition `prop:close59`.
-/

namespace Erdos307
open Finset

/-- The ratio bound from `k₀` on, for any constant whose base case holds and which the first
step dominates. -/
lemma hmono_gen (k0 : ℕ) (c : ℚ)
    (hbase : c * (∑ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ)⁻¹)
      ≤ ∏ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ))
    (hnum : c ≤ (∏ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ)) *
      ((Nat.nth Nat.Prime k0 : ℚ) - 1) * (Nat.nth Nat.Prime k0 : ℚ)) :
    ∀ k, k0 ≤ k → c * (∑ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ)⁻¹)
      ≤ ∏ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ) := by
  intro k hk
  induction k with
  | zero =>
    have : k0 = 0 := by omega
    subst this; exact hbase
  | succ n ih =>
    rcases Nat.lt_or_ge n k0 with hn | hn
    · have h0 : n + 1 = k0 := by omega
      rw [h0]; exact hbase
    · have ihn := ih hn
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      set S := ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℚ)⁻¹ with hSdef
      set Pr := ∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℚ) with hPrdef
      set B := ∏ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ) with hBdef
      set q := (Nat.nth Nat.Prime k0 : ℚ) with hqdef
      set p := (Nat.nth Nat.Prime n : ℚ) with hpdef
      have hq2 : (2 : ℚ) ≤ q := by
        rw [hqdef]; exact_mod_cast (Nat.prime_nth_prime k0).two_le
      have hp_ge : q ≤ p := by
        rw [hpdef, hqdef]
        exact_mod_cast Nat.nth_monotone Nat.infinite_setOf_prime hn
      have hpos : (0 : ℚ) < p := by linarith
      have hB0 : (0 : ℚ) ≤ B := by rw [hBdef]; positivity
      have hPr_ge : B ≤ Pr := by
        rw [hPrdef, hBdef]
        have hsub : Finset.range k0 ⊆ Finset.range n := by
          intro x hx; rw [Finset.mem_range] at hx ⊢; omega
        have hnat : ∏ i ∈ Finset.range k0, Nat.nth Nat.Prime i
                  ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
          apply Finset.prod_le_prod_of_subset_of_one_le' hsub
          intro i _ _; exact (Nat.prime_nth_prime i).one_lt.le
        calc ∏ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ)
            = ((∏ i ∈ Finset.range k0, Nat.nth Nat.Prime i : ℕ) : ℚ) := by push_cast; ring
          _ ≤ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i : ℕ) : ℚ) := by exact_mod_cast hnat
          _ = ∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℚ) := by push_cast; ring
      have hstep : c * p⁻¹ ≤ Pr * (p - 1) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]
        have e1 : B * (q - 1) ≤ Pr * (p - 1) :=
          mul_le_mul hPr_ge (by linarith) (by linarith) (le_trans hB0 hPr_ge)
        have e2 : B * (q - 1) * q ≤ Pr * (p - 1) * p :=
          mul_le_mul e1 hp_ge (by linarith) (le_trans (by nlinarith) e1)
        linarith [e2, hnum]
      have hPrp : Pr * p = Pr + Pr * (p - 1) := by ring
      have hdist : c * (S + p⁻¹) = c * S + c * p⁻¹ := by ring
      linarith [ihn, hstep, hPrp, hdist]

/-- `min(∏P, ∏Q)² ≥ c`, for a constant `c` with the ratio bound from `k₀ ≤ |U|` on. -/
theorem min_side_sq_gen {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hQne : Q.Nonempty) (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    {k0 : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (hmono : ∀ k, k0 ≤ k → c * (∑ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ)⁻¹)
      ≤ ∏ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ))
    (hcard : k0 ≤ (P ∪ Q).card) : c ≤ (dprod P : ℚ) ^ 2 := by
  have hUprime : ∀ r ∈ P ∪ Q, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hP r h
    · exact hQ r h
  have hdP : (0 : ℚ) < (dprod P : ℚ) := by exact_mod_cast dprod_pos hP
  have hdQ : (0 : ℚ) < (dprod Q : ℚ) := by exact_mod_cast dprod_pos hQ
  have heq' : (csum P : ℚ) / (dprod P : ℚ) * ((csum Q : ℚ) / (dprod Q : ℚ)) = 1 := by
    rw [← recipSum_eq P hP, ← recipSum_eq Q hQ]; exact heq
  obtain ⟨hNPDQ, hNQDP⟩ :=
    solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
      (by exact_mod_cast hdP.ne') (by exact_mod_cast hdQ.ne') heq'
  have hdisj : Disjoint P Q := solution_disjoint hP hQ hNQDP
  have hRnat : dprod (P ∪ Q) = dprod P * dprod Q := by
    unfold dprod; rw [Finset.prod_union hdisj]
  have hTsplit : (∑ r ∈ P ∪ Q, (r : ℚ)⁻¹)
      = (∑ p ∈ P, (p : ℚ)⁻¹) + (∑ q ∈ Q, (q : ℚ)⁻¹) := Finset.sum_union hdisj
  set s : ℚ := ∑ p ∈ P, (p : ℚ)⁻¹ with hs
  set t : ℚ := ∑ q ∈ Q, (q : ℚ)⁻¹ with ht
  have ht_pos : 0 < t := by
    rw [ht]; refine Finset.sum_pos (fun q hq => ?_) hQne
    exact inv_pos.mpr (by exact_mod_cast (hQ q hq).pos)
  have hs_nonneg : 0 ≤ s := by
    rw [hs]; refine Finset.sum_nonneg (fun p hp => ?_)
    exact inv_nonneg.mpr (by exact_mod_cast (hP p hp).pos.le)
  have hratio := ratio_of_extremal hUprime hc (hmono _ hcard)
  rw [hTsplit] at hratio
  have hsval : s = (dprod Q : ℚ) / (dprod P : ℚ) := by
    rw [hs, recipSum_eq P hP, hNPDQ]
  have hR : (dprod (P ∪ Q) : ℚ) = s * (dprod P : ℚ) ^ 2 := by
    rw [hRnat, hsval]; push_cast; field_simp
  exact barrier_algebraic (DP := (dprod P : ℚ)) (s := s) (T := s + t) (R := dprod (P ∪ Q))
    (B := c) (by linarith) (by linarith) (by rw [hR]; ring) hratio

/-- `∏U ≥ Π_{k₀}` once `|U| ≥ k₀`. -/
theorem dprod_ge_first {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) {k0 : ℕ} (hc : k0 ≤ U.card) :
    (∏ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ)) ≤ (dprod U : ℚ) := by
  have hnat := prod_first_primes_le hU
  have hsub : Finset.range k0 ⊆ Finset.range U.card := by
    intro x hx; rw [Finset.mem_range] at hx ⊢; omega
  have h3 : ∏ i ∈ Finset.range k0, Nat.nth Nat.Prime i
      ≤ ∏ i ∈ Finset.range U.card, Nat.nth Nat.Prime i :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun i _ _ => (Nat.prime_nth_prime i).one_lt.le
  calc (∏ i ∈ Finset.range k0, (Nat.nth Nat.Prime i : ℚ))
      = ((∏ i ∈ Finset.range k0, Nat.nth Nat.Prime i : ℕ) : ℚ) := by push_cast; ring
    _ ≤ (dprod U : ℚ) := by unfold dprod; exact_mod_cast h3.trans hnat

/-! ### Level 59: `thm:barrier` -/

/-- `Π₅₉ / T₅₉ = P59² / N59`. -/
noncomputable def C59s : ℚ := (P59 : ℚ) ^ 2 / (N59 : ℚ)

lemma hmono59s : ∀ k, 59 ≤ k → C59s * (∑ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ)⁻¹)
    ≤ ∏ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ) := by
  apply hmono_gen 59 C59s
  · rw [sum_first59, prod_first59]
    unfold C59s
    have hN : (0 : ℚ) < (N59 : ℚ) := by unfold N59; norm_num
    have hP : (0 : ℚ) < (P59 : ℚ) := by unfold P59; norm_num
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [hN, hP]
  · rw [prod_first59, np59]
    unfold C59s P59 N59; norm_num

/-- **`thm:barrier`, with the paper's constants.** For finite sets of primes with `S(P) S(Q) = 1`:
(a) `|U| ≥ 59` and `∏U ≥ Π₅₉ > 8.77·10¹¹²`; (b) `(∏P)², (∏Q)² ≥ Π₅₉/T₅₉`, so `∏P, ∏Q > 2.09·10⁵⁶`. -/
theorem erdos307_barrier_sharp {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    59 ≤ (P ∪ Q).card ∧ (P59 : ℚ) ≤ (dprod (P ∪ Q) : ℚ) ∧ (877 * 10 ^ 110 : ℚ) < (P59 : ℚ) ∧
      C59s ≤ (dprod P : ℚ) ^ 2 ∧ C59s ≤ (dprod Q : ℚ) ^ 2 ∧
      (209 * 10 ^ 54 : ℚ) < (dprod P : ℚ) ∧ (209 * 10 ^ 54 : ℚ) < (dprod Q : ℚ) := by
  have hcard := card_ge_59 hP hQ heq
  have hUprime : ∀ r ∈ P ∪ Q, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hP r h
    · exact hQ r h
  obtain ⟨hQne, hPne⟩ := ne_empty_of_eq heq
  have heq2 : (∑ q ∈ Q, (q : ℚ)⁻¹) * (∑ p ∈ P, (p : ℚ)⁻¹) = 1 := by rw [mul_comm]; exact heq
  have hc0 : (0 : ℚ) ≤ C59s := by unfold C59s; positivity
  have h1 := min_side_sq_gen hP hQ hQne heq hc0 hmono59s hcard
  have h2 := min_side_sq_gen hQ hP hPne heq2 hc0 hmono59s (by rwa [Finset.union_comm])
  have hlt : (209 * 10 ^ 54 : ℚ) ^ 2 < C59s := by unfold C59s P59 N59; norm_num
  have hsq : ∀ d : ℚ, 0 ≤ d → C59s ≤ d ^ 2 → (209 * 10 ^ 54 : ℚ) < d := fun d hd h => by
    by_contra hle; push Not at hle
    have : d ^ 2 ≤ (209 * 10 ^ 54 : ℚ) ^ 2 := pow_le_pow_left₀ hd hle 2
    linarith
  have hU := dprod_ge_first hUprime hcard
  rw [prod_first59] at hU
  exact ⟨hcard, hU, by unfold P59; norm_num, h1, h2, hsq _ (by positivity) h1,
    hsq _ (by positivity) h2⟩

/-! ### Level 60: `prop:close59` -/

/-- `Π₆₀ / T₆₀`. -/
noncomputable def C60s : ℚ := ((P59 : ℚ) * 281) / ((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹)

lemma sum_first60 : ∑ i ∈ Finset.range 60, (Nat.nth Nat.Prime i : ℚ)⁻¹ =
    (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ := by
  rw [Finset.sum_range_succ, sum_first59, np59]; norm_num

lemma prod_first60 : ∏ i ∈ Finset.range 60, (Nat.nth Nat.Prime i : ℚ) = (P59 : ℚ) * 281 := by
  rw [Finset.prod_range_succ, prod_first59, np59]; norm_num

lemma hmono60s : ∀ k, 60 ≤ k → C60s * (∑ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ)⁻¹)
    ≤ ∏ i ∈ Finset.range k, (Nat.nth Nat.Prime i : ℚ) := by
  apply hmono_gen 60 C60s
  · rw [sum_first60, prod_first60]
    unfold C60s
    have hT : (0 : ℚ) < (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ := by unfold N59 P59; norm_num
    rw [div_mul_cancel₀ _ hT.ne']
  · rw [prod_first60, np60]
    unfold C60s P59 N59; norm_num

/-- **`prop:close59`, with the paper's constants.** For finite sets of primes with `S(P) S(Q) = 1`:
`|U| ≥ 60` (no solution at `59`), `∏U ≥ Π₆₀ > 2.46·10¹¹⁵`, `(∏P)², (∏Q)² ≥ Π₆₀/T₆₀`, so
`∏P, ∏Q > 3.5053·10⁵⁷`. -/
theorem erdos307_close59_sharp {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    60 ≤ (P ∪ Q).card ∧ (P59 : ℚ) * 281 ≤ (dprod (P ∪ Q) : ℚ) ∧
      (246 * 10 ^ 113 : ℚ) < (P59 : ℚ) * 281 ∧
      C60s ≤ (dprod P : ℚ) ^ 2 ∧ C60s ≤ (dprod Q : ℚ) ^ 2 ∧
      (35053 * 10 ^ 53 : ℚ) < (dprod P : ℚ) ∧ (35053 * 10 ^ 53 : ℚ) < (dprod Q : ℚ) := by
  have hcard := erdos307_sixty hP hQ heq
  have hUprime : ∀ r ∈ P ∪ Q, r.Prime := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hP r h
    · exact hQ r h
  obtain ⟨hQne, hPne⟩ := ne_empty_of_eq heq
  have heq2 : (∑ q ∈ Q, (q : ℚ)⁻¹) * (∑ p ∈ P, (p : ℚ)⁻¹) = 1 := by rw [mul_comm]; exact heq
  have hc0 : (0 : ℚ) ≤ C60s := by unfold C60s N59 P59; norm_num
  have h1 := min_side_sq_gen hP hQ hQne heq hc0 hmono60s hcard
  have h2 := min_side_sq_gen hQ hP hPne heq2 hc0 hmono60s (by rwa [Finset.union_comm])
  have hlt : (35053 * 10 ^ 53 : ℚ) ^ 2 < C60s := by unfold C60s P59 N59; norm_num
  have hsq : ∀ d : ℚ, 0 ≤ d → C60s ≤ d ^ 2 → (35053 * 10 ^ 53 : ℚ) < d := fun d hd h => by
    by_contra hle; push Not at hle
    have : d ^ 2 ≤ (35053 * 10 ^ 53 : ℚ) ^ 2 := pow_le_pow_left₀ hd hle 2
    linarith
  have hU := dprod_ge_first hUprime hcard
  rw [prod_first60] at hU
  exact ⟨hcard, hU, by unfold P59; norm_num, h1, h2, hsq _ (by positivity) h1,
    hsq _ (by positivity) h2⟩

end Erdos307
