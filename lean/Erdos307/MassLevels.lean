import Erdos307.BarrierSharp
import Erdos307.RhoBarrier
import Erdos307.LevelFinite

/-!
# The free band, the mass ladder and the level-minimal structure, as stated

Completes three statements whose earlier anchors (`Dictionary.band_bound`,
`band_bound_general`, `forced_prime`, `LevelFinite.mass_ladder_step`) were the generic one-line
inequalities only (strict calibration of 2026-12-12). `T n = ∑_{i<n} 1/p_i` (first `n` primes),
`σ(U) = ∑_{p∈U} 1/p`.

* `prop:band` (`band_general`, `band_mass_strict`, `band_small`, `band59`, `band_large`,
  `band_unbounded`): an admissible support (a set of primes with `σ(U) > 2`; for prime sets
  `σ(U) ≥ 2` already forces `> 2`) of `n` primes has `q < 1/(2 - T_{n-1})` for every `q ∈ U` when
  `T_{n-1} < 2`; none has `n ≤ 58`; at `n = 59`, `q < 1/(2 - T₅₈) < 793.68`, so `q ≤ 787`; for
  `n ≥ 60`, `T_{n-1} > 2`, and no bound exists: every `n ≥ 60` has admissible supports with an
  element above any given `B`.
* `prop:massladder` (`massladder`, `massladder59`): with `L = {u ∈ U : u < x}` (so `x = u_j`,
  `|L| = j - 1`): if `σ(L) < 2` then `x ≤ (k - j + 1)/(2 - σ(L))`, and this is
  `≤ (k - j + 1)/(2 - T_{j-1})` when `T_{j-1} < 2` (the paper's chain needs that, i.e. `j ≤ 59`; for
  `j ≥ 60`, `T_{j-1} > 2` and the right-hand side is negative); `σ(L) < 2` holds for every
  `j ≤ 59`; `u₅₉ ≤ (k - 58)/(2 - T₅₈)` with `793.67 < 1/(2 - T₅₈) < 793.68`.
* `prop:levelstructure` (`levelstructure`, `levelstructure_strict`, `levelstructure_counter_forced`,
  `levelstructure_counter_max`): for `c > 0` and `|U| = n(c)` (the least `n` with `T_n ≥ c`,
  expressed as `T_m < c` for all `m < |U|`, with `T_{|U|} ≥ σ(U) ≥ c`). The printed statement
  (`σ(U) ≥ c`, `1/p ≥ T_{n+1} - c ⟹ p ∈ U`, `max U < 1/(c - T_{n-1})`) is FALSE at equality: `c = 1/3`,
  `U = {3}`, `p = 2`; and `c = 5/6`, `U = {2, 3}`, `max U = 3 = 1/(c - T₁)`. Proved: with `σ(U) ≥ c`,
  `1/p > T_{n+1} - c ⟹ p ∈ U` and `max U ≤ 1/(c - T_{n-1})`; with `σ(U) > c`, the printed forms.

Paper: Proposition `prop:band`, Proposition `prop:massladder`, Proposition `prop:levelstructure`.
-/

namespace Erdos307

open Finset

/-! ### `prop:band` -/

/-- **`prop:band`, the bound.** If `σ(U) > 2` and `T_{|U|-1} < 2`, every `q ∈ U` (in particular
`max U`) has `q < 1/(2 - T_{|U|-1})`. -/
theorem band_general {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hmass : 2 < ∑ p ∈ U, (p : ℚ)⁻¹)
    {q : ℕ} (hq : q ∈ U)
    (hT : ∑ i ∈ range (U.card - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ < 2) :
    (q : ℚ) < 1 / (2 - ∑ i ∈ range (U.card - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹) := by
  set T := ∑ i ∈ range (U.card - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ with hTdef
  have herase : ∀ x ∈ U.erase q, x.Prime := fun x hx => hU x (Finset.mem_of_mem_erase hx)
  have hb := recipSum_le_first_primes herase
  rw [Finset.card_erase_of_mem hq] at hb
  have hsplit : ∑ x ∈ U.erase q, (x : ℚ)⁻¹ + (q : ℚ)⁻¹ = ∑ x ∈ U, (x : ℚ)⁻¹ :=
    Finset.sum_erase_add U _ hq
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (hU q hq).pos
  have h1 : 2 - T < (q : ℚ)⁻¹ := by linarith
  have hd : 0 < 2 - T := by linarith
  rw [lt_div_iff₀ hd]
  have := mul_lt_mul_of_pos_left h1 hqpos
  rw [mul_inv_cancel₀ hqpos.ne'] at this
  linarith

/-- For a set of primes, `σ(U) ≥ 2` already forces `σ(U) > 2` (`σ(U) = N/D` in lowest terms with
`D > 1`, never an integer). -/
theorem band_mass_strict {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hmass : 2 ≤ ∑ p ∈ U, (p : ℚ)⁻¹) : 2 < ∑ p ∈ U, (p : ℚ)⁻¹ := by
  rcases lt_or_eq_of_le hmass with h | h
  · exact h
  · exfalso
    have hd : (0 : ℚ) < (dprod U : ℚ) := by exact_mod_cast dprod_pos hU
    have hc : csum U = 2 * dprod U := by
      have h' : (csum U : ℚ) / (dprod U : ℚ) = 2 := by rw [← recipSum_eq U hU]; exact h.symm
      have : (csum U : ℚ) = 2 * (dprod U : ℚ) := by rw [div_eq_iff hd.ne'] at h'; linarith
      exact_mod_cast this
    have hcop := rigidity_coprime U hU
    rw [hc] at hcop
    have h1 : dprod U = 1 :=
      Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) (Dvd.intro_left 2 rfl)
    have hne : U.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem] at h; simp at h
    obtain ⟨p, hp⟩ := hne
    have hpd : p ∣ dprod U := Finset.dvd_prod_of_mem _ hp
    rw [h1] at hpd
    exact (hU p hp).one_lt.ne' (Nat.dvd_one.mp hpd)

/-- **`prop:band`, `n ≤ 58`.** No admissible support has at most `58` primes. -/
theorem band_small {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hmass : 2 ≤ ∑ p ∈ U, (p : ℚ)⁻¹) : 59 ≤ U.card :=
  card_ge_59_of_recipSum_ge_two hU hmass

lemma T58_lt : (N58 : ℚ) / (P58 : ℚ) < 2 := by unfold N58 P58; norm_num

lemma band59_num : (79367 / 100 : ℚ) < 1 / (2 - (N58 : ℚ) / (P58 : ℚ)) ∧
    1 / (2 - (N58 : ℚ) / (P58 : ℚ)) < 79368 / 100 := by
  unfold N58 P58; constructor <;> norm_num

/-- **`prop:band`, `n = 59`.** `q < 1/(2 - T₅₈) < 793.68`, hence `q ≤ 787`. -/
theorem band59 {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hc : U.card = 59)
    (hmass : 2 ≤ ∑ p ∈ U, (p : ℚ)⁻¹) {q : ℕ} (hq : q ∈ U) :
    (q : ℚ) < 1 / (2 - (N58 : ℚ) / (P58 : ℚ)) ∧ 1 / (2 - (N58 : ℚ) / (P58 : ℚ)) < 79368 / 100 ∧
      q ≤ 787 := by
  have hT : ∑ i ∈ range (U.card - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ = (N58 : ℚ) / (P58 : ℚ) := by
    rw [hc]; exact sum_first58
  have h1 := band_general hU (band_mass_strict hU hmass) hq (by rw [hT]; exact T58_lt)
  rw [hT] at h1
  have h2 := band59_num.2
  refine ⟨h1, h2, ?_⟩
  have h3 : (q : ℚ) < 794 := by linarith
  have h4 : q ≤ 793 := by
    have : q < 794 := by exact_mod_cast h3
    omega
  have hp := hU q hq
  by_contra hgt
  push Not at hgt
  interval_cases q <;> norm_num at hp

/-- **`prop:band`, `n ≥ 60`.** `T_{n-1} > 2`, so the hypothesis of `band_general` fails. -/
theorem band_large {n : ℕ} (hn : 60 ≤ n) :
    2 < ∑ i ∈ range (n - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ := by
  have hsub : range 59 ⊆ range (n - 1) := by
    intro x hx; rw [Finset.mem_range] at hx ⊢; omega
  have h1 : ∑ i ∈ range 59, (Nat.nth Nat.Prime i : ℚ)⁻¹ ≤
      ∑ i ∈ range (n - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have h2 : (2 : ℚ) < (N59 : ℚ) / (P59 : ℚ) := by unfold N59 P59; norm_num
  rw [sum_first59] at h1
  linarith

/-- **`prop:band`, no bound from `60` on.** For every `n ≥ 60` and every `B` there is an admissible
support of exactly `n` primes containing a prime above `B` (the first `n - 1` primes and one large
prime). -/
theorem band_unbounded {n : ℕ} (hn : 60 ≤ n) (B : ℕ) :
    ∃ U : Finset ℕ, (∀ p ∈ U, p.Prime) ∧ U.card = n ∧ 2 < ∑ p ∈ U, (p : ℚ)⁻¹ ∧
      ∃ q ∈ U, B < q := by
  have hinf := Nat.infinite_setOf_prime
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (B + Nat.nth Nat.Prime n + 1)
  set V := (range (n - 1)).image (Nat.nth Nat.Prime) with hV
  have hqV : q ∉ V := by
    intro h
    obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hi
    have : Nat.nth Nat.Prime i < Nat.nth Nat.Prime n := Nat.nth_strictMono hinf (by omega)
    omega
  have hVcard : V.card = n - 1 := by
    rw [hV, Finset.card_image_of_injective _ (Nat.nth_injective hinf), Finset.card_range]
  have hVsum : ∑ p ∈ V, (p : ℚ)⁻¹ = ∑ i ∈ range (n - 1), (Nat.nth Nat.Prime i : ℚ)⁻¹ := by
    rw [hV, Finset.sum_image (fun x _ y _ h => Nat.nth_injective hinf h)]
  refine ⟨insert q V, ?_, ?_, ?_, q, Finset.mem_insert_self _ _, by omega⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · exact h ▸ hq
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hi ▸ Nat.prime_nth_prime i
  · rw [Finset.card_insert_of_notMem hqV, hVcard]; omega
  · rw [Finset.sum_insert hqV, hVsum]
    have := band_large hn
    have hq0 : (0 : ℚ) < (q : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hq.pos)
    linarith

/-! ### `prop:massladder` -/

/-- **`prop:massladder`.** For `x ∈ U` let `L = {u ∈ U : u < x}` (so `x = u_j` with `j = |L| + 1`).
If `σ(U) ≥ 2` and `σ(L) < 2`, then `x ≤ (|U| - |L|)/(2 - σ(L))`, and this is at most
`(|U| - |L|)/(2 - T_{|L|})` when `T_{|L|} < 2`. -/
theorem massladder {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hmass : 2 ≤ ∑ p ∈ U, (p : ℚ)⁻¹)
    {x : ℕ} (hx : x ∈ U) (hL : ∑ p ∈ U.filter (· < x), (p : ℚ)⁻¹ < 2) :
    (x : ℚ) ≤ ((U.card - (U.filter (· < x)).card : ℕ) : ℚ) /
        (2 - ∑ p ∈ U.filter (· < x), (p : ℚ)⁻¹) ∧
      (∑ i ∈ range (U.filter (· < x)).card, (Nat.nth Nat.Prime i : ℚ)⁻¹ < 2 →
        ((U.card - (U.filter (· < x)).card : ℕ) : ℚ) / (2 - ∑ p ∈ U.filter (· < x), (p : ℚ)⁻¹)
          ≤ ((U.card - (U.filter (· < x)).card : ℕ) : ℚ) /
            (2 - ∑ i ∈ range (U.filter (· < x)).card, (Nat.nth Nat.Prime i : ℚ)⁻¹)) := by
  set L := U.filter (· < x) with hLdef
  set R := U.filter (fun u => ¬ u < x) with hRdef
  have hcardR : R.card = U.card - L.card := by
    have h0 : L.card + R.card = U.card := Finset.card_filter_add_card_filter_not _
    omega
  have hsplit : ∑ p ∈ L, (p : ℚ)⁻¹ + ∑ p ∈ R, (p : ℚ)⁻¹ = ∑ p ∈ U, (p : ℚ)⁻¹ :=
    Finset.sum_filter_add_sum_filter_not U (· < x) _
  have hxpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (hU x hx).pos
  have hRle : ∑ p ∈ R, (p : ℚ)⁻¹ ≤ (R.card : ℚ) * (x : ℚ)⁻¹ := by
    have h := Finset.sum_le_card_nsmul R (fun p : ℕ => (p : ℚ)⁻¹) (x : ℚ)⁻¹ (fun p hp => by
      have hpx : x ≤ p := by
        have := (Finset.mem_filter.mp hp).2; omega
      exact inv_anti₀ hxpos (by exact_mod_cast hpx))
    simpa [nsmul_eq_mul] using h
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, lt_irrefl x⟩
  have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨x, hxR⟩
  have hstep : (x : ℚ) ≤ (R.card : ℚ) / (2 - ∑ p ∈ L, (p : ℚ)⁻¹) :=
    mass_ladder_step' hxpos hL hRpos (by linarith)
  rw [hcardR] at hstep
  refine ⟨hstep, fun hT => ?_⟩
  have hLprime : ∀ p ∈ L, p.Prime := fun p hp => hU p (Finset.mem_filter.mp hp).1
  have hLT := recipSum_le_first_primes hLprime
  have hc0 : (0 : ℚ) ≤ ((U.card - L.card : ℕ) : ℚ) := by positivity
  apply div_le_div_of_nonneg_left hc0 (by linarith) (by linarith)

/-- **`prop:massladder` at `j = 59`.** At every level `k = |U| ≥ 59`, the `59`-th smallest element
`x` (`|L| = 58`) satisfies `x ≤ (k - 58)/(2 - T₅₈)`, and `793.67 < 1/(2 - T₅₈) < 793.68`. The
hypothesis `σ(L) < 2` holds for every `j ≤ 59` (`|L| ≤ 58`). -/
theorem massladder59 {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hmass : 2 ≤ ∑ p ∈ U, (p : ℚ)⁻¹)
    {x : ℕ} (hx : x ∈ U) (hj : (U.filter (· < x)).card = 58) :
    (x : ℚ) ≤ ((U.card - 58 : ℕ) : ℚ) / (2 - (N58 : ℚ) / (P58 : ℚ)) ∧
      (79367 / 100 : ℚ) < 1 / (2 - (N58 : ℚ) / (P58 : ℚ)) ∧
      1 / (2 - (N58 : ℚ) / (P58 : ℚ)) < 79368 / 100 := by
  have hLprime : ∀ p ∈ U.filter (· < x), p.Prime := fun p hp => hU p (Finset.mem_filter.mp hp).1
  have hLT := recipSum_le_first_primes hLprime
  rw [hj, sum_first58] at hLT
  have hL : ∑ p ∈ U.filter (· < x), (p : ℚ)⁻¹ < 2 := lt_of_le_of_lt hLT T58_lt
  obtain ⟨h1, h2⟩ := massladder hU hmass hx hL
  rw [hj] at h1
  rw [hj, sum_first58] at h2
  exact ⟨(h1.trans (h2 T58_lt)), band59_num.1, band59_num.2⟩

/-- `σ(L) < 2` whenever `|L| ≤ 58` (`T₅₈ < 2`): the ladder hypothesis holds for all `j ≤ 59`. -/
theorem massladder_hyp {L : Finset ℕ} (hL : ∀ p ∈ L, p.Prime) (hc : L.card ≤ 58) :
    ∑ p ∈ L, (p : ℚ)⁻¹ < 2 := by
  have h1 := recipSum_le_first_primes hL
  have hsub : range L.card ⊆ range 58 := by
    intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  have h2 : ∑ i ∈ range L.card, (Nat.nth Nat.Prime i : ℚ)⁻¹ ≤
      ∑ i ∈ range 58, (Nat.nth Nat.Prime i : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  rw [sum_first58] at h2
  linarith [T58_lt]

/-! ### `prop:levelstructure` (over `ℝ`, `c` arbitrary) -/

/-- `T n` over the reals. -/
noncomputable def TR (n : ℕ) : ℝ := ∑ i ∈ range n, ((Nat.nth Nat.Prime i : ℕ) : ℝ)⁻¹

lemma recipR_le_TR {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) :
    ∑ p ∈ U, ((p : ℕ) : ℝ)⁻¹ ≤ TR U.card := by
  have h := recipSum_le_first_primes hU
  have h' : ((∑ p ∈ U, (p : ℚ)⁻¹ : ℚ) : ℝ) ≤
      ((∑ i ∈ range U.card, (Nat.nth Nat.Prime i : ℚ)⁻¹ : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

/-- **`prop:levelstructure`, as provable with `σ(U) ≥ c`.** Let `c > 0`, `σ(U) ≥ c`, and
`T_m < c` for every `m < |U|` (so `|U| = n(c)`). Then every prime with `1/p > T_{n+1} - c` lies in
`U`, `c - T_{n-1} > 0`, and every `q ∈ U` has `q ≤ 1/(c - T_{n-1})`. -/
theorem levelstructure {c : ℝ} (hc : 0 < c) {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hmass : c ≤ ∑ p ∈ U, ((p : ℕ) : ℝ)⁻¹) (hmin : ∀ m < U.card, TR m < c) :
    (∀ p : ℕ, p.Prime → TR (U.card + 1) - c < 1 / (p : ℝ) → p ∈ U) ∧
      0 < c - TR (U.card - 1) ∧ ∀ q ∈ U, (q : ℝ) ≤ 1 / (c - TR (U.card - 1)) := by
  have hne : U.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem] at hmass; simp at hmass; linarith
  have hpos : 0 < c - TR (U.card - 1) := by
    have := hmin (U.card - 1) (by have := hne.card_pos; omega); linarith
  refine ⟨fun p hp hlt => ?_, hpos, fun q hq => ?_⟩
  · by_contra hpU
    have hW : ∀ r ∈ insert p U, r.Prime := by
      intro r hr; rcases Finset.mem_insert.mp hr with h | h
      · exact h ▸ hp
      · exact hU r h
    have hb := recipR_le_TR hW
    rw [Finset.card_insert_of_notMem hpU, Finset.sum_insert hpU] at hb
    rw [one_div] at hlt
    linarith
  · have herase : ∀ x ∈ U.erase q, x.Prime := fun x hx => hU x (Finset.mem_of_mem_erase hx)
    have hb := recipR_le_TR herase
    rw [Finset.card_erase_of_mem hq] at hb
    have hsplit : ∑ x ∈ U.erase q, ((x : ℕ) : ℝ)⁻¹ + ((q : ℕ) : ℝ)⁻¹ = ∑ x ∈ U, ((x : ℕ) : ℝ)⁻¹ :=
      Finset.sum_erase_add U _ hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (hU q hq).pos
    have h1 : c - TR (U.card - 1) ≤ (q : ℝ)⁻¹ := by linarith
    rw [le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left h1 hqpos.le
    rw [mul_inv_cancel₀ hqpos.ne'] at this
    linarith

/-- **`prop:levelstructure`, the printed conclusions, under `σ(U) > c`.** Then `1/p ≥ T_{n+1} - c`
forces `p ∈ U`, and every `q ∈ U` has `q < 1/(c - T_{n-1})`. -/
theorem levelstructure_strict {c : ℝ} (hc : 0 < c) {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hmass : c < ∑ p ∈ U, ((p : ℕ) : ℝ)⁻¹) (hmin : ∀ m < U.card, TR m < c) :
    (∀ p : ℕ, p.Prime → TR (U.card + 1) - c ≤ 1 / (p : ℝ) → p ∈ U) ∧
      0 < c - TR (U.card - 1) ∧ ∀ q ∈ U, (q : ℝ) < 1 / (c - TR (U.card - 1)) := by
  obtain ⟨-, hpos, -⟩ := levelstructure hc hU hmass.le hmin
  refine ⟨fun p hp hle => ?_, hpos, fun q hq => ?_⟩
  · by_contra hpU
    have hW : ∀ r ∈ insert p U, r.Prime := by
      intro r hr; rcases Finset.mem_insert.mp hr with h | h
      · exact h ▸ hp
      · exact hU r h
    have hb := recipR_le_TR hW
    rw [Finset.card_insert_of_notMem hpU, Finset.sum_insert hpU] at hb
    rw [one_div] at hle
    linarith
  · have herase : ∀ x ∈ U.erase q, x.Prime := fun x hx => hU x (Finset.mem_of_mem_erase hx)
    have hb := recipR_le_TR herase
    rw [Finset.card_erase_of_mem hq] at hb
    have hsplit : ∑ x ∈ U.erase q, ((x : ℕ) : ℝ)⁻¹ + ((q : ℕ) : ℝ)⁻¹ = ∑ x ∈ U, ((x : ℕ) : ℝ)⁻¹ :=
      Finset.sum_erase_add U _ hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (hU q hq).pos
    have h1 : c - TR (U.card - 1) < (q : ℝ)⁻¹ := by linarith
    rw [lt_div_iff₀ hpos]
    have := mul_lt_mul_of_pos_left h1 hqpos
    rw [mul_inv_cancel₀ hqpos.ne'] at this
    linarith

lemma TR0 : TR 0 = 0 := by simp [TR]
lemma TR1 : TR 1 = 1 / 2 := by simp [TR]
lemma TR2 : TR 2 = 5 / 6 := by
  simp only [TR, Finset.sum_range_succ, Finset.sum_range_zero, np0, np1]; norm_num

/-- **The printed forced-prime clause fails at equality.** `c = 1/3`, `U = {3}`: `|U| = 1 = n(c)`
(`T₀ = 0 < 1/3`), `σ(U) = 1/3 ≥ c`, and `p = 2` has `1/2 ≥ T₂ - c = 1/2` but `2 ∉ U`. -/
theorem levelstructure_counter_forced :
    (1 / 3 : ℝ) ≤ ∑ p ∈ ({3} : Finset ℕ), ((p : ℕ) : ℝ)⁻¹ ∧
      (∀ m < ({3} : Finset ℕ).card, TR m < 1 / 3) ∧
      TR (({3} : Finset ℕ).card + 1) - 1 / 3 ≤ 1 / ((2 : ℕ) : ℝ) ∧ (2 : ℕ) ∉ ({3} : Finset ℕ) := by
  refine ⟨by norm_num, fun m hm => ?_, ?_, by decide⟩
  · have : m = 0 := by simpa using hm
    subst this; rw [TR0]; norm_num
  · rw [show ({3} : Finset ℕ).card + 1 = 2 by rfl, TR2]; norm_num

/-- **The printed bound on `max U` fails at equality.** `c = 5/6`, `U = {2, 3}`: `|U| = 2 = n(c)`
(`T₀ = 0`, `T₁ = 1/2 < 5/6`), `σ(U) = 5/6 ≥ c`, and `max U = 3 = 1/(c - T₁)`. -/
theorem levelstructure_counter_max :
    (5 / 6 : ℝ) ≤ ∑ p ∈ ({2, 3} : Finset ℕ), ((p : ℕ) : ℝ)⁻¹ ∧
      (∀ m < ({2, 3} : Finset ℕ).card, TR m < 5 / 6) ∧
      ((3 : ℕ) : ℝ) = 1 / (5 / 6 - TR (({2, 3} : Finset ℕ).card - 1)) := by
  have hc : ({2, 3} : Finset ℕ).card = 2 := by decide
  refine ⟨by norm_num, fun m hm => ?_, ?_⟩
  · rw [hc] at hm
    interval_cases m
    · rw [TR0]; norm_num
    · rw [TR1]; norm_num
  · rw [hc, show (2 : ℕ) - 1 = 1 by rfl, TR1]; norm_num

end Erdos307
