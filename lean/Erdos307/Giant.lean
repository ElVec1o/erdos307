import Erdos307.ThreePrimes
import Erdos307.GiantTable

/-!
# A member with few primes

`prop:giant`. Let `(a, b)` be a two-cycle, `A ∈ {a, b}` one member, `k = ω(A)`.
(a) If `k = 2` then `|U| ≥ 1414`; if `k = 3` then `|U| ≥ 70`.
(b) If `A` is odd and `k = 3, 4, 5, 6, 7` then `|U| ≥ 686, 132, 84, 69, 63`.

Proof (the paper's, with `δ = 10⁻⁸` in place of `10⁻¹²`). The barrier
(`erdos307_barrier_closed`: `(∏P)² ≥ 4·10¹¹²`) and `k ≤ 7` give a largest prime `g > 10⁸`. With
`S = P ∖ {g}` and `x = σ(S) ≤ y₀`, the `|U| - 1` primes of `S ∪ Q` have mass
`x + 1/σ(A) > x + 1/(x + δ) ≥ Y + 1/Y - δ`, `Y = y₀ + δ ≤ 1` (`giant_mass`; `y ↦ y + 1/y` is
decreasing on `(0, 1]`). On the other side, `|U| - 1 ≤ N - 2` primes have mass at most
`S_L/10¹² - c_L/L + (N - 2)/L` with `L` the `(N-1)`-th prime (`mass_le_acc`, `GiantTable.lean`),
which is the paper's `T_{N-2}` up to `1412·10⁻¹²`; the seven comparisons are `norm_num` on the
kernel-computed `(S_L, c_L)`. `y₀` is `1/2`, `5/6`, or the sum of the reciprocals of the `k - 1`
smallest odd primes (`recip_le_first_pred`). GP margins (`Y + 1/Y - δ` minus the bound):
1414: 6.4e-5; 70: 1.7e-3; 686: 1.8e-4; 132: 1.2e-3; 84: 2.2e-3; 69: 1.3e-4; 63: 1.0e-3.

Paper: Proposition `prop:giant`.
-/

namespace Erdos307

open Finset

/-! ### The seven numerical comparisons -/

/-- The right-hand side `Y + 1/Y - δ`. -/
def giantRhs (y0 : ℚ) : ℚ := (y0 + 1 / 10 ^ 8) + 1 / (y0 + 1 / 10 ^ 8) - 1 / 10 ^ 8

theorem giant_num_a2 : ((accFrom 0 11789 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 11789 (0, 0)).2 : ℚ) / ((11789 : ℕ) : ℚ) + ((1414 - 2 : ℕ) : ℚ) / ((11789 : ℕ) : ℚ)
      < giantRhs (1 / 2) := by
  rw [acc_values.2.2.2.2.2.2]; unfold giantRhs; norm_num

theorem giant_num_a3 : ((accFrom 0 347 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 347 (0, 0)).2 : ℚ) / ((347 : ℕ) : ℚ) + ((70 - 2 : ℕ) : ℚ) / ((347 : ℕ) : ℚ)
      < giantRhs (1 / 2 + 1 / 3) := by
  rw [acc_values.2.2.1]; unfold giantRhs; norm_num

theorem giant_num_b3 : ((accFrom 0 5119 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 5119 (0, 0)).2 : ℚ) / ((5119 : ℕ) : ℚ) + ((686 - 2 : ℕ) : ℚ) / ((5119 : ℕ) : ℚ)
      < giantRhs (1 / 3 + 1 / 5) := by
  rw [acc_values.2.2.2.2.2.1]; unfold giantRhs; norm_num

theorem giant_num_b4 : ((accFrom 0 739 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 739 (0, 0)).2 : ℚ) / ((739 : ℕ) : ℚ) + ((132 - 2 : ℕ) : ℚ) / ((739 : ℕ) : ℚ)
      < giantRhs (1 / 3 + 1 / 5 + 1 / 7) := by
  rw [acc_values.2.2.2.2.1]; unfold giantRhs; norm_num

theorem giant_num_b5 : ((accFrom 0 431 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 431 (0, 0)).2 : ℚ) / ((431 : ℕ) : ℚ) + ((84 - 2 : ℕ) : ℚ) / ((431 : ℕ) : ℚ)
      < giantRhs (1 / 3 + 1 / 5 + 1 / 7 + 1 / 11) := by
  rw [acc_values.2.2.2.1]; unfold giantRhs; norm_num

theorem giant_num_b6 : ((accFrom 0 337 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 337 (0, 0)).2 : ℚ) / ((337 : ℕ) : ℚ) + ((69 - 2 : ℕ) : ℚ) / ((337 : ℕ) : ℚ)
      < giantRhs (1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13) := by
  rw [acc_values.2.1]; unfold giantRhs; norm_num

theorem giant_num_b7 : ((accFrom 0 293 (0, 0)).1 : ℚ) / 10 ^ 12 -
    ((accFrom 0 293 (0, 0)).2 : ℚ) / ((293 : ℕ) : ℚ) + ((63 - 2 : ℕ) : ℚ) / ((293 : ℕ) : ℚ)
      < giantRhs (1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) := by
  rw [acc_values.1]; unfold giantRhs; norm_num

/-! ### The mass inequality -/

/-- The `|U| - 1` primes of `(P ∖ {g}) ∪ Q` have mass at least `Y + 1/Y - δ`. -/
theorem giant_mass {P Q : Finset ℕ} (hs : Sol P Q) (hk : P.card ≤ 7) {y0 : ℚ}
    (hy1 : y0 + 1 / 10 ^ 8 ≤ 1) (hx : ∀ g ∈ P, mass (P.erase g) ≤ y0) :
    ∃ V : Finset ℕ, (∀ v ∈ V, v.Prime) ∧ V.card + 1 = (P ∪ Q).card ∧
      giantRhs y0 ≤ mass V := by
  obtain ⟨hdisj, -, -⟩ := hs.structure
  have hP := hs.1
  have hQ := hs.2.1
  have heq := hs.2.2
  have hQne : Q.Nonempty := by
    rcases Q.eq_empty_or_nonempty with he | hne
    · rw [he] at heq; simp at heq
    · exact hne
  have hPne : P.Nonempty := by
    rcases P.eq_empty_or_nonempty with he | hne
    · rw [he] at heq; simp at heq
    · exact hne
  have hbar := erdos307_barrier_closed hP hQ hQne heq
  set g := P.max' hPne with hgdef
  have hgP : g ∈ P := Finset.max'_mem P hPne
  have hgle : ∀ x ∈ P, x ≤ g := fun x hx => Finset.le_max' P x hx
  have hg8 : 10 ^ 8 < g := by
    by_contra hle
    push Not at hle
    have hd : dprod P ≤ g ^ P.card := by
      unfold dprod; exact Finset.prod_le_pow_card P (fun x => x) g hgle
    have hg1 : 1 ≤ g := (hP g hgP).one_lt.le
    have hd' : dprod P ≤ 10 ^ 56 :=
      le_trans hd (le_trans (Nat.pow_le_pow_right hg1 hk)
        (le_trans (Nat.pow_le_pow_left hle 7) (by norm_num)))
    have : (dprod P : ℚ) ≤ 10 ^ 56 := by exact_mod_cast hd'
    have h0 : (0 : ℚ) ≤ dprod P := by positivity
    nlinarith
  set S := P.erase g with hSdef
  have hSP : ∀ x ∈ S, x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
  have hdSQ : Disjoint S Q := Finset.disjoint_of_subset_left (fun x hx => hSP x hx) hdisj
  refine ⟨S ∪ Q, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hP v (hSP v h)
    · exact hQ v h
  · rw [Finset.card_union_of_disjoint hdSQ, Finset.card_union_of_disjoint hdisj, hSdef,
      Finset.card_erase_of_mem hgP]
    have : 1 ≤ P.card := Finset.card_pos.mpr hPne
    omega
  · have hxS := hx g hgP
    have hS0 : 0 ≤ mass S := Finset.sum_nonneg (fun p _ => by positivity)
    have hmP : mass P = mass S + (g : ℚ)⁻¹ := by rw [hSdef, mass_erase hgP]; ring
    have hgq : (0 : ℚ) < (g : ℚ)⁻¹ := by
      have : (0 : ℚ) < g := by exact_mod_cast (by omega : 0 < g)
      positivity
    have hδ : (g : ℚ)⁻¹ < 1 / 10 ^ 8 := by
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hg8)
    have hmPpos : 0 < mass P := by rw [hmP]; positivity
    have hm : mass P * mass Q = 1 := heq
    have hQe : mass Q = 1 / mass P := by
      rw [eq_div_iff hmPpos.ne']; linarith
    set y := mass S + 1 / 10 ^ 8 with hy
    have hy0 : 0 < y := by positivity
    have hmQ : 1 / y < mass Q := by
      rw [hQe]; apply one_div_lt_one_div_of_lt hmPpos; rw [hmP]; linarith
    set Y := y0 + 1 / 10 ^ 8 with hYdef
    have hyY : y ≤ Y := by rw [hy, hYdef]; linarith
    have hY0 : 0 < Y := lt_of_lt_of_le hy0 hyY
    set z := 1 / Y with hz
    have hYz : Y * z = 1 := by rw [hz]; field_simp
    have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ hY0]; linarith
    have hdec : z + Y - y ≤ 1 / y := by
      rw [le_div_iff₀ hy0]
      nlinarith [mul_nonneg (sub_nonneg.2 hyY) (by linarith : (0 : ℚ) ≤ z - y)]
    have hVm : mass (S ∪ Q) = mass S + mass Q := by
      unfold mass; exact Finset.sum_union hdSQ
    unfold giantRhs
    rw [hVm]
    have : (y0 + 1 / 10 ^ 8) + 1 / (y0 + 1 / 10 ^ 8) - 1 / 10 ^ 8 = Y + z - 1 / 10 ^ 8 := by
      rw [hz, hYdef]
    rw [this]
    linarith

/-- The assembly: the mass inequality against one table comparison. -/
theorem giant_of {P Q : Finset ℕ} (hs : Sol P Q) (hk : P.card ≤ 7) {y0 : ℚ}
    (hy1 : y0 + 1 / 10 ^ 8 ≤ 1) (hx : ∀ g ∈ P, mass (P.erase g) ≤ y0) {N L : ℕ}
    (hL0 : 0 < L)
    (hnum : ((accFrom 0 L (0, 0)).1 : ℚ) / 10 ^ 12 - ((accFrom 0 L (0, 0)).2 : ℚ) / L +
      ((N - 2 : ℕ) : ℚ) / (L : ℚ) < giantRhs y0) : N ≤ (P ∪ Q).card := by
  obtain ⟨V, hV, hVc, hVm⟩ := giant_mass hs hk hy1 hx
  by_contra hlt
  push Not at hlt
  have hup := mass_le_acc hL0 hV
  have hc : (V.card : ℚ) ≤ ((N - 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : V.card ≤ N - 2)
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL0
  have : (V.card : ℚ) / L ≤ ((N - 2 : ℕ) : ℚ) / L := div_le_div_of_nonneg_right hc hLq.le
  linarith

/-! ### The bounds on `x = σ(S)` -/

lemma mass_le_first_primes_card {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : S.card = m) :
    mass S ≤ ∑ i ∈ Finset.range m, ((Nat.nth Nat.Prime i : ℚ))⁻¹ := by
  rw [← hm]; exact recipSum_le_first_primes hS

/-- Odd primes. -/
def oddPrime (x : ℕ) : Prop := x.Prime ∧ x ≠ 2

instance : DecidablePred oddPrime := fun x => by unfold oddPrime; infer_instance

lemma oddPrime_infinite : (setOf oddPrime).Infinite := by
  refine (Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)).mono ?_
  rintro x ⟨hp, hn⟩
  exact ⟨hp, hn⟩

set_option maxRecDepth 10000 in
lemma nth_oddPrime :
    Nat.nth oddPrime 0 = 3 ∧ Nat.nth oddPrime 1 = 5 ∧ Nat.nth oddPrime 2 = 7 ∧
      Nat.nth oddPrime 3 = 11 ∧ Nat.nth oddPrime 4 = 13 ∧ Nat.nth oddPrime 5 = 17 := by
  have e : ∀ n k : ℕ, oddPrime n → Nat.count oddPrime n = k → Nat.nth oddPrime k = n :=
    fun n k hn hk => hk ▸ Nat.nth_count hn
  refine ⟨e 3 0 (by decide) (by decide), e 5 1 (by decide) (by decide),
    e 7 2 (by decide) (by decide), e 11 3 (by decide) (by decide),
    e 13 4 (by decide) (by decide), e 17 5 (by decide) (by decide)⟩

lemma mass_le_first_odd {S : Finset ℕ} (hS : ∀ p ∈ S, oddPrime p) {m : ℕ} (hm : S.card = m) :
    mass S ≤ ∑ i ∈ Finset.range m, ((Nat.nth oddPrime i : ℚ))⁻¹ := by
  rw [← hm]
  exact recip_le_first_pred oddPrime_infinite (fun x hx => hx.1.pos) hS

/-! ### The proposition -/

/-- **`prop:giant` (a), `k = 2`.** -/
theorem giant_a2 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (hk : P.card = 2) :
    1414 ≤ (P ∪ Q).card := by
  refine giant_of (y0 := 1 / 2) ⟨hP, hQ, heq⟩ (by omega) (by norm_num) ?_ (by norm_num)
    giant_num_a2
  intro g hg
  have := mass_le_first_primes_card (S := P.erase g)
    (fun x hx => hP x (Finset.mem_of_mem_erase hx)) (by rw [Finset.card_erase_of_mem hg, hk])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, np0] at this
  norm_num at this ⊢; linarith

/-- **`prop:giant` (a), `k = 3`.** -/
theorem giant_a3 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (hk : P.card = 3) :
    70 ≤ (P ∪ Q).card := by
  refine giant_of (y0 := 1 / 2 + 1 / 3) ⟨hP, hQ, heq⟩ (by omega) (by norm_num) ?_ (by norm_num)
    giant_num_a3
  intro g hg
  have := mass_le_first_primes_card (S := P.erase g)
    (fun x hx => hP x (Finset.mem_of_mem_erase hx)) (by rw [Finset.card_erase_of_mem hg, hk])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, np0, np1] at this
  norm_num at this ⊢; linarith

/-- The odd-member bound on `x`, for `|P| = m + 1`. -/
lemma giant_odd_x {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∉ P) {m : ℕ}
    (hk : P.card = m + 1) :
    ∀ g ∈ P, mass (P.erase g) ≤ ∑ i ∈ Finset.range m, ((Nat.nth oddPrime i : ℚ))⁻¹ := by
  intro g hg
  refine mass_le_first_odd (fun x hx => ⟨hP x (Finset.mem_of_mem_erase hx), fun h =>
    h2 (h ▸ Finset.mem_of_mem_erase hx)⟩) ?_
  rw [Finset.card_erase_of_mem hg, hk]; rfl

/-- **`prop:giant` (b).** An odd member with `k = 3, …, 7` primes forces
`|U| ≥ 686, 132, 84, 69, 63`. -/
theorem giant_b {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (h2 : 2 ∉ P) :
    (P.card = 3 → 686 ≤ (P ∪ Q).card) ∧ (P.card = 4 → 132 ≤ (P ∪ Q).card) ∧
      (P.card = 5 → 84 ≤ (P ∪ Q).card) ∧ (P.card = 6 → 69 ≤ (P ∪ Q).card) ∧
      (P.card = 7 → 63 ≤ (P ∪ Q).card) := by
  have hs : Sol P Q := ⟨hP, hQ, heq⟩
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := nth_oddPrime
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · refine giant_of (y0 := 1 / 3 + 1 / 5) hs (by omega) (by norm_num) ?_ (by norm_num)
      giant_num_b3
    intro g hg
    have := giant_odd_x hP h2 (m := 2) hk g hg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1] at this
    norm_num at this ⊢; linarith
  · refine giant_of (y0 := 1 / 3 + 1 / 5 + 1 / 7) hs (by omega) (by norm_num) ?_ (by norm_num)
      giant_num_b4
    intro g hg
    have := giant_odd_x hP h2 (m := 3) hk g hg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2] at this
    norm_num at this ⊢; linarith
  · refine giant_of (y0 := 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11) hs (by omega) (by norm_num) ?_
      (by norm_num) giant_num_b5
    intro g hg
    have := giant_odd_x hP h2 (m := 4) hk g hg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3] at this
    norm_num at this ⊢; linarith
  · refine giant_of (y0 := 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13) hs (by omega) (by norm_num) ?_
      (by norm_num) giant_num_b6
    intro g hg
    have := giant_odd_x hP h2 (m := 5) hk g hg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4] at this
    norm_num at this ⊢; linarith
  · refine giant_of (y0 := 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) hs (by omega)
      (by norm_num) ?_ (by norm_num) giant_num_b7
    intro g hg
    have := giant_odd_x hP h2 (m := 6) hk g hg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5] at this
    norm_num at this ⊢; linarith

end Erdos307
