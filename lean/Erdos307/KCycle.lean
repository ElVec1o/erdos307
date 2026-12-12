import Erdos307.MassLevels
import Erdos307.SolutionCorollaries
import Erdos307.Pythagorean
import Erdos307.EmptyTestSharp
import Erdos307.Dictionary

/-!
# The k-cycle mass lemma: `prop:kuniform`, `cor:sweepperiod`, `prop:twoparam`, `prop:growth`,
# `cor:growthscale`

The model. `D : ℕ → ℕ` is any function that is the arithmetic derivative on squarefree numbers
(`DerivOnSquarefree D`: `D (∏ S) = ∑_{p ∈ S} ∏S/p` for every finite set `S` of primes); `ad` is one.
A cycle of period `k` with squarefree members is `a : ℕ → ℕ` with `a (i+1) = D (a i)` for all `i`,
`a k = a 0` and `a i` squarefree for `i < k` (`SqfCycle`); its union support is
`cycSupp k a = ⋃_{i<k} supp(a i)`. An orbit segment `a_0 → … → a_L` is `a (i+1) = D (a i)` for
`i < L` with `a i` squarefree for `i ≤ L`, and `cycSupp L a = ⋃_{i<L} supp(a i)`.

The mass lemma (the one reusable piece): if each prime of the union support divides at most `m`
members of a family, then `∑ σ(aᵢ) ≤ m · ∑_{p∈U} 1/p` (`sum_sig_le`); for a cycle a prime occupies an
independent set of `C_k`, so `m = ⌊k/2⌋` (`cycle_indep_card`), and for a path `m = ⌈L/2⌉ = (L+1)/2`
(`path_indep_card`). Consecutive members are coprime by rigidity (`coprime_deriv`).

* `kuniform_full` (`prop:kuniform`): `∑_{p∈U} 1/p ≥ k/⌊k/2⌋`; `|U| ≥ m(k)` and `∏U ≥ Π_{m(k)}` for the
  least `m(k)` with `T_{m(k)} ≥ k/⌊k/2⌋` (stated for every `m` all of whose predecessors have
  `T_j < k/⌊k/2⌋`, which includes `m(k)`); `k/⌊k/2⌋ ≥ 2` with equality iff `k` is even;
  `|U| ≥ 59` and `∏U > 8.77·10^112`. The hypothesis `a_i ≠ a_{i+1}` of the paper is not needed.
* `sweepperiod` (`cor:sweepperiod`): members `≤ X` give `k ≥ log₁₀Π₅₉ / log₁₀X`, and
  `112.94 < log₁₀Π₅₉ < 112.95`.
* `twoparam` (`prop:twoparam`): with `min U ≥ P` and `M` the least `m` such that the `m` smallest primes
  `≥ P` have reciprocal sum `≥ k/⌊k/2⌋`: `|U| ≥ M` and `∏U ≥` the product of those `M` primes.
* `growth_full` (`prop:growth`): `∑_{p∈U} 1/p ≥ (L/⌈L/2⌉) G^{1/L}`, `G ≤ (⌈L/2⌉/L · T_{|U|})^L`, and
  `G^{1/L} ≤ T_{|U|}/2` for even `L`.
* `growthscale_gen`, `growthscale_even` (`cor:growthscale`): the printed statement, with `n(2g)`, is
  proved for EVEN `L`. For odd `L` the printed bound does not follow and is false at `L = 1`
  (`a_0 = 210 → a_1 = 247 = 13·19`, `g = 247/210`, `X = 247`: `log₂X = 7.95` while
  `n(2g) = 456` (gp) gives `√(n(2g) log₂g) = 10.33`; any `n(2g) > 270` suffices); the general form proved is `n(L g/⌈L/2⌉)`.

Paper: Proposition `prop:kuniform`, Corollary `cor:sweepperiod`, Proposition `prop:twoparam`,
Proposition `prop:growth`, Corollary `cor:growthscale`.
-/

namespace Erdos307

namespace KCycle

open Finset

/-! ### Independent sets of the cycle and of the path -/

lemma succ_mod_eq {i k : ℕ} (h : i < k) : (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- An independent set of the cycle `C_k` (no `i` and `i+1 mod k` both in `S`) has `2|S| ≤ k`. -/
theorem cycle_indep_card {k : ℕ} {S : Finset ℕ} (hS : S ⊆ range k)
    (hind : ∀ i ∈ S, (i + 1) % k ∉ S) : 2 * S.card ≤ k := by
  have hinj : Set.InjOn (fun i => (i + 1) % k) (S : Set ℕ) := by
    intro i hi j hj e
    have hi' := mem_range.mp (hS hi)
    have hj' := mem_range.mp (hS hj)
    dsimp only at e
    rw [succ_mod_eq hi', succ_mod_eq hj'] at e
    split_ifs at e <;> omega
  have hdisj : Disjoint S (S.image (fun i => (i + 1) % k)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
    exact hind i hi hx
  have hsub : S ∪ S.image (fun i => (i + 1) % k) ⊆ range k := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hS h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hi' := mem_range.mp (hS hi)
      exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_range] at h1
  omega

/-- An independent set of the path on `0, …, L-1` has `2|S| ≤ L + 1`, i.e. `|S| ≤ ⌈L/2⌉`. -/
theorem path_indep_card {L : ℕ} {S : Finset ℕ} (hS : S ⊆ range L)
    (hind : ∀ i ∈ S, i + 1 ∉ S) : 2 * S.card ≤ L + 1 := by
  have hdisj : Disjoint S (S.image (fun i => i + 1)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
    exact hind i hi hx
  have hsub : S ∪ S.image (fun i => i + 1) ⊆ range (L + 1) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · have := mem_range.mp (hS h); exact mem_range.mpr (by omega)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := mem_range.mp (hS hi); exact mem_range.mpr (by omega)
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective 1),
    card_range] at h1
  omega

/-! ### Masses and rigidity -/

/-- `σ(n) = ∑_{p ∣ n} 1/p` over the reals. -/
noncomputable def sig (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, ((p : ℕ) : ℝ)⁻¹

/-- For squarefree `n`, `D(n)/n = σ(n)`. -/
lemma mass_eq {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {n : ℕ} (hn : Squarefree n) :
    (D n : ℝ) / n = sig n := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have e : dprod n.primeFactors = n := dprod_primeFactors hn
  have hDn : D n = csum n.primeFactors := by rw [← hD _ hP, e]
  have hq := recipSum_eq n.primeFactors hP
  rw [e, ← hDn] at hq
  have h2 : ((∑ p ∈ n.primeFactors, (p : ℚ)⁻¹ : ℚ) : ℝ) = (((D n : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
    rw [hq]
  push_cast at h2
  unfold sig
  exact h2.symm

/-- Rigidity: a squarefree `n` is coprime to `D n`. -/
lemma coprime_deriv {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {n : ℕ} (hn : Squarefree n) :
    Nat.Coprime n (D n) := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have e : dprod n.primeFactors = n := dprod_primeFactors hn
  have hDn : D n = csum n.primeFactors := by rw [← hD _ hP, e]
  have h := rigidity_coprime n.primeFactors hP
  rw [e, ← hDn] at h
  exact h.symm

lemma not_mem_both {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {n p : ℕ} (hn : Squarefree n)
    (h1 : p ∈ n.primeFactors) (h2 : p ∈ (D n).primeFactors) : False := by
  have hc := coprime_deriv hD hn
  have hp := Nat.prime_of_mem_primeFactors h1
  have hd : p ∣ Nat.gcd n (D n) :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2)
  rw [hc.gcd_eq_one] at hd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Telescoping. -/
lemma prod_ratio (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i ≤ n, a i ≠ 0) :
    ∏ i ∈ range n, ((a (i + 1) : ℝ) / a i) = (a n : ℝ) / a 0 := by
  induction n with
  | zero =>
    have h0 : (a 0 : ℝ) ≠ 0 := by exact_mod_cast ha 0 le_rfl
    rw [prod_range_zero, div_self h0]
  | succ n ih =>
    rw [prod_range_succ, ih (fun i hi => ha i (by omega))]
    have hn : (a n : ℝ) ≠ 0 := by exact_mod_cast ha n (by omega)
    rw [div_mul_div_comm, mul_comm (a 0 : ℝ) (a n : ℝ), mul_div_mul_left _ _ hn]

/-- The union support of `a 0, …, a (n-1)`. -/
def cycSupp (n : ℕ) (a : ℕ → ℕ) : Finset ℕ := (range n).biUnion fun i => (a i).primeFactors

lemma cycSupp_prime {n : ℕ} {a : ℕ → ℕ} : ∀ p ∈ cycSupp n a, p.Prime := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hi

/-- **The mass lemma.** If each prime of the union support divides at most `m` members of the
family, then `∑ σ(aᵢ) ≤ m · ∑_{p∈U} 1/p`. -/
theorem sum_sig_le (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ)
    (hm : ∀ p ∈ s.biUnion (fun i => (a i).primeFactors),
      (s.filter (fun i => p ∈ (a i).primeFactors)).card ≤ m) :
    ∑ i ∈ s, sig (a i) ≤ m * ∑ p ∈ s.biUnion (fun i => (a i).primeFactors), ((p : ℕ) : ℝ)⁻¹ := by
  have h1 : ∀ i ∈ s, sig (a i) = ∑ p ∈ s.biUnion (fun i => (a i).primeFactors),
      if p ∈ (a i).primeFactors then ((p : ℕ) : ℝ)⁻¹ else 0 := by
    intro i hi
    rw [← sum_filter, sig]
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · intro hp; exact ⟨mem_biUnion.mpr ⟨i, hi, hp⟩, hp⟩
    · intro hp; exact hp.2
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hinv : (0 : ℝ) ≤ ((p : ℕ) : ℝ)⁻¹ := by positivity
  have hc : ((s.filter (fun i => p ∈ (a i).primeFactors)).card : ℝ) ≤ m := by
    exact_mod_cast hm p hp
  exact mul_le_mul_of_nonneg_right hc hinv

/-! ### Cycles -/

/-- A cycle of `D` of period `k` with squarefree members. -/
structure SqfCycle (D : ℕ → ℕ) (k : ℕ) (a : ℕ → ℕ) : Prop where
  step : ∀ i, a (i + 1) = D (a i)
  per : a k = a 0
  sqf : ∀ i < k, Squarefree (a i)

lemma SqfCycle.add_k {D : ℕ → ℕ} {k : ℕ} {a : ℕ → ℕ} (h : SqfCycle D k a) :
    ∀ i, a (i + k) = a i := by
  intro i
  induction i with
  | zero => simpa using h.per
  | succ n ih => rw [show n + 1 + k = (n + k) + 1 by omega, h.step, ih, ← h.step]

lemma SqfCycle.mod {D : ℕ → ℕ} {k : ℕ} {a : ℕ → ℕ} (h : SqfCycle D k a) :
    ∀ i, a i = a (i % k) := by
  have key : ∀ q r, a (r + k * q) = a r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [show r + k * (q + 1) = (r + k * q) + k by ring, h.add_k, ih]
  intro i
  conv_lhs => rw [← Nat.mod_add_div i k]
  exact key _ _

lemma SqfCycle.sqf_all {D : ℕ → ℕ} {k : ℕ} {a : ℕ → ℕ} (h : SqfCycle D k a) (hk : 0 < k) :
    ∀ i, Squarefree (a i) := by
  intro i
  rw [h.mod i]
  exact h.sqf _ (Nat.mod_lt _ hk)

/-- **The mass of a squarefree cycle.** `∑_{p∈U} 1/p ≥ k/⌊k/2⌋`. -/
theorem kuniform_mass {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℕ → ℕ} (h : SqfCycle D k a) :
    (k : ℝ) / ((k / 2 : ℕ) : ℝ) ≤ ∑ p ∈ cycSupp k a, ((p : ℕ) : ℝ)⁻¹ := by
  have hk0 : 0 < k := by omega
  have hsq := h.sqf_all hk0
  have hne : ∀ i, a i ≠ 0 := fun i => (hsq i).ne_zero
  have hmult : ∀ p ∈ (range k).biUnion (fun i => (a i).primeFactors),
      ((range k).filter (fun i => p ∈ (a i).primeFactors)).card ≤ k / 2 := by
    intro p _
    have := cycle_indep_card (k := k) (S := (range k).filter (fun i => p ∈ (a i).primeFactors))
      (filter_subset _ _) (by
        intro i hi hi'
        rw [mem_filter] at hi hi'
        have e : a ((i + 1) % k) = D (a i) := by rw [← h.mod, h.step]
        rw [e] at hi'
        exact not_mem_both hD (hsq i) hi.2 hi'.2)
    omega
  have hsum := sum_sig_le (range k) a (k / 2) hmult
  have hsig : ∀ i, sig (a i) = (a (i + 1) : ℝ) / a i := by
    intro i
    rw [h.step]
    exact (mass_eq hD (hsq i)).symm
  have hpos : ∀ i ∈ range k, 0 < sig (a i) := by
    intro i _
    rw [hsig]
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero (hne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (hne _))
  have hprod : ∏ i ∈ range k, sig (a i) = 1 := by
    rw [prod_congr rfl (fun i _ => hsig i), prod_ratio a k (fun i _ => hne i), h.per, div_self]
    exact_mod_cast hne 0
  have hamgm := sum_ge_card_of_prod_eq_one (range k) (fun i => sig (a i)) hpos hprod
  rw [card_range] at hamgm
  have hm : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k / 2 by omega)
  exact Dictionary.uniform_from_multiplicity hm hamgm hsum

lemma TR_mono {m n : ℕ} (h : m ≤ n) : TR m ≤ TR n := by
  unfold TR
  apply sum_le_sum_of_subset_of_nonneg (by intro x hx; rw [mem_range] at hx ⊢; omega)
  intro i _ _; positivity

/-- The constant `c(k) = k/⌊k/2⌋` is at least `2`, with equality exactly for even `k`. -/
theorem ck_ge_two {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) ≤ (k : ℝ) / ((k / 2 : ℕ) : ℝ) ∧ ((k : ℝ) / ((k / 2 : ℕ) : ℝ) = 2 ↔ Even k) := by
  have hm : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k / 2 by omega)
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hm]
    have : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [div_eq_iff hm.ne']
    have e : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) ↔ k = 2 * (k / 2) := by
      constructor
      · intro h1; exact_mod_cast h1
      · intro h1; exact_mod_cast h1
    rw [e, Nat.even_iff]
    omega

/-- **`prop:kuniform`.** For a cycle of period `k ≥ 2` with squarefree members and union support
`U`: `∑_{p∈U} 1/p ≥ k/⌊k/2⌋`; for every `m` with `T_j < k/⌊k/2⌋` for all `j < m` (in particular the
least `m(k)` with `T_{m(k)} ≥ k/⌊k/2⌋`), `|U| ≥ m` and `∏U ≥ Π_m`; `k/⌊k/2⌋ ≥ 2` with equality
exactly for even `k`; `|U| ≥ 59` and `∏U > 8.77·10^112`. -/
theorem kuniform_full {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℕ → ℕ} (h : SqfCycle D k a) :
    (k : ℝ) / ((k / 2 : ℕ) : ℝ) ≤ ∑ p ∈ cycSupp k a, ((p : ℕ) : ℝ)⁻¹ ∧
      (∀ m : ℕ, (∀ j < m, TR j < (k : ℝ) / ((k / 2 : ℕ) : ℝ)) →
        m ≤ (cycSupp k a).card ∧
          (∏ i ∈ range m, (Nat.nth Nat.Prime i : ℚ)) ≤ (dprod (cycSupp k a) : ℚ)) ∧
      ((2 : ℝ) ≤ (k : ℝ) / ((k / 2 : ℕ) : ℝ) ∧ ((k : ℝ) / ((k / 2 : ℕ) : ℝ) = 2 ↔ Even k)) ∧
      59 ≤ (cycSupp k a).card ∧ (877 * 10 ^ 110 : ℚ) < (dprod (cycSupp k a) : ℚ) := by
  have hU := cycSupp_prime (n := k) (a := a)
  have hmass := kuniform_mass hD hk h
  have hT := recipR_le_TR hU
  have hc2 := ck_ge_two hk
  refine ⟨hmass, ?_, hc2, ?_⟩
  · intro m hm
    have hcard : m ≤ (cycSupp k a).card := by
      by_contra hlt
      push Not at hlt
      have := hm _ hlt
      linarith
    exact ⟨hcard, dprod_ge_first hU hcard⟩
  · have h2 : (2 : ℝ) ≤ ∑ p ∈ cycSupp k a, ((p : ℕ) : ℝ)⁻¹ := le_trans hc2.1 hmass
    have hcast : ((∑ p ∈ cycSupp k a, (p : ℚ)⁻¹ : ℚ) : ℝ) = ∑ p ∈ cycSupp k a, ((p : ℕ) : ℝ)⁻¹ := by
      push_cast; rfl
    have hQ : (2 : ℚ) ≤ ∑ p ∈ cycSupp k a, (p : ℚ)⁻¹ := by
      have : ((2 : ℚ) : ℝ) ≤ ((∑ p ∈ cycSupp k a, (p : ℚ)⁻¹ : ℚ) : ℝ) := by
        rw [hcast]; push_cast; linarith
      exact_mod_cast this
    have hc := card_ge_59_of_recipSum_ge_two hU hQ
    have hP := dprod_ge_first hU hc
    rw [prod_first59] at hP
    have : (877 * 10 ^ 110 : ℚ) < (P59 : ℚ) := by unfold P59; norm_num
    exact ⟨hc, lt_of_lt_of_le this hP⟩

/-! ### `cor:sweepperiod` -/

set_option exponentiation.threshold 6000 in
/-- **`cor:sweepperiod`.** A cycle of period `k ≥ 2` with squarefree members, each at most `X`, has
`k ≥ log₁₀Π₅₉ / log₁₀X`, and `112.94 < log₁₀Π₅₉ < 112.95`. -/
theorem sweepperiod {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℕ → ℕ} (h : SqfCycle D k a) {X : ℝ} (hX : ∀ i < k, (a i : ℝ) ≤ X) :
    Real.logb 10 (P59 : ℝ) / Real.logb 10 X ≤ k ∧
      (112.94 : ℝ) < Real.logb 10 (P59 : ℝ) ∧ Real.logb 10 (P59 : ℝ) < 112.95 := by
  have hk0 : 0 < k := by omega
  have hU := cycSupp_prime (n := k) (a := a)
  obtain ⟨-, -, -, -, hgt⟩ := kuniform_full hD hk h
  have hPU : (P59 : ℚ) ≤ (dprod (cycSupp k a) : ℚ) := by
    have hc := (kuniform_full hD hk h).2.2.2.1
    have hP := dprod_ge_first hU hc
    rwa [prod_first59] at hP
  have hne : ∀ i, a i ≠ 0 := fun i => (h.sqf_all hk0 i).ne_zero
  have hdvd : dprod (cycSupp k a) ∣ ∏ i ∈ range k, a i := by
    unfold dprod
    apply Finset.prod_primes_dvd
    · intro p hp; exact (hU p hp).prime
    · intro p hp
      obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
      exact (Nat.dvd_of_mem_primeFactors hpi).trans (dvd_prod_of_mem _ hi)
  have hprodpos : 0 < ∏ i ∈ range k, a i := prod_pos (fun i _ => Nat.pos_of_ne_zero (hne i))
  have hle : dprod (cycSupp k a) ≤ ∏ i ∈ range k, a i := Nat.le_of_dvd hprodpos hdvd
  have hXk : ((∏ i ∈ range k, a i : ℕ) : ℝ) ≤ X ^ k := by
    push_cast
    calc ∏ i ∈ range k, (a i : ℝ) ≤ ∏ _i ∈ range k, X :=
          prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i hi => hX i (mem_range.mp hi))
      _ = X ^ k := by rw [prod_const, card_range]
  have hPX : (P59 : ℝ) ≤ X ^ k := by
    have h1 : ((P59 : ℚ) : ℝ) ≤ ((dprod (cycSupp k a) : ℚ) : ℝ) := by exact_mod_cast hPU
    have h2 : ((dprod (cycSupp k a) : ℕ) : ℝ) ≤ ((∏ i ∈ range k, a i : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at h1 h2 hXk ⊢
    linarith
  have hP1 : (1 : ℝ) < (P59 : ℝ) := by unfold P59; norm_num
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg _) (hX 0 hk0)
  have hX1 : 1 < X := by
    by_contra hc
    push Not at hc
    have : X ^ k ≤ 1 := pow_le_one₀ hX0 hc
    linarith
  have hl10 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.logb 10 X := Real.logb_pos (by norm_num) hX1
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hlogX]
    have := Real.logb_le_logb_of_le (b := 10) (by norm_num) (by linarith) hPX
    rw [Real.logb_pow] at this
    linarith
  · have hbig : ((10 ^ 5647 : ℕ) : ℝ) < ((P59 ^ 50 : ℕ) : ℝ) := by
      have : 10 ^ 5647 < P59 ^ 50 := by unfold P59; norm_num
      exact_mod_cast this
    have hl := Real.log_lt_log (by positivity) hbig
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
    rw [Real.logb, lt_div_iff₀ hl10]
    push_cast at hl
    linarith
  · have hbig : ((P59 ^ 20 : ℕ) : ℝ) < ((10 ^ 2259 : ℕ) : ℝ) := by
      have : P59 ^ 20 < 10 ^ 2259 := by unfold P59; norm_num
      exact_mod_cast this
    have hl := Real.log_lt_log (Nat.cast_pos.mpr (pow_pos (by unfold P59; norm_num) 20)) hbig
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
    rw [Real.logb, div_lt_iff₀ hl10]
    push_cast at hl
    linarith

/-! ### `prop:twoparam`: the smallest primes `≥ P` are extremal -/

lemma infinite_primes_ge (P : ℕ) : (setOf fun p => p.Prime ∧ P ≤ p).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max P (B + 1))
  have h1 : p ≤ B := hB (show p.Prime ∧ P ≤ p from ⟨hp2, le_trans (le_max_left _ _) hp1⟩)
  have h2 := le_trans (le_max_right P (B + 1)) hp1
  omega

/-- The crux of extremality for an arbitrary infinite predicate. -/
lemma nth_le_orderEmb' {Q : ℕ → Prop} [DecidablePred Q] (hinf : (setOf Q).Infinite)
    {U : Finset ℕ} (hU : ∀ p ∈ U, Q p) (i : Fin U.card) :
    Nat.nth Q (i : ℕ) ≤ U.orderEmbOfFin rfl i := by
  set e := U.orderEmbOfFin rfl with he
  have hq : Q (e i) := hU _ (Finset.orderEmbOfFin_mem U rfl i)
  have hsub : (Finset.Iio i).image e ⊆ (Finset.range (e i)).filter Q := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_Iio] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨e.strictMono hj, hU _ (Finset.orderEmbOfFin_mem U rfl j)⟩
  have hcard : (i : ℕ) ≤ Nat.count Q (e i) := by
    have h1 : ((Finset.Iio i).image e).card = (i : ℕ) := by
      rw [Finset.card_image_of_injective _ e.injective]
      simp [Fin.card_Iio]
    rw [Nat.count_eq_card_filter_range]
    calc (i : ℕ) = ((Finset.Iio i).image e).card := h1.symm
      _ ≤ ((Finset.range (e i)).filter Q).card := Finset.card_le_card hsub
  calc Nat.nth Q (i : ℕ) ≤ Nat.nth Q (Nat.count Q (e i)) := Nat.nth_monotone hinf hcard
    _ = e i := Nat.nth_count hq

lemma prod_first_le' {Q : ℕ → Prop} [DecidablePred Q] (hinf : (setOf Q).Infinite)
    {U : Finset ℕ} (hU : ∀ p ∈ U, Q p) :
    ∏ i ∈ range U.card, Nat.nth Q i ≤ ∏ p ∈ U, p := by
  rw [orderEmb_prod (U := U) (fun x => x),
      ← Fin.prod_univ_eq_prod_range (fun i => Nat.nth Q i) U.card]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => nth_le_orderEmb' hinf hU i)

lemma recip_first_le' {Q : ℕ → Prop} [DecidablePred Q] (hinf : (setOf Q).Infinite)
    (hQpos : ∀ p, Q p → 0 < p) {U : Finset ℕ} (hU : ∀ p ∈ U, Q p) :
    ∑ p ∈ U, ((p : ℕ) : ℝ)⁻¹ ≤ ∑ i ∈ range U.card, ((Nat.nth Q i : ℕ) : ℝ)⁻¹ := by
  rw [orderEmb_sum (U := U) (fun x => ((x : ℕ) : ℝ)⁻¹),
      ← Fin.sum_univ_eq_sum_range (fun i => ((Nat.nth Q i : ℕ) : ℝ)⁻¹) U.card]
  apply Finset.sum_le_sum
  intro i _
  have hle : ((Nat.nth Q (i : ℕ) : ℕ) : ℝ) ≤ ((U.orderEmbOfFin rfl i : ℕ) : ℝ) := by
    exact_mod_cast nth_le_orderEmb' hinf hU i
  have hpos : (0 : ℝ) < ((Nat.nth Q (i : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast hQpos _ (Nat.nth_mem_of_infinite hinf _)
  exact inv_anti₀ hpos hle

/-- The `i`-th smallest prime `≥ P` (from `i = 0`). -/
noncomputable def pge (P i : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ P ≤ p) i

/-- The reciprocal sum of the `m` smallest primes `≥ P`. -/
noncomputable def TP (P m : ℕ) : ℝ := ∑ i ∈ range m, ((pge P i : ℕ) : ℝ)⁻¹

/-- **`prop:twoparam`.** For a cycle of period `k ≥ 2` with squarefree members whose union support
`U` has `min U ≥ P`, let `M` be the least `m` such that the `m` smallest primes `≥ P` have reciprocal
sum at least `c(k) = k/⌊k/2⌋` (`hM`, `hMmin`). Then `|U| ≥ M` and `∏U` is at least the product of
those `M` primes. -/
theorem twoparam {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℕ → ℕ} (h : SqfCycle D k a) (P : ℕ) (hPU : ∀ p ∈ cycSupp k a, P ≤ p) (M : ℕ)
    (_hM : (k : ℝ) / ((k / 2 : ℕ) : ℝ) ≤ TP P M)
    (hMmin : ∀ m < M, TP P m < (k : ℝ) / ((k / 2 : ℕ) : ℝ)) :
    M ≤ (cycSupp k a).card ∧ ∏ i ∈ range M, pge P i ≤ ∏ p ∈ cycSupp k a, p := by
  have hinf := infinite_primes_ge P
  have hU : ∀ p ∈ cycSupp k a, p.Prime ∧ P ≤ p := fun p hp => ⟨cycSupp_prime p hp, hPU p hp⟩
  have hmass := kuniform_mass hD hk h
  have hrec := recip_first_le' hinf (fun p hp => hp.1.pos) hU
  have hcard : M ≤ (cycSupp k a).card := by
    by_contra hlt
    push Not at hlt
    have := hMmin _ hlt
    unfold TP pge at this
    linarith
  refine ⟨hcard, ?_⟩
  have h1 := prod_first_le' hinf hU
  have hsub : range M ⊆ range (cycSupp k a).card := by
    intro x hx; rw [mem_range] at hx ⊢; omega
  have h2 : ∏ i ∈ range M, pge P i ≤ ∏ i ∈ range (cycSupp k a).card, pge P i :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun i _ _ => (Nat.nth_mem_of_infinite hinf i).1.one_lt.le)
  exact h2.trans h1

/-! ### Orbit segments: `prop:growth` -/

/-- **`prop:growth`.** For an orbit segment `a_0 → … → a_L` (`L ≥ 1`) with every member squarefree,
`G = a_L/a_0` and `U = ⋃_{i<L} supp(a_i)`: `∑_{p∈U} 1/p ≥ (L/⌈L/2⌉) G^{1/L}`,
`G ≤ (⌈L/2⌉/L · T_{|U|})^L`, and `G^{1/L} ≤ T_{|U|}/2` for even `L`. Here `⌈L/2⌉ = (L+1)/2`. -/
theorem growth_full {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {L : ℕ} (hL : 0 < L) {a : ℕ → ℕ}
    (hstep : ∀ i < L, a (i + 1) = D (a i)) (hsq : ∀ i ≤ L, Squarefree (a i)) :
    (L : ℝ) / (((L + 1) / 2 : ℕ) : ℝ) * ((a L : ℝ) / a 0) ^ ((1 : ℝ) / L)
        ≤ ∑ p ∈ cycSupp L a, ((p : ℕ) : ℝ)⁻¹ ∧
      (a L : ℝ) / a 0 ≤ ((((L + 1) / 2 : ℕ) : ℝ) / L * TR (cycSupp L a).card) ^ L ∧
      (Even L → ((a L : ℝ) / a 0) ^ ((1 : ℝ) / L) ≤ TR (cycSupp L a).card / 2) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a L : ℝ) / a 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = G ^ ((1 : ℝ) / L) := ⟨_, rfl⟩
  rw [← hG, ← hg]
  have hne : ∀ i ≤ L, a i ≠ 0 := fun i hi => (hsq i hi).ne_zero
  have hG0 : 0 < G := by
    rw [hG]
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero (hne L le_rfl))
      (by exact_mod_cast Nat.pos_of_ne_zero (hne 0 (Nat.zero_le _)))
  have hg0 : 0 < g := by rw [hg]; exact Real.rpow_pos_of_pos hG0 _
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hgL : g ^ L = G := by
    rw [hg, ← Real.rpow_mul_natCast hG0.le, one_div, inv_mul_cancel₀ hLR, Real.rpow_one]
  have hsig : ∀ i < L, sig (a i) = (a (i + 1) : ℝ) / a i := by
    intro i hi
    rw [hstep i hi]
    exact (mass_eq hD (hsq i hi.le)).symm
  have hpos : ∀ i ∈ range L, 0 < sig (a i) / g := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [hsig i hi']
    exact div_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (hne _ (by omega)))
      (by exact_mod_cast Nat.pos_of_ne_zero (hne _ (by omega)))) hg0
  have hprod : ∏ i ∈ range L, (sig (a i) / g) = 1 := by
    rw [prod_div_distrib, prod_const, card_range, hgL,
      prod_congr rfl (fun i hi => hsig i (mem_range.mp hi)), prod_ratio a L hne, ← hG,
      div_self hG0.ne']
  have hamgm : (L : ℝ) ≤ ∑ i ∈ range L, sig (a i) / g := by
    have h1 := sum_ge_card_of_prod_eq_one (range L) (fun i => sig (a i) / g) hpos hprod
    rw [card_range] at h1
    exact h1
  rw [← sum_div, le_div_iff₀ hg0] at hamgm
  have hmult : ∀ p ∈ (range L).biUnion (fun i => (a i).primeFactors),
      ((range L).filter (fun i => p ∈ (a i).primeFactors)).card ≤ (L + 1) / 2 := by
    intro p _
    have := path_indep_card (L := L) (S := (range L).filter (fun i => p ∈ (a i).primeFactors))
      (filter_subset _ _) (by
        intro i hi hi'
        rw [mem_filter] at hi hi'
        have hiL := mem_range.mp hi'.1
        have hp2 := hi'.2
        rw [hstep i (by omega)] at hp2
        exact not_mem_both hD (hsq i (by omega)) hi.2 hp2)
    omega
  have hsum := sum_sig_le (range L) a ((L + 1) / 2) hmult
  have hm0 : (0 : ℝ) < (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (L + 1) / 2 by omega)
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hU := cycSupp_prime (n := L) (a := a)
  have hT := recipR_le_TR hU
  set S := ∑ p ∈ cycSupp L a, ((p : ℕ) : ℝ)⁻¹ with hS
  set T := TR (cycSupp L a).card with hTdef
  set m : ℝ := (((L + 1) / 2 : ℕ) : ℝ) with hmdef
  have hsum' : ∑ i ∈ range L, sig (a i) ≤ m * S := hsum
  have hkey : (L : ℝ) * g ≤ S * m := by linarith
  have part1 : (L : ℝ) / m * g ≤ S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm0]; exact hkey
  refine ⟨part1, ?_, ?_⟩
  · have hle : g ≤ m / L * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
      nlinarith
    rw [← hgL]
    exact pow_le_pow_left₀ hg0.le hle L
  · intro hev
    obtain ⟨j, hj⟩ := hev
    have hmj : m = (j : ℝ) := by
      rw [hmdef]; exact_mod_cast (show (L + 1) / 2 = j by omega)
    have hLj : (L : ℝ) = 2 * j := by exact_mod_cast (show L = 2 * j by omega)
    have hj0 : (0 : ℝ) < j := by rw [← hmj]; exact hm0
    have h3 : (2 * g) * j ≤ T * j := by
      have : (L : ℝ) * g ≤ T * m := by nlinarith
      rw [hmj, hLj] at this
      linarith
    have h4 := le_of_mul_le_mul_right h3 hj0
    linarith

/-! ### `cor:growthscale` -/

/-- `2^{ω(n)} ≤ n` for squarefree `n`. -/
lemma two_pow_card_le {n : ℕ} (hn : Squarefree n) : 2 ^ n.primeFactors.card ≤ n := by
  have e : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = n := e

/-- **`cor:growthscale`, general form.** For an orbit segment `a_0 → … → a_L` with every member
squarefree and at most `X`, and geometric growth rate `G^{1/L} ≥ g > 1`: for every `n` with
`T_j < (L/⌈L/2⌉) g` for all `j < n` (in particular `n = n((L/⌈L/2⌉) g)`),
`log₂X ≥ √(n log₂g)`. -/
theorem growthscale_gen {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {L : ℕ} (hL : 0 < L)
    {a : ℕ → ℕ} (hstep : ∀ i < L, a (i + 1) = D (a i)) (hsq : ∀ i ≤ L, Squarefree (a i))
    {X g : ℝ} (hX : ∀ i ≤ L, (a i : ℝ) ≤ X) (hg : 1 < g)
    (hrate : g ≤ ((a L : ℝ) / a 0) ^ ((1 : ℝ) / L)) (n : ℕ)
    (hn : ∀ j < n, TR j < (L : ℝ) / (((L + 1) / 2 : ℕ) : ℝ) * g) :
    Real.sqrt (n * Real.logb 2 g) ≤ Real.logb 2 X := by
  obtain ⟨h1, -, -⟩ := growth_full hD hL hstep hsq
  have hU := cycSupp_prime (n := L) (a := a)
  have hT := recipR_le_TR hU
  have hm0 : (0 : ℝ) < (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (L + 1) / 2 by omega)
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hc0 : 0 ≤ (L : ℝ) / (((L + 1) / 2 : ℕ) : ℝ) := by positivity
  -- step 1: `n ≤ |U|`
  have hncard : n ≤ (cycSupp L a).card := by
    by_contra hlt
    push Not at hlt
    have := hn _ hlt
    have h2 := mul_le_mul_of_nonneg_left hrate hc0
    linarith
  -- step 2: `|U| ≤ L log₂X`
  have hne : ∀ i ≤ L, a i ≠ 0 := fun i hi => (hsq i hi).ne_zero
  have ha0 : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hne 0 (Nat.zero_le _))
  have hX1 : 1 ≤ X := le_trans ha0 (hX 0 (Nat.zero_le _))
  have hXpos : 0 < X := by linarith
  have homega : ∀ i ≤ L, ((a i).primeFactors.card : ℝ) ≤ Real.logb 2 X := by
    intro i hi
    rw [Real.le_logb_iff_rpow_le (by norm_num) hXpos, Real.rpow_natCast]
    have : ((2 ^ (a i).primeFactors.card : ℕ) : ℝ) ≤ (a i : ℝ) := by
      exact_mod_cast two_pow_card_le (hsq i hi)
    push_cast at this
    exact le_trans this (hX i hi)
  have hUle : ((cycSupp L a).card : ℝ) ≤ L * Real.logb 2 X := by
    have hc : (cycSupp L a).card ≤ ∑ i ∈ range L, (a i).primeFactors.card := card_biUnion_le
    have hc' : ((cycSupp L a).card : ℝ) ≤ ∑ i ∈ range L, ((a i).primeFactors.card : ℝ) := by
      exact_mod_cast hc
    calc ((cycSupp L a).card : ℝ) ≤ ∑ i ∈ range L, ((a i).primeFactors.card : ℝ) := hc'
      _ ≤ ∑ _i ∈ range L, Real.logb 2 X :=
          sum_le_sum (fun i hi => homega i (by have := mem_range.mp hi; omega))
      _ = L * Real.logb 2 X := by rw [sum_const, card_range, nsmul_eq_mul]
  -- step 3: `L log₂g ≤ log₂X`
  have hG0 : 0 < (a L : ℝ) / a 0 := div_pos
    (by exact_mod_cast Nat.pos_of_ne_zero (hne L le_rfl)) (by linarith)
  have hgL : g ^ L ≤ X := by
    have e : (((a L : ℝ) / a 0) ^ ((1 : ℝ) / L)) ^ L = (a L : ℝ) / a 0 := by
      rw [← Real.rpow_mul_natCast hG0.le, one_div, inv_mul_cancel₀ hL0.ne', Real.rpow_one]
    have h3 : g ^ L ≤ (a L : ℝ) / a 0 := by
      rw [← e]; exact pow_le_pow_left₀ (by linarith) hrate L
    have h4 : (a L : ℝ) / a 0 ≤ (a L : ℝ) := div_le_self (Nat.cast_nonneg _) ha0
    linarith [hX L le_rfl]
  have hLg : (L : ℝ) * Real.logb 2 g ≤ Real.logb 2 X := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hgL
    rwa [Real.logb_pow] at this
  -- step 4: combine
  have hlg : 0 < Real.logb 2 g := Real.logb_pos (by norm_num) hg
  have hlX : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX1
  have hnR : (n : ℝ) ≤ ((cycSupp L a).card : ℝ) := by exact_mod_cast hncard
  have hfin : (n : ℝ) * Real.logb 2 g ≤ Real.logb 2 X ^ 2 := by
    calc (n : ℝ) * Real.logb 2 g ≤ ((cycSupp L a).card : ℝ) * Real.logb 2 g :=
          mul_le_mul_of_nonneg_right hnR hlg.le
      _ ≤ (L * Real.logb 2 X) * Real.logb 2 g := mul_le_mul_of_nonneg_right hUle hlg.le
      _ = Real.logb 2 X * (L * Real.logb 2 g) := by ring
      _ ≤ Real.logb 2 X * Real.logb 2 X := mul_le_mul_of_nonneg_left hLg hlX
      _ = Real.logb 2 X ^ 2 := by ring
  calc Real.sqrt (n * Real.logb 2 g) ≤ Real.sqrt (Real.logb 2 X ^ 2) := Real.sqrt_le_sqrt hfin
    _ = Real.logb 2 X := Real.sqrt_sq hlX

/-- **`cor:growthscale` for even `L`, as printed.** `log₂X ≥ √(n(2g) log₂g)`, stated for every `n`
with `T_j < 2g` for all `j < n` (in particular `n = n(2g)`). -/
theorem growthscale_even {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {L : ℕ} (hL : 0 < L)
    (hev : Even L) {a : ℕ → ℕ} (hstep : ∀ i < L, a (i + 1) = D (a i))
    (hsq : ∀ i ≤ L, Squarefree (a i)) {X g : ℝ} (hX : ∀ i ≤ L, (a i : ℝ) ≤ X) (hg : 1 < g)
    (hrate : g ≤ ((a L : ℝ) / a 0) ^ ((1 : ℝ) / L)) (n : ℕ) (hn : ∀ j < n, TR j < 2 * g) :
    Real.sqrt (n * Real.logb 2 g) ≤ Real.logb 2 X := by
  obtain ⟨j, hj⟩ := hev
  have hc : (L : ℝ) / (((L + 1) / 2 : ℕ) : ℝ) = 2 := by
    have hm : (((L + 1) / 2 : ℕ) : ℝ) = j := by exact_mod_cast (show (L + 1) / 2 = j by omega)
    have hLj : (L : ℝ) = 2 * j := by exact_mod_cast (show L = 2 * j by omega)
    have hj0 : (j : ℝ) ≠ 0 := by
      have : 0 < j := by omega
      exact_mod_cast this.ne'
    rw [hm, hLj]; field_simp
  exact growthscale_gen hD hL hstep hsq hX hg hrate n (fun i hi => by rw [hc]; exact hn i hi)

end KCycle

end Erdos307
