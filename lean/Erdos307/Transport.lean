import Erdos307.Frame
import Erdos307.Mod8

/-!
# Divisor transport, and the congruence modulo 72

A squarefree `n` is the product `dprod S` of a finite set `S` of primes, `n' = csum S`. A divisor
block is `D = dprod T` for `T ⊆ S`, with cofactor `m = dprod (S ∖ T)`; Leibniz
(`csum_block`): `n' = D'·m + D·m'`.

* `prop:transport`.
  (c), and the display, for any gap `d ∈ ℤ` (`transport_eq`): if `n' = n + d` then
  `D·m' = (D − D')·m + d`. The quotient-one case is `d = ε = ±1`.
  (a) (`transport_a`): if `σ(D) > 1` (`D < D'`) and `n' = n ± 1`, then `m = 1` (`S = T`) and
  `ε = +1`. Hence (`transport_thirty`) no primary pseudoperfect number is divisible by `30`, and the
  only Giuga number divisible by `30` is `30`.
  (b) (`transport_b`, `transport_b_chain`): at a primary pseudoperfect block (`D − D' = 1`), the slice
  `m' = 1` is `m = r` a single prime with `r = D − ε`; conversely `D·(D+1)` is primary pseudoperfect
  when `D + 1` is a prime and `D·(D−1)` is Giuga when `D − 1` is a prime not dividing `D` (the two
  classical chain rules); `1806 = 42·43` and `1722 = 42·41` checked (`chain_42`).
  Not formalised: the remarks on the literature and on the known corpus in (a), and the use in (c)
  as "an enumeration coordinate" (a description, not a statement).
* `prop:mod72` (`mod72`, `mod72_giuga`, `mod72_ppn`): for a Giuga (`ε = +1`) or primary
  pseudoperfect (`ε = −1`) number `n = 6m` with `gcd(m, 6) = 1` (`2, 3 ∈ S`): `6m' = m + ε`, and
  `n ≡ 36·ω(n) − 6ε (mod 72)`, i.e. `36ω − 78` (Giuga), `36ω − 66` (primary pseudoperfect).
  Not formalised: the check on the OEIS members (data; it follows from the theorem for any member
  whose factorisation is known, but those factorisations are not certified here).

Here "Giuga number" means a squarefree `n` with `n' = n + 1`, "primary pseudoperfect" `n' = n − 1`,
as in the paper's line notation.

Paper: Proposition `prop:transport` (a), (b), (c); Proposition `prop:mod72` (the congruence; the OEIS
check is data and is not formalised).
-/

namespace Erdos307
open Finset

/-- Leibniz across a block `T ⊆ S`. -/
lemma csum_block {S T : Finset ℕ} (hT : T ⊆ S) :
    csum S = dprod (S \ T) * csum T + dprod T * csum (S \ T) := by
  have hd : Disjoint T (S \ T) := Finset.disjoint_sdiff
  have hU : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hT
  rw [← csum_union_eq hd, hU]

lemma dprod_block {S T : Finset ℕ} (hT : T ⊆ S) : dprod S = dprod T * dprod (S \ T) := by
  unfold dprod
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT]

/-- **`prop:transport`, the transported line equation** (part (c) for any gap `d`; `d = ε = ±1`
is the quotient-one case of the display). -/
theorem transport_eq {S T : Finset ℕ} (hT : T ⊆ S) {d : ℤ}
    (hline : (csum S : ℤ) = dprod S + d) :
    (dprod T : ℤ) * csum (S \ T) = ((dprod T : ℤ) - csum T) * dprod (S \ T) + d := by
  rw [csum_block hT, dprod_block hT] at hline
  push_cast at hline
  linear_combination hline

lemma eq_empty_of_dprod_eq_one {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (h : dprod R = 1) :
    R = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hdvd : p ∣ dprod R := Finset.dvd_prod_of_mem _ hp
  rw [h] at hdvd
  exact (hR p hp).one_lt.ne' (Nat.dvd_one.mp hdvd)

/-- **`prop:transport` (a).** If `σ(D) > 1` on a block `T ⊆ S` of a quotient-one member
(`n' = n ± 1`), then `S = T` (`m = 1`) and `ε = +1`. -/
theorem transport_a {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S)
    (hσ : dprod T < csum T) (hline : csum S = dprod S + 1 ∨ csum S + 1 = dprod S) :
    S = T ∧ csum S = dprod S + 1 := by
  have hR : ∀ p ∈ S \ T, p.Prime := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
  have hm : 0 < dprod (S \ T) := dprod_pos hR
  have hc := csum_block hT
  have hd := dprod_block hT
  have h1 : dprod (S \ T) * (dprod T + 1) ≤ dprod (S \ T) * csum T :=
    Nat.mul_le_mul_left _ hσ
  rcases hline with h | h
  · have hm1 : dprod (S \ T) = 1 := by
      rw [hc, hd] at h
      nlinarith [Nat.zero_le (dprod T * csum (S \ T))]
    have he := eq_empty_of_dprod_eq_one hR hm1
    refine ⟨le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hT, h⟩
  · exfalso
    rw [hc, hd] at h
    nlinarith [Nat.zero_le (dprod T * csum (S \ T))]

/-- **`prop:transport` (a), the case `D = 30`.** A Giuga or primary pseudoperfect number
divisible by `30` is `30` itself, and it is Giuga. -/
theorem transport_thirty {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h30 : ({2, 3, 5} : Finset ℕ) ⊆ S)
    (hline : csum S = dprod S + 1 ∨ csum S + 1 = dprod S) :
    S = {2, 3, 5} ∧ csum S = dprod S + 1 :=
  transport_a hS h30 (by decide +kernel) hline

/-- `m' = 1` for a squarefree `m`: `m` is a single prime. -/
lemma csum_eq_one {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (h : csum R = 1) : ∃ r, R = {r} := by
  rcases Finset.eq_empty_or_nonempty R with he | ⟨r, hr⟩
  · rw [he] at h; simp [csum] at h
  · refine ⟨r, ?_⟩
    by_contra hne
    obtain ⟨s, hs, hsr⟩ : ∃ s ∈ R, s ≠ r := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hr, hall⟩)
    have hpos : ∀ p ∈ R, 1 ≤ dprod R / p := by
      intro p hp
      have hdvd : p ∣ dprod R := Finset.dvd_prod_of_mem _ hp
      have h0 : 0 < dprod R := dprod_pos hR
      exact Nat.div_pos (Nat.le_of_dvd h0 hdvd) (hR p hp).pos
    have h2 : ∑ p ∈ ({r, s} : Finset ℕ), dprod R / p ≤ csum R :=
      Finset.sum_le_sum_of_subset_of_nonneg (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hsr)] at h2
    have h3 := hpos r hr
    have h4 := hpos s hs
    rw [h] at h2
    generalize dprod R / r = a at h2 h3
    generalize dprod R / s = b at h2 h4
    omega

/-- **`prop:transport` (b).** At a primary pseudoperfect block (`D' + 1 = D`), a quotient-one member
`n' = n + ε` with `m' = 1` has `m = r` a single prime and `r = D − ε`. -/
theorem transport_b {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ⊆ S)
    (hppn : csum T + 1 = dprod T) {ε : ℤ} (hline : (csum S : ℤ) = dprod S + ε)
    (hm' : csum (S \ T) = 1) :
    ∃ r, S \ T = {r} ∧ (r : ℤ) = dprod T - ε := by
  have hR : ∀ p ∈ S \ T, p.Prime := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
  obtain ⟨r, hr⟩ := csum_eq_one hR hm'
  refine ⟨r, hr, ?_⟩
  have he := transport_eq hT hline
  rw [hm'] at he
  rw [hr] at he
  have hD : ((dprod T : ℕ) : ℤ) - csum T = 1 := by
    have : ((csum T + 1 : ℕ) : ℤ) = dprod T := by exact_mod_cast hppn
    push_cast at this; linarith
  rw [hD] at he
  have hr1 : dprod ({r} : Finset ℕ) = r := by simp [dprod]
  rw [hr1] at he
  push_cast at he
  linarith

/-- **`prop:transport` (b), the chain rules.** At a primary pseudoperfect block `T`
(`D' + 1 = D`) and a prime `r ∉ T`: `T ∪ {r}` is Giuga iff `r = D − 1`, and primary pseudoperfect
iff `r = D + 1`. -/
theorem transport_b_chain {T : Finset ℕ} (hppn : csum T + 1 = dprod T) {r : ℕ} (hr : r.Prime)
    (hrT : r ∉ T) :
    (csum (T ∪ {r}) = dprod (T ∪ {r}) + 1 ↔ r + 1 = dprod T) ∧
      (csum (T ∪ {r}) + 1 = dprod (T ∪ {r}) ↔ r = dprod T + 1) := by
  have hc : csum (T ∪ {r}) = r * csum T + dprod T := csum_insert_prime hrT hr.pos
  have hd : dprod (T ∪ {r}) = dprod T * r := dprod_insert_prime hrT
  rw [hc, hd]
  have hr1 : 1 ≤ r := hr.one_lt.le
  constructor
  · constructor
    · intro h
      have e : r * (csum T + 1) = dprod T * r := by rw [hppn, mul_comm]
      nlinarith
    · intro h
      have e : r * (csum T + 1) = dprod T * r := by rw [hppn, mul_comm]
      nlinarith
  · constructor
    · intro h
      have e : r * (csum T + 1) = dprod T * r := by rw [hppn, mul_comm]
      nlinarith
    · intro h
      have e : r * (csum T + 1) = dprod T * r := by rw [hppn, mul_comm]
      nlinarith

/-- The slice `D = 42`: `1806 = 42·43` is primary pseudoperfect and `1722 = 42·41` is Giuga. -/
theorem chain_42 :
    csum ({2, 3, 7} : Finset ℕ) + 1 = dprod {2, 3, 7} ∧
      csum ({2, 3, 7, 43} : Finset ℕ) + 1 = dprod {2, 3, 7, 43} ∧
      csum ({2, 3, 7, 41} : Finset ℕ) = dprod {2, 3, 7, 41} + 1 := by
  decide +kernel

/-! ### Modulo 72 -/

/-- **`prop:mod72`.** For a Giuga (`ε = 1`) or primary pseudoperfect (`ε = −1`) number `n = 6m`,
`gcd(m, 6) = 1`: `6m' = m + ε` and `n ≡ 36·ω(n) − 6ε (mod 72)`. -/
theorem mod72 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (h3 : 3 ∈ S) {ε : ℤ}
    (hline : (csum S : ℤ) = dprod S + ε) :
    6 * (csum (S \ {2, 3}) : ℤ) = dprod (S \ {2, 3}) + ε ∧
      (dprod S : ℤ) ≡ 36 * S.card - 6 * ε [ZMOD 72] := by
  have hT : ({2, 3} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have he := transport_eq hT hline
  have hD : dprod ({2, 3} : Finset ℕ) = 6 := by decide +kernel
  have hD' : csum ({2, 3} : Finset ℕ) = 5 := by decide +kernel
  rw [hD, hD'] at he
  push_cast at he
  have h6 : 6 * (csum (S \ {2, 3}) : ℤ) = dprod (S \ {2, 3}) + ε := by linarith
  refine ⟨h6, ?_⟩
  set R := S \ {2, 3} with hRdef
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
  have hRodd : ∀ p ∈ R, Odd p := by
    intro p hp
    have hp2 : p ≠ 2 := by
      intro e; rw [e] at hp; simp [hRdef] at hp
    exact (hRp p hp).odd_of_ne_two hp2
  have hpar : csum R ≡ R.card [MOD 2] := parity_law hRp hRodd
  obtain ⟨k, hk⟩ := Nat.ModEq.dvd hpar
  have hcard : R.card + 2 = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hT
    rw [show ({2, 3} : Finset ℕ).card = 2 by decide +kernel] at this
    exact this
  have hn : dprod S = 6 * dprod R := by rw [dprod_block hT, hD]
  rw [Int.modEq_iff_dvd]
  refine ⟨k + 1, ?_⟩
  have hcardZ : (R.card : ℤ) + 2 = S.card := by exact_mod_cast hcard
  rw [hn]; push_cast
  linear_combination 6 * h6 + 36 * hk - 36 * hcardZ

theorem mod72_giuga {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (hline : csum S = dprod S + 1) : (dprod S : ℤ) ≡ 36 * S.card - 78 [ZMOD 72] := by
  have h := (mod72 hS h2 h3 (ε := 1) (by exact_mod_cast hline)).2
  have e : (36 * (S.card : ℤ) - 78) = 36 * S.card - 6 * 1 - 72 := by ring
  rw [e]
  exact h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

theorem mod72_ppn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (hline : csum S + 1 = dprod S) : (dprod S : ℤ) ≡ 36 * S.card - 66 [ZMOD 72] := by
  have hl : (csum S : ℤ) = dprod S + (-1) := by
    have : ((csum S + 1 : ℕ) : ℤ) = dprod S := by exact_mod_cast hline
    push_cast at this; linarith
  have h := (mod72 hS h2 h3 hl).2
  have e : (36 * (S.card : ℤ) - 66) = 36 * S.card - 6 * (-1) - 72 := by ring
  rw [e]
  exact h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

end Erdos307
