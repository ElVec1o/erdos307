import Erdos307.L61Nec
import Mathlib.Tactic.NormNum.Prime

/-!
# Level 61: every solution contains every prime up to 167, assembled from named statements

`cor:l61n167` is proved here from two named computational statements, exactly as
`Level60Sectors.lean` does for level 60: what is computed and what is proved are separated, and
nothing else about level 61 is assumed.

* `L61Height B`: no 61-prime solution has `max U ≤ B` (prop:l61height (hypothesis, not proved here) is `B = 10^8`).
* `L61Branch h`: no 61-prime solution contains every prime below `h` and omits `h`
  (prop:l61branches (hypothesis, not proved here) for `h = 107, …, 139, 157, 163, 167`; prop:l61n149 (hypothesis, not proved here); prop:l61n151 (hypothesis, not proved here)).

The case of a least omitted prime `h ≤ 103` uses only extremality (`small_omission_height`): if
`h ≤ 103` is omitted, every `r ∈ U` has `1/r > 2 - (T_61 - 1/103) > 1/3756`, so `max U < 3756`,
against `L61Height (10^8)`. This replaces, in the formal proof, the enumerations the paper uses for
`79 ≤ h ≤ 103` (and (P) for `h ≤ 73`).

Neither named statement is proved here: they are finite computations.

Paper: Corollary `cor:l61n167` (in v1.78.0 the same statement up to 163, labelled cor:l61n163 there, a retired label; the
branch 167 enters only as one more hypothesis of the same shape).
-/

namespace Erdos307
open Finset

/-- No 61-prime solution has every prime at most `B`. prop:l61height (hypothesis, not proved here) is `L61Height (10^8)`. -/
def L61Height (B : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → ∃ r ∈ P ∪ Q, B < r

/-- No 61-prime solution contains every prime below `h` and omits `h`. -/
def L61Branch (h : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 →
    (∀ p, p.Prime → p < h → p ∈ P ∪ Q) → h ∉ P ∪ Q → False

/-- The twelve branches (107..139 and 157, 163, 167 in prop:l61branches (hypothesis, not proved here);
149 in prop:l61n149 (hypothesis, not proved here); 151 in prop:l61n151 (hypothesis, not proved here)). -/
def branchPrimes : List ℕ := [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

lemma branchPrimes_complete : ∀ n, 104 ≤ n → n ≤ 167 → n.Prime → n ∈ branchPrimes := by
  intro n h1 h2 hp
  interval_cases n <;> first | (simp [branchPrimes]; done) | (norm_num at hp)

lemma height_mono {B C : ℕ} (hBC : B ≤ C) (h : L61Height C) : L61Height B := by
  intro P Q hs hc
  obtain ⟨r, hr, hCr⟩ := h P Q hs hc
  exact ⟨r, hr, lt_of_le_of_lt hBC hCr⟩

/-- Omitting a prime `h ≤ 103` forces every prime of `U` below `3756`. -/
theorem small_omission_height {P Q : Finset ℕ} (hs : Sol P Q) (hc : (P ∪ Q).card = 61)
    {h : ℕ} (hh : h.Prime) (h103 : h ≤ 103) (hn : h ∉ P ∪ Q) :
    ∀ r ∈ P ∪ Q, r < 3756 := by
  intro r hr
  set U := P ∪ Q
  have hU := hs.primes
  have hM := l61nec_M hs                                   -- 2 < mass U
  have hVp : ∀ x ∈ U.erase r, x.Prime := fun x hx => hU x (Finset.mem_of_mem_erase hx)
  have hnV : h ∉ U.erase r := fun hx => hn (Finset.mem_of_mem_erase hx)
  have hcard : (U.erase r).card = 60 := by rw [Finset.card_erase_of_mem hr, hc]
  have h1 := mass_add_omitted_le hVp hh hnV
  rw [hcard, sum_first61] at h1
  have hsplit : mass U = mass (U.erase r) + (r : ℚ)⁻¹ := by
    rw [mass_erase hr]; ring
  have hinv : (h : ℚ)⁻¹ ≥ (103 : ℚ)⁻¹ := by
    have : (0 : ℚ) < h := by exact_mod_cast hh.pos
    exact inv_anti₀ this (by exact_mod_cast h103)
  -- 1/r > 2 - (T61 - 1/103) > 1/3756
  have hnum : (2 : ℚ) - ((N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ + (283 : ℚ)⁻¹ - (103 : ℚ)⁻¹)
      > (3756 : ℚ)⁻¹ := by
    unfold N59 P59; norm_num
  have hr_inv : (3756 : ℚ)⁻¹ < (r : ℚ)⁻¹ := by linarith
  have hrpos : (0 : ℚ) < r := by exact_mod_cast (hU r hr).pos
  have : (r : ℚ) < 3756 := by
    by_contra hge; push Not at hge
    have := inv_anti₀ (by norm_num : (0 : ℚ) < 3756) hge
    linarith
  exact_mod_cast this

/-- **`cor:l61n167`, assembly.** From the height bound and the twelve branch statements, every
61-prime solution contains every prime up to `167`. The paper's `79 ≤ h ≤ 103` case is
`small_omission_height` (needs only `L61Height 3755`, implied by `L61Height (10^8)`). -/
theorem cor_l61n167_of (hH : L61Height (10 ^ 8)) (hB : ∀ h ∈ branchPrimes, L61Branch h)
    {P Q : Finset ℕ} (hs : Sol P Q) (hc : (P ∪ Q).card = 61) :
    ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q := by
  by_contra hcon
  push Not at hcon
  -- least omitted prime `h ≤ 167`
  have hex : ∃ n, n.Prime ∧ n ≤ 167 ∧ n ∉ P ∪ Q := by
    obtain ⟨p, hp, hle, hn⟩ := hcon; exact ⟨p, hp, hle, hn⟩
  classical
  let h := Nat.find hex
  obtain ⟨hhp, hh167, hhn⟩ := Nat.find_spec hex
  have hbelow : ∀ p, p.Prime → p < h → p ∈ P ∪ Q := by
    intro p hp hlt
    by_contra hpn
    exact Nat.find_min hex hlt ⟨hp, (le_trans hlt.le hh167), hpn⟩
  by_cases h103 : h ≤ 103
  · obtain ⟨r, hr, hBr⟩ := hH P Q hs hc
    have := small_omission_height hs hc hhp h103 hhn r hr
    omega
  · exact hB h (branchPrimes_complete h (by omega) hh167 hhp) P Q hs hc hbelow hhn

/-- **`cor:l61n167`** in the shape of `erdos307_sixtyone_of_sectors`: bare hypotheses on `P, Q`. -/
theorem l61n167_of (hH : L61Height (10 ^ 8)) (hB : ∀ h ∈ branchPrimes, L61Branch h)
    {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (hc : (P ∪ Q).card = 61) :
    ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q :=
  cor_l61n167_of hH hB ⟨hP, hQ, heq⟩ hc

end Erdos307
