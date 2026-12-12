import Erdos307.L61ZMax

/-!
# Level 61, sides of `k` primes: the case split and the named computational hypotheses

`P` the member with `k` primes of a solution with `|U| = 61`, `z = max P`.

* `side_cases`: exactly the three cases of the proof of `prop:l61sides` cover everything:
  (I) `SideCaseI`: every prime of `U ∖ {z}` is `≤ 3000` or a prime of `Q` at most `2³⁰`;
  (II) `SideCaseII`: some `u ∈ Q` exceeds `2³⁰`; (III) `SideCaseIII`: some `u ∈ P`, `u ≠ z`, exceeds `3000`.
* `caseI_split` (with (F3), `l61_two_large`): in case (I) either no prime of `U ∖ {z}` exceeds `3000`, or
  exactly one does, `u ∈ Q`, `u ≤ 2³⁰`; these are the hypotheses of `l61_zmax_noU` / `l61_zmax_uQ`.
  `two_large_rest`: in cases (II), (III) the set `W = U ∖ {u, z}` lies below `3000`.
* `l61_mass_A_gt`: `S(P ∖ {z}) > 0.9254` once `z > 10⁶` (the window `S(P) + 1/S(P) ≤ T₆₀ + 1/z`).
* The named hypotheses `SidePartI k`, `SidePartII k`, `SidePartIII k`: no solution in that case (with the
  proved necessary conditions as premises: `cor:l61n167`, `z ≥ 10⁷`, and in case (I) that no prime
  `q ≤ 167` outside `P` divides `N(P ∖ {z})`). Each is what the runs of `code/level61c/sides` (k = 5, 7, 10:
  `part1`, `part23`; k = 9: `k9`, all `COMPLETE` in `verify.sh`) and `code/level61c/split1249` (k = 12) establish,
  through the paper's floating-point Lagrangian bounds (not formalised).
* `l61_no_side_of`: the three hypotheses give the exclusion; `l61_no_side_{seven,nine,ten,twelve}_of`
  supply `z ≥ 10⁷` from (F2) (`l61_Z7` …). For `k = 11` the cut is at `2³⁰` on both sides and
  `cor:l61n167` is not used (`SideElevenI`, `l61_no_side_eleven_of`; `code/level61c/split1150full`).
* `k = 5`: `SidePartI 5` is a theorem (`L61Five.lean`), so `l61_no_side_five_of` needs only (II), (III).

Nothing here proves a case of `prop:l61sides` outright (the hypotheses are the computations).

Paper: Proposition `prop:l61sides` (the reduction to the three cases; steps (F1)-(F3)), Lemma `lem:l61local`
(b) (the first-order kill). Adds no label.
-/

namespace Erdos307
open Finset

/-- Case (I). -/
def SideCaseI (P Q : Finset ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ (P ∪ Q).erase z, p ≤ 3000 ∨ (p ∈ Q ∧ p ≤ 2 ^ 30)

/-- Case (II). -/
def SideCaseII (Q : Finset ℕ) : Prop := ∃ u ∈ Q, 2 ^ 30 < u

/-- Case (III). -/
def SideCaseIII (P : Finset ℕ) (z : ℕ) : Prop := ∃ u ∈ P, u ≠ z ∧ 3000 < u

theorem side_cases (P Q : Finset ℕ) (z : ℕ) :
    SideCaseI P Q z ∨ SideCaseII Q ∨ SideCaseIII P z := by
  by_cases hII : SideCaseII Q
  · exact Or.inr (Or.inl hII)
  by_cases hIII : SideCaseIII P z
  · exact Or.inr (Or.inr hIII)
  left
  intro p hp
  obtain ⟨hpz, hpU⟩ := Finset.mem_erase.mp hp
  by_cases h3 : p ≤ 3000
  · exact Or.inl h3
  · right
    rcases Finset.mem_union.mp hpU with hpP | hpQ
    · exact absurd ⟨p, hpP, hpz, by omega⟩ hIII
    · refine ⟨hpQ, ?_⟩
      by_contra h30
      exact hII ⟨p, hpQ, by omega⟩

/-- (F3) in the form used: two distinct primes of `U` above `3000` leave the rest below `3000`. -/
theorem two_large_rest {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {z u : ℕ}
    (hz : z ∈ P ∪ Q) (hu : u ∈ P ∪ Q) (hzu : z ≠ u) (hz3 : 3000 < z) (hu3 : 3000 < u) :
    ∀ p ∈ P ∪ Q, p ≠ z → p ≠ u → p ≤ 3000 := by
  intro p hp hpz hpu
  by_contra hp3
  push Not at hp3
  have hB : ({z, u, p} : Finset ℕ) ⊆ P ∪ Q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h2 := l61_two_large h hc hB (by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption)
  have h3 : ({z, u, p} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hzu, Ne.symm hpz]), Finset.card_pair (Ne.symm hpu)]
  omega

/-- **Case (I), the two sub-cases** (the hypotheses of `l61_zmax_noU`, `l61_zmax_uQ`). -/
theorem caseI_split {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {z : ℕ} (hzP : z ∈ P)
    (hz : 3000 < z) (hI : SideCaseI P Q z) :
    (∀ p ∈ (P ∪ Q).erase z, p ≤ 3000) ∨
      ∃ u ∈ Q, 3000 < u ∧ u ≤ 2 ^ 30 ∧ ∀ p ∈ (P ∪ Q).erase z, p ≠ u → p ≤ 3000 := by
  by_cases hex : ∃ u ∈ (P ∪ Q).erase z, 3000 < u
  · obtain ⟨u, hu, hu3⟩ := hex
    rcases hI u hu with h1 | ⟨huQ, hu30⟩
    · omega
    · refine Or.inr ⟨u, huQ, hu3, hu30, fun p hp hpu => ?_⟩
      obtain ⟨hpz, hpU⟩ := Finset.mem_erase.mp hp
      obtain ⟨huz, huU⟩ := Finset.mem_erase.mp hu
      exact two_large_rest h hc (Finset.mem_union_left _ hzP) huU (Ne.symm huz) hz hu3 p hpU hpz hpu
  · push Not at hex
    exact Or.inl hex

/-- The window: `S(P ∖ {z}) > 0.9254` for `z = max P > 10⁶`. -/
theorem l61_mass_A_gt {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) {z : ℕ}
    (hzP : z ∈ P) (hz : ∀ p ∈ P, p ≤ z) (hbig : 10 ^ 6 < z) :
    (9254 : ℚ) / 10000 < mass (P.erase z) := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hzq : (z : ℚ)⁻¹ ≤ 1 / 10 ^ 6 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hbig.le
  have hzU : z ∈ P ∪ Q := Finset.mem_union_left _ hzP
  have hUe : mass ((P ∪ Q).erase z) ≤ T60 :=
    mass_le_T60 (fun p hp => h.primes p (Finset.mem_of_mem_erase hp))
      (by rw [Finset.card_erase_of_mem hzU, hc])
  have hU := mass_erase_add hzU
  have hpos := h.mass_pos
  have hm : mass P * mass Q = 1 := h.2.2
  have hQ : mass Q = 1 / mass P := by rw [eq_div_iff hpos.ne']; linarith
  have hUPQ : mass (P ∪ Q) = mass P + mass Q := by unfold mass; exact Finset.sum_union hdisj
  have hsum : mass P + 1 / mass P ≤ T60 + 1 / 10 ^ 6 := by
    rw [← hQ, ← hUPQ, hU]; linarith
  have hP : (9255 : ℚ) / 10000 < mass P := by
    by_contra hlt
    push Not at hlt
    have := quad_aux hpos hsum hlt (by linarith [T60_ge])
    linarith [f8_pos]
  have hA := mass_erase_add hzP
  linarith

/-! ### The named hypotheses (one per case and `k`) -/

/-- Case (I) for `k`: computer-assisted (residue test), a hypothesis. -/
def SidePartI (k : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = k →
    (∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) → ∀ z ∈ P, (∀ p ∈ P, p ≤ z) → 10 ^ 7 ≤ z →
    SideCaseI P Q z → (∀ q, q.Prime → q ≤ 167 → q ∉ P → ¬ q ∣ csum (P.erase z)) → False

/-- Case (II) for `k`: computer-assisted (two tails on opposite sides), a hypothesis. -/
def SidePartII (k : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = k →
    (∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) → ∀ z ∈ P, (∀ p ∈ P, p ≤ z) → 10 ^ 7 ≤ z →
    SideCaseII Q → False

/-- Case (III) for `k`: computer-assisted (both tails in `P`), a hypothesis. -/
def SidePartIII (k : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = k →
    (∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) → ∀ z ∈ P, (∀ p ∈ P, p ≤ z) → 10 ^ 7 ≤ z →
    SideCaseIII P z → False

/-- **The reduction.** The three cases exhaust everything; in case (I) the first-order kill
(`lem:l61local`(b) with `cor:l61n167`) is proved, not assumed. -/
theorem l61_no_side_of {k : ℕ} (hI : SidePartI k) (hII : SidePartII k) (hIII : SidePartIII k)
    {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = k)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q)
    (hZ : ∀ z ∈ P, (∀ p ∈ P, p ≤ z) → 10 ^ 7 ≤ z) : False := by
  have hne : P.Nonempty := by
    rcases Finset.eq_empty_or_nonempty P with he | hne
    · have := h.mass_pos; rw [he] at this; simp [mass] at this
    · exact hne
  set z := P.max' hne with hzdef
  have hzP : z ∈ P := Finset.max'_mem P hne
  have hz : ∀ p ∈ P, p ≤ z := fun p hp => Finset.le_max' P p hp
  have hz7 := hZ z hzP hz
  rcases side_cases P Q z with hI' | hII' | hIII'
  · refine hI P Q h hc hk h167 z hzP hz hz7 hI' ?_
    intro q hq hq167 hqP hdiv
    exact local_law_kill_Q0 h h167 hq hq167 (fun hqA => hqP (Finset.mem_of_mem_erase hqA))
      (by omega) (Finset.notMem_erase z P) (union_erase_singleton hzP).symm hdiv
  · exact hII P Q h hc hk h167 z hzP hz hz7 hII'
  · exact hIII P Q h hc hk h167 z hzP hz hz7 hIII'

/-- `k = 7`, reduced to the three named computations and `cor:l61n167`. -/
theorem l61_no_side_seven_of (hI : SidePartI 7) (hII : SidePartII 7) (hIII : SidePartIII 7)
    {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 7)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) : False :=
  l61_no_side_of hI hII hIII h hc hk h167 (fun z _ hz => le_trans (by norm_num) (l61_Z7 h hc hk hz))

/-- `k = 9`, reduced to the three named computations and `cor:l61n167`. -/
theorem l61_no_side_nine_of (hI : SidePartI 9) (hII : SidePartII 9) (hIII : SidePartIII 9)
    {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 9)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) : False :=
  l61_no_side_of hI hII hIII h hc hk h167 (fun z _ hz => le_trans (by norm_num) (l61_Z9 h hc hk hz))

/-- `k = 10`, reduced to the three named computations and `cor:l61n167`. -/
theorem l61_no_side_ten_of (hI : SidePartI 10) (hII : SidePartII 10) (hIII : SidePartIII 10)
    {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 10)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) : False :=
  l61_no_side_of hI hII hIII h hc hk h167 (fun z _ hz => le_trans (by norm_num) (l61_Z10 h hc hk hz))

/-- `k = 12`, reduced to the three named computations and `cor:l61n167`. -/
theorem l61_no_side_twelve_of (hI : SidePartI 12) (hII : SidePartII 12) (hIII : SidePartIII 12)
    {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 12)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) : False :=
  l61_no_side_of hI hII hIII h hc hk h167 (fun z _ hz => le_trans (by norm_num) (l61_Z12 h hc hk hz))

/-! ### `k = 11`: the cut at `2³⁰`, without `cor:l61n167` -/

/-- Case (i) for `k = 11`: every prime of `U ∖ {z}` is at most `2³⁰`. -/
def SideElevenI (P Q : Finset ℕ) (z : ℕ) : Prop := ∀ p ∈ (P ∪ Q).erase z, p ≤ 2 ^ 30

/-- Case (iii) for `k = 11`. -/
def SideElevenIII (P : Finset ℕ) (z : ℕ) : Prop := ∃ u ∈ P, u ≠ z ∧ 2 ^ 30 < u

theorem eleven_cases (P Q : Finset ℕ) (z : ℕ) :
    SideElevenI P Q z ∨ SideCaseII Q ∨ SideElevenIII P z := by
  by_cases hII : SideCaseII Q
  · exact Or.inr (Or.inl hII)
  by_cases hIII : SideElevenIII P z
  · exact Or.inr (Or.inr hIII)
  left
  intro p hp
  obtain ⟨hpz, hpU⟩ := Finset.mem_erase.mp hp
  by_contra h30
  rcases Finset.mem_union.mp hpU with hpP | hpQ
  · exact hIII ⟨p, hpP, hpz, by omega⟩
  · exact hII ⟨p, hpQ, by omega⟩

/-- `k = 11`, case (i) (`split1150full`, `tail7.rs` + `cand30.gp`): a hypothesis. -/
def SideElevenPartI : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = 11 → ∀ z ∈ P, (∀ p ∈ P, p ≤ z) →
    1700384808 ≤ z → SideElevenI P Q z → False

/-- `k = 11`, case (ii): a hypothesis. -/
def SideElevenPartII : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = 11 → ∀ z ∈ P, (∀ p ∈ P, p ≤ z) →
    1700384808 ≤ z → SideCaseII Q → False

/-- `k = 11`, case (iii): a hypothesis. -/
def SideElevenPartIII : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = 11 → ∀ z ∈ P, (∀ p ∈ P, p ≤ z) →
    1700384808 ≤ z → SideElevenIII P z → False

/-- `k = 11`, reduced to the three named computations (no `cor:l61n167`). -/
theorem l61_no_side_eleven_of (hI : SideElevenPartI) (hII : SideElevenPartII)
    (hIII : SideElevenPartIII) {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (hk : P.card = 11) : False := by
  have hne : P.Nonempty := Finset.card_pos.mp (by rw [hk]; norm_num)
  set z := P.max' hne with hzdef
  have hzP : z ∈ P := Finset.max'_mem P hne
  have hz : ∀ p ∈ P, p ≤ z := fun p hp => Finset.le_max' P p hp
  have hZ := l61_Z11 h hc hk hz
  rcases eleven_cases P Q z with h1 | h2 | h3
  · exact hI P Q h hc hk z hzP hz hZ h1
  · exact hII P Q h hc hk z hzP hz hZ h2
  · exact hIII P Q h hc hk z hzP hz hZ h3

end Erdos307
