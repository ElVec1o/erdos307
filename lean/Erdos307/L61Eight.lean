import Erdos307.L61Sides
import Erdos307.Sixty
import Erdos307.L61EightSearch

/-!
# Level 61: the side of eight primes, reduced to the residual computation

`P` a side with eight primes of a solution with `|U| = 61`, `z = max P`, `A = P ∖ {z}`.

* (F1) `2 ∉ P` (`l61_two_not_mem_even`).
* (F2) size: `53! ≤ D(Q) = N(P) ≤ 8 z^7` (`factorial_card_le_prod`, `csum_le_card_mul_pow`), so
  `z > 10^6` (`l61_eight_z_big`). The paper's bound `z > 8.49·10^13` (product of the 53 smallest
  primes) is stronger; `10^6` is all the window needs.
* Mass window: `σ(P) + 1/σ(P) = S(U) ≤ T_60 + 1/z ≤ T_60 + 10^-6`, so `σ(P) > 0.9255`
  (`quad_aux`), and `σ(A) > 0.9254` (`l61_eight_mass_A`).
* Every prime of `A` is at most `47`: otherwise `σ(A) ≤ (1/3 + … + 1/17) + 1/47 = 0.924122… < 0.9254`
  (`le47_of_mass`).
* Enumeration: the seven-element sublists of the odd primes up to `47` with reciprocal sum
  `> 0.9254` are the ten of `listA8` (`search8`, a pruned DFS checked by `decide +kernel`, in
  `L61EightSearch.lean`; GP: the largest outside has `0.924122…`). Together: `eight_window` (= `EightWindow`, now a theorem).
* (F6) six of the ten are killed by a prime `q ≤ 167`, `q ∉ A`, `q ∣ N(A)` (`local_law_kill_Q0`,
  given `cor:l61n167`): `kill8_ok`, `decide`.
* The four others (`…,17,31`, `…,17,37`, `…,17,43`, `…,19,23`) are the named hypothesis
  `EightResidual` (Part I: `z ≡ z0 (mod M)`, `M = D(Q0)^2`, `z < M` from the Lagrangian bound on
  `D(W59)`, and `frac(z0/M) > 2^-30`; Part II: the 49,961 families). **Not formalised**:
  computer-assisted (code/level61c/sides).

Result: `l61_no_side_eight_of`: given `cor:l61n167` (as a hypothesis) and `EightResidual`, no solution
with `|U| = 61` has a side of exactly eight primes.

Paper: Proposition `prop:l61sides`, the case `k = 8`, steps (F1), (F2) (weaker size bound) and the
enumeration of `A`, plus the first-order kills of Case (I); the residual four sets (Case (I) residue
test and Cases (II), (III)) remain the hypothesis `EightResidual`. Not counted as `prop:l61sides`.
-/

namespace Erdos307
open Finset

/-! ### Size -/

/-- `|S|! ≤ ∏ S` for a finite set of positive integers. -/
lemma factorial_card_le_prod : ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
    S.card.factorial ≤ ∏ x ∈ S, x := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hpos
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hsub : s ⊆ Finset.Ico 1 a := by
      intro x hx
      rw [Finset.mem_Ico]
      exact ⟨hpos x (Finset.mem_insert_of_mem hx), ha x hx⟩
    have hcard : s.card + 1 ≤ a := by
      have h1 := Finset.card_le_card hsub
      have h2 : 0 < a := hpos a (Finset.mem_insert_self a s)
      rw [Nat.card_Ico] at h1
      omega
    rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, Nat.factorial_succ]
    exact Nat.mul_le_mul hcard (ih fun x hx => hpos x (Finset.mem_insert_of_mem hx))

/-- Each term of `N(P)` is a product of `|P| - 1` primes `≤ z`. -/
lemma csum_le_card_mul_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℕ}
    (hz : ∀ p ∈ P, p ≤ z) : csum P ≤ P.card * z ^ (P.card - 1) := by
  unfold csum
  have hterm : ∀ p ∈ P, dprod P / p ≤ z ^ (P.card - 1) := by
    intro p hp
    have hp0 := (hP p hp).pos
    have e : dprod P = p * ∏ x ∈ P.erase p, x := by
      unfold dprod; exact (Finset.mul_prod_erase P (fun x => x) hp).symm
    rw [e, Nat.mul_div_cancel_left _ hp0, ← Finset.card_erase_of_mem hp]
    exact Finset.prod_le_pow_card _ _ _ (fun x hx => hz x (Finset.mem_of_mem_erase hx))
  calc ∑ p ∈ P, dprod P / p ≤ ∑ _p ∈ P, z ^ (P.card - 1) := Finset.sum_le_sum hterm
    _ = P.card * z ^ (P.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma eight_fact_bound : 8 * (10 ^ 6) ^ 7 < Nat.factorial 53 := by decide +kernel

/-- (F2) for `k = 8`: the largest prime of the side of eight exceeds `10^6`. -/
theorem l61_eight_z_big {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (h8 : P.card = 8)
    {z : ℕ} (hz : ∀ p ∈ P, p ≤ z) : 10 ^ 6 < z := by
  obtain ⟨hdisj, h1, -⟩ := h.structure
  have hQc : Q.card = 53 := by
    rw [Finset.card_union_of_disjoint hdisj, h8] at hc; omega
  have hf := factorial_card_le_prod Q (fun q hq => (h.2.1 q hq).pos)
  rw [hQc] at hf
  have hb := csum_le_card_mul_pow h.1 hz
  rw [h1, h8] at hb
  have hb' : dprod Q ≤ 8 * z ^ 7 := hb
  by_contra hle
  push Not at hle
  have hp : z ^ 7 ≤ (10 ^ 6) ^ 7 := Nat.pow_le_pow_left hle 7
  have : Nat.factorial 53 ≤ 8 * (10 ^ 6) ^ 7 :=
    le_trans hf (le_trans hb' (Nat.mul_le_mul_left 8 hp))
  exact absurd eight_fact_bound (not_lt.mpr this)

/-! ### The mass window -/

/-- `T_60`, the sum of the reciprocals of the first `60` primes. -/
noncomputable def T60 : ℚ := (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹

lemma mass_le_T60 {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (hc : U.card = 60) : mass U ≤ T60 := by
  have h := recipSum_le_first_primes hU
  have hsum60 : ∑ i ∈ Finset.range 60, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      = (N59 : ℚ) / (P59 : ℚ) + (281 : ℚ)⁻¹ := by
    rw [Finset.sum_range_succ, sum_first59, np59]
    norm_num
  rw [hc, hsum60] at h
  unfold mass T60; exact h

lemma T60_ge : (2 : ℚ) ≤ T60 := by unfold T60 N59 P59; norm_num

/-- `f(0.9255) > 0` for `f(t) = t² - (T_60 + 10^-6) t + 1`. -/
lemma f8_pos : 0 < ((9255 : ℚ) / 10000) ^ 2 - (T60 + 1 / 10 ^ 6) * (9255 / 10000) + 1 := by
  unfold T60 N59 P59; norm_num

lemma mass_erase_add {U : Finset ℕ} {z : ℕ} (hz : z ∈ U) :
    mass U = mass (U.erase z) + (z : ℚ)⁻¹ := by
  unfold mass; rw [Finset.sum_erase_add _ _ hz]

/-- The window for `k = 8`: `σ(P ∖ {max P}) > 0.9254`. -/
theorem l61_eight_mass_A {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61)
    (h8 : P.card = 8) {z : ℕ} (hzP : z ∈ P) (hz : ∀ p ∈ P, p ≤ z) :
    (9254 : ℚ) / 10000 < mass (P.erase z) := by
  obtain ⟨hdisj, -, -⟩ := h.structure
  have hbig := l61_eight_z_big h hc h8 hz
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

/-! ### Every prime of `A` is at most `47` -/

lemma le47_of_mass {A : Finset ℕ} (hA : ∀ a ∈ A, a.Prime) (h7 : A.card = 7) (h2 : 2 ∉ A)
    (hm : (9254 : ℚ) / 10000 < mass A) : ∀ a ∈ A, a ≤ 47 := by
  intro a ha
  by_contra hgt
  push Not at hgt
  have h6 : (A.erase a).card = 6 := by rw [Finset.card_erase_of_mem ha, h7]
  have hle := mass_six_odd_le (fun p hp => hA p (Finset.mem_of_mem_erase hp)) h6
    (fun h => h2 (Finset.mem_of_mem_erase h))
  have hinv : (a : ℚ)⁻¹ < 1 / 47 := by
    rw [inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    exact_mod_cast hgt
  have e := mass_erase_add ha
  have hm' : mass (A.erase a) = mass A - (a : ℚ)⁻¹ := by linarith
  have : mass A < 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 47 := by
    unfold mass at hle hm' ⊢; linarith
  linarith

/-! ### The enumeration -/

/-- The ten seven-prime sets `A = P ∖ {max P}` in the mass window (`prod/listA_k8.txt`). -/
def listA8 : List (Finset ℕ) :=
  [{3, 5, 7, 11, 13, 17, 19}, {3, 5, 7, 11, 13, 17, 23}, {3, 5, 7, 11, 13, 17, 29},
   {3, 5, 7, 11, 13, 17, 31}, {3, 5, 7, 11, 13, 17, 37}, {3, 5, 7, 11, 13, 17, 41},
   {3, 5, 7, 11, 13, 17, 43}, {3, 5, 7, 11, 13, 19, 23}, {3, 5, 7, 11, 13, 19, 29},
   {3, 5, 7, 11, 13, 19, 31}]

lemma listA8R_toFinset : ∀ L ∈ listA8R, L.toFinset ∈ listA8 := by decide +kernel

/-- (F2) + window + enumeration, formerly a computer-assisted hypothesis, now proved. -/
def EightWindow : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → P.card = 8 →
    ∃ z ∈ P, 167 < z ∧ (P.erase z) ∈ listA8

/-- **The window for `k = 8`** (no hypothesis beyond the solution and `|U| = 61`). -/
theorem eight_window : EightWindow := by
  intro P Q h hc h8
  have hne : P.Nonempty := Finset.card_pos.mp (by rw [h8]; norm_num)
  set z := P.max' hne with hzdef
  have hzP : z ∈ P := Finset.max'_mem P hne
  have hz : ∀ p ∈ P, p ≤ z := fun p hp => Finset.le_max' P p hp
  have hbig := l61_eight_z_big h hc h8 hz
  refine ⟨z, hzP, by omega, ?_⟩
  set A := P.erase z with hA
  have h2 : 2 ∉ P := l61_two_not_mem_even h hc (by rw [h8]; decide)
  have hAp : ∀ a ∈ A, a.Prime := fun a ha => h.1 a (Finset.mem_of_mem_erase ha)
  have hA7 : A.card = 7 := by rw [hA, Finset.card_erase_of_mem hzP, h8]
  have hA2 : 2 ∉ A := fun h' => h2 (Finset.mem_of_mem_erase h')
  have hm := l61_eight_mass_A h hc h8 hzP hz
  have h47 := le47_of_mass hAp hA7 hA2 hm
  have hsorted : (A.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hsub : (A.sort (· ≤ ·)).Sublist odd47 := by
    refine sublist_of_pairwise_lt hsorted odd47_pairwise ?_
    intro x hx
    have hxA : x ∈ A := (Finset.mem_sort (· ≤ ·)).mp hx
    exact mem_odd47 (hAp x hxA) (fun e => hA2 (e ▸ hxA)) (h47 x hxA)
  have hlen : (A.sort (· ≤ ·)).length = 7 := by rw [Finset.length_sort, hA7]
  have hrs : (9254 : ℚ) / 10000 < rsum (A.sort (· ≤ ·)) := by
    rw [rsum_sort]; exact hm
  have hL := listA8R_toFinset _ (search8 hsub hlen hrs)
  rwa [List.toFinset_reverse, Finset.sort_toFinset] at hL

/-! ### The first-order kills and the residual -/

/-- The four sets not killed by `q ∣ N(A)`. -/
def residual8 : List (Finset ℕ) :=
  [{3, 5, 7, 11, 13, 17, 31}, {3, 5, 7, 11, 13, 17, 37}, {3, 5, 7, 11, 13, 17, 43},
   {3, 5, 7, 11, 13, 19, 23}]

/-- Part I / Part II for the four residual sets, computer-assisted (hypothesis, not proved here). -/
def EightResidual : Prop :=
  ∀ P Q : Finset ℕ, Sol P Q → (P ∪ Q).card = 61 → ∀ z ∈ P, 167 < z → P.erase z ∉ residual8

/-- A killing prime for each of the six other sets (`q ≤ 167`, `q ∉ A`, `q ∣ N(A)`). -/
def kill8 : List (Finset ℕ × ℕ) :=
  [({3, 5, 7, 11, 13, 17, 19}, 59), ({3, 5, 7, 11, 13, 17, 23}, 151),
   ({3, 5, 7, 11, 13, 17, 29}, 23), ({3, 5, 7, 11, 13, 17, 41}, 29),
   ({3, 5, 7, 11, 13, 19, 29}, 163), ({3, 5, 7, 11, 13, 19, 31}, 37)]

theorem kill8_ok : ∀ e ∈ kill8, e.2.Prime ∧ e.2 ≤ 167 ∧ e.2 ∉ e.1 ∧ e.2 ∣ csum e.1 := by
  intro e he
  simp only [kill8, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩

theorem listA8_split :
    ∀ A ∈ listA8, A ∈ residual8 ∨ ∃ q ∈ [59, 151, 23, 29, 163, 37], (A, q) ∈ kill8 := by
  decide +kernel

/-- **k = 8, reduced.** Given `cor:l61n167` and the residual computation `EightResidual`, no
solution with `|U| = 61` has a side of exactly eight primes. -/
theorem l61_no_side_eight_of (hR : EightResidual) {P Q : Finset ℕ}
    (h : Sol P Q) (hc : (P ∪ Q).card = 61) (h8 : P.card = 8)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) : False := by
  obtain ⟨z, hzP, hz, hA⟩ := eight_window P Q h hc h8
  rcases listA8_split _ hA with hres | ⟨q, -, hq⟩
  · exact hR P Q h hc z hzP hz hres
  · obtain ⟨hqp, hq167, hqA, hdiv⟩ := kill8_ok _ hq
    have hPA : P = P.erase z ∪ {z} := (union_erase_singleton hzP).symm
    exact local_law_kill_Q0 h h167 hqp hq167 hqA hz (Finset.notMem_erase z P) hPA hdiv

end Erdos307
