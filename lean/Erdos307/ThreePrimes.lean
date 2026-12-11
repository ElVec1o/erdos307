import Erdos307.L61Cores
import Erdos307.Closed
import Erdos307.Mod8

/-!
# Three primes on one side force 209

`prop:three`: if one member of a two-cycle has exactly three primes, then `|U| ≥ 209`.

Proof (the paper's). Let `A = ∏P` have three primes, `g` the largest, `S = P ∖ {g}`,
`x = σ(S)`. The barrier (`erdos307_barrier_closed`: `(∏P)² ≥ 4·10¹¹²`) gives `g > 10¹²`, so
`σ(B) = 1/σ(A) > 1/(x + δ)` with `δ = 10⁻¹²`.
* `A` even, `S = {2, p}`: `B = (p+2) g + 2p`, so the primes of `B` avoid `2`, `p` and the
  primes of `p + 2`; `ω(B)` is even (`omega_even_of_even_derivative`). If `|U| ≤ 208` then
  `ω(B) ≤ 204`, and 204 primes avoiding `{2, p, ℓ}` (`ℓ ∣ p + 2`) have mass below `1/(x + δ)`
  for `p = 3, 5, 7, 11`; for `p ≥ 13`, avoiding `2` alone and `x ≤ 1/2 + 1/13`.
* `A` odd: `x ≤ 1/3 + 1/5`, and the `|U| - 1 ≤ 207` primes of `S ∪ B` have mass
  `> x + 1/(x + δ) ≥ 2.3 - δ`, more than any 207 primes have.

The mass bound for a set `B` of primes is the table bound
`σ(B) ≤ ∑_{p < 1280, p ∉ X} (1/p - 1/1280) + |B|/1280` (`mass_le_tbl`), the device of Qiao's
`ThreeSide.lean` (YichengQiao/erdos307-lean, which proves 208). Here the table runs over an
explicit list of the 207 primes below 1280, certified complete by `primesCheck_true` (every other
`n < 1280` has a divisor below 36), and each numerical comparison is one kernel evaluation in
exact rational arithmetic. The extra unit over 208 is the parity of `ω(B)`.

Paper: Proposition `prop:three`.
-/

namespace Erdos307

open Finset

/-- The primes below `1280` (there are `207`). -/
def primesBelow1280 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279]

/-- `n` has a divisor `d` with `2 ≤ d < min(n, 36)`. -/
def isCompSmall (n : ℕ) : Bool := (List.range 36).any (fun d => 2 ≤ d && d < n && n % d == 0)

/-- Every `n < 1280` is `< 2`, has a small divisor, or is in the list. -/
def primesCheck : Bool :=
  (List.range 1280).all (fun n => n < 2 || isCompSmall n || primesBelow1280.contains n)

set_option maxRecDepth 100000 in
theorem primesCheck_true : primesCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem primesBelow1280_nodup : primesBelow1280.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem primesBelow1280_bounds : ∀ p ∈ primesBelow1280, 0 < p ∧ p < 1280 := by decide +kernel

theorem prime_mem_primesBelow1280 {n : ℕ} (hn : n < 1280) (hp : n.Prime) :
    n ∈ primesBelow1280 := by
  have h := primesCheck_true
  unfold primesCheck at h
  rw [List.all_eq_true] at h
  have h' := h n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h'
  rcases h' with (h2 | hc) | hm
  · exact absurd hp.two_le (by omega)
  · exfalso
    unfold isCompSmall at hc
    rw [List.any_eq_true] at hc
    obtain ⟨d, -, hdd⟩ := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdd
    obtain ⟨⟨h2d, hdn⟩, hmod⟩ := hdd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact hm

/-- The table: `∑ (1/p - 1/1280)` over the primes below `1280` outside `X`. -/
def tbl (X : List ℕ) : ℚ :=
  ((primesBelow1280.filter (fun p => !(X.contains p))).map
    (fun p : ℕ => ((p : ℚ)⁻¹ - (1280 : ℚ)⁻¹))).sum

/-- **The table bound.** A set `B` of primes avoiding `X` has `σ(B) ≤ tbl X + |B|/1280`. -/
theorem mass_le_tbl {B : Finset ℕ} {X : List ℕ} (hB : ∀ p ∈ B, p.Prime) (hX : ∀ p ∈ B, p ∉ X) :
    mass B ≤ tbl X + (B.card : ℚ) / 1280 := by
  set f : ℕ → ℚ := fun p => (p : ℚ)⁻¹ - (1280 : ℚ)⁻¹ with hf
  have e : mass B = ∑ p ∈ B, f p + (B.card : ℚ) / 1280 := by
    unfold mass
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun p => p < 1280) f
  have hneg : ∑ p ∈ B.filter (fun p => ¬ p < 1280), f p ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    rw [Finset.mem_filter] at hp
    have h1 : (1280 : ℚ) ≤ p := by exact_mod_cast (not_lt.mp hp.2)
    simp only [hf, sub_nonpos]
    exact inv_anti₀ (by norm_num) h1
  set L := primesBelow1280.filter (fun p => !(X.contains p)) with hL
  have hsub : B.filter (fun p => p < 1280) ⊆ L.toFinset := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [List.mem_toFinset, hL, List.mem_filter]
    refine ⟨prime_mem_primesBelow1280 hp.2 (hB p hp.1), ?_⟩
    simpa [List.contains_iff_mem] using hX p hp.1
  have hnn : ∀ p ∈ L.toFinset, p ∉ B.filter (fun p => p < 1280) → 0 ≤ f p := by
    intro p hp _
    rw [List.mem_toFinset, hL, List.mem_filter] at hp
    obtain ⟨h0, h1⟩ := primesBelow1280_bounds p hp.1
    have h0' : (0 : ℚ) < p := by exact_mod_cast h0
    have h1' : (p : ℚ) ≤ 1280 := by exact_mod_cast h1.le
    simp only [hf, sub_nonneg]
    exact inv_anti₀ h0' h1'
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hLsum : ∑ p ∈ L.toFinset, f p = (L.map f).sum :=
    List.sum_toFinset f (primesBelow1280_nodup.filter _)
  have ht : tbl X = (L.map f).sum := by simp only [tbl, hL, hf]
  linarith

/-! ### The six numerical comparisons (one kernel evaluation each) -/

set_option maxRecDepth 100000 in
theorem tbl_p3 : tbl [2, 3, 5] + 204 / 1280 < 1 / (1 / 2 + ((3 : ℕ) : ℚ)⁻¹ + 1 / 10 ^ 12) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tbl_p5 : tbl [2, 5, 7] + 204 / 1280 < 1 / (1 / 2 + ((5 : ℕ) : ℚ)⁻¹ + 1 / 10 ^ 12) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tbl_p7 : tbl [2, 7, 3] + 204 / 1280 < 1 / (1 / 2 + ((7 : ℕ) : ℚ)⁻¹ + 1 / 10 ^ 12) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tbl_p11 :
    tbl [2, 11, 13] + 204 / 1280 < 1 / (1 / 2 + ((11 : ℕ) : ℚ)⁻¹ + 1 / 10 ^ 12) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tbl_p13 : tbl [2] + 204 / 1280 < 1 / (1 / 2 + 1 / 13 + 1 / 10 ^ 12) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tbl_odd : tbl [] + 207 / 1280 < 23 / 10 - 1 / 10 ^ 12 := by
  decide +kernel

/-! ### The proposition -/

lemma two_odd_primes_mass {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ha2 : a ≠ 2) (hb2 : b ≠ 2)
    (hab : a < b) : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ 1 / 3 + 1 / 5 := by
  have ha3 : 3 ≤ a := by have := ha.two_le; omega
  have hbo : b % 2 = 1 := hb.eq_two_or_odd.resolve_left hb2
  have hb5 : 5 ≤ b := by omega
  have i1 : (a : ℚ)⁻¹ ≤ 1 / 3 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast ha3)
  have i2 : (b : ℚ)⁻¹ ≤ 1 / 5 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hb5)
  linarith

/-- **`prop:three`.** If one member of a two-cycle has exactly three primes, `|U| ≥ 209`. -/
theorem three_primes_209 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (h3 : P.card = 3) :
    209 ≤ (P ∪ Q).card := by
  by_contra hlt
  push Not at hlt
  have hs : Sol P Q := ⟨hP, hQ, heq⟩
  obtain ⟨hdisj, h1, h2⟩ := hs.structure
  have hQne : Q.Nonempty := by
    rcases Q.eq_empty_or_nonempty with he | hne
    · rw [he] at heq; simp at heq
    · exact hne
  have hbar := erdos307_barrier_closed hP hQ hQne heq
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  set g := P.max' hPne with hgdef
  have hgP : g ∈ P := Finset.max'_mem P hPne
  have hgle : ∀ x ∈ P, x ≤ g := fun x hx => Finset.le_max' P x hx
  have hg12 : 10 ^ 12 < g := by
    by_contra hle
    push Not at hle
    have hd : dprod P ≤ g ^ 3 := by
      unfold dprod; rw [← h3]; exact Finset.prod_le_pow_card P (fun x => x) g hgle
    have hd' : dprod P ≤ 10 ^ 36 :=
      le_trans hd (le_trans (Nat.pow_le_pow_left hle 3) (by norm_num))
    have : (dprod P : ℚ) ≤ 10 ^ 36 := by exact_mod_cast hd'
    have h0 : (0 : ℚ) ≤ dprod P := by positivity
    nlinarith
  set S := P.erase g with hSdef
  have hS2 : S.card = 2 := by rw [hSdef, Finset.card_erase_of_mem hgP, h3]
  have hSP : ∀ x ∈ S, x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
  have hmP : mass P = mass S + (g : ℚ)⁻¹ := by rw [hSdef, mass_erase hgP]; ring
  have hδ : (g : ℚ)⁻¹ < 1 / 10 ^ 12 := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hg12)
  have hmS : 0 < mass S := by
    unfold mass
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact Finset.sum_pos (fun p hp => by
      have := (hP p (hSP p hp)).pos; positivity) ⟨x, hx⟩
  have hmQ : 1 / (mass S + 1 / 10 ^ 12) < mass Q := by
    have hm : mass P * mass Q = 1 := heq
    have hgpos : (0 : ℚ) < (g : ℚ)⁻¹ := by
      have : (0 : ℚ) < g := by exact_mod_cast (by omega : 0 < g)
      positivity
    have hmPpos : 0 < mass P := by rw [hmP]; positivity
    have hQe : mass Q = 1 / mass P := by
      rw [eq_div_iff hmPpos.ne']; linarith
    rw [hQe]
    apply one_div_lt_one_div_of_lt hmPpos
    rw [hmP]; linarith
  have hcardU : (P ∪ Q).card = 3 + Q.card := by
    rw [Finset.card_union_of_disjoint hdisj, h3]
  by_cases h2P : 2 ∈ P
  · -- the even member `A = 2pg`
    have h2S : 2 ∈ S := Finset.mem_erase.mpr ⟨by omega, h2P⟩
    obtain ⟨p, hp1⟩ := Finset.card_eq_one.mp
      (show (S.erase 2).card = 1 by rw [Finset.card_erase_of_mem h2S, hS2])
    have hpS' : p ∈ S.erase 2 := by rw [hp1]; exact Finset.mem_singleton_self p
    have hpS : p ∈ S := Finset.mem_of_mem_erase hpS'
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hpS'
    have hSeq : S = {p} ∪ {2} := by
      rw [← union_erase_singleton h2S, hp1]
    have hpp : p.Prime := hP p (hSP p hpS)
    have h2n : (2 : ℕ) ∉ ({p} : Finset ℕ) := by simp [Ne.symm hp2]
    have hmS' : mass S = 1 / 2 + (p : ℚ)⁻¹ := by
      rw [hSeq]; unfold mass
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h2n)]
      simp; ring
    have hcS : csum S = p + 2 := by
      rw [hSeq, csum_insert_prime h2n (by norm_num)]
      simp [csum, dprod, Nat.div_self hpp.pos]; ring
    have hdS : dprod S = 2 * p := by
      rw [hSeq, dprod_insert_prime h2n]; simp [dprod]; ring
    have hgS : g ∉ S := Finset.notMem_erase g P
    have hPeq : P = S ∪ {g} := (union_erase_singleton hgP).symm
    have hdQ : dprod Q = g * (p + 2) + 2 * p := by
      rw [← h1, hPeq, csum_insert_prime hgS (by omega), hcS, hdS]
    have hQodd : ∀ q ∈ Q, q ≠ 2 := fun q hq h =>
      Finset.disjoint_right.mp hdisj hq (h ▸ h2P)
    have hQp : ∀ q ∈ Q, q ≠ p := fun q hq h =>
      Finset.disjoint_right.mp hdisj hq (h ▸ hSP p hpS)
    have hQl : ∀ q ∈ Q, ¬ q ∣ p + 2 := by
      intro q hq hdiv
      have hqd : q ∣ dprod Q := Finset.dvd_prod_of_mem _ hq
      rw [hdQ] at hqd
      have h2p : q ∣ 2 * p := (Nat.dvd_add_right (Dvd.dvd.mul_left hdiv g)).mp hqd
      rcases (Nat.Prime.dvd_mul (hQ q hq)).mp h2p with h | h
      · exact hQodd q hq ((Nat.prime_dvd_prime_iff_eq (hQ q hq) Nat.prime_two).mp h)
      · exact hQp q hq ((Nat.prime_dvd_prime_iff_eq (hQ q hq) hpp).mp h)
    have hev : Even Q.card := by
      apply omega_even_of_even_derivative hQ
      · intro q hq; exact (hQ q hq).odd_of_ne_two (hQodd q hq)
      · rw [h2]; exact (even_iff_two_dvd).mpr (Finset.dvd_prod_of_mem _ h2P)
    have hQc : Q.card ≤ 204 := by rcases hev with ⟨k, hk⟩; omega
    have hQc' : (Q.card : ℚ) ≤ 204 := by exact_mod_cast hQc
    have key : ∀ X : List ℕ, (∀ q ∈ Q, q ∉ X) → mass Q ≤ tbl X + 204 / 1280 := by
      intro X hX
      have := mass_le_tbl hQ hX
      linarith
    rw [hmS'] at hmQ
    have hcase : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ 13 ≤ p := by
      rcases Nat.lt_or_ge p 13 with h | h
      · interval_cases p <;> first | omega | (exfalso; norm_num at hpp)
      · omega
    rcases hcase with rfl | rfl | rfl | rfl | h13
    · have := key [2, 3, 5] (fun q hq hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> subst h
        exacts [hQodd _ hq rfl, hQp _ hq rfl, hQl _ hq (by norm_num)])
      linarith [tbl_p3]
    · have := key [2, 5, 7] (fun q hq hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> subst h
        exacts [hQodd _ hq rfl, hQp _ hq rfl, hQl _ hq (by norm_num)])
      linarith [tbl_p5]
    · have := key [2, 7, 3] (fun q hq hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> subst h
        exacts [hQodd _ hq rfl, hQp _ hq rfl, hQl _ hq (by norm_num)])
      linarith [tbl_p7]
    · have := key [2, 11, 13] (fun q hq hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> subst h
        exacts [hQodd _ hq rfl, hQp _ hq rfl, hQl _ hq (by norm_num)])
      linarith [tbl_p11]
    · have := key [2] (fun q hq hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hQodd _ hq hm)
      have hpinv : (p : ℚ)⁻¹ ≤ 1 / 13 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h13)
      have hmono : 1 / (1 / 2 + 1 / 13 + 1 / 10 ^ 12 : ℚ) ≤
          1 / (1 / 2 + (p : ℚ)⁻¹ + 1 / 10 ^ 12) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [tbl_p13]
  · -- the odd member
    have hSodd : ∀ x ∈ S, x.Prime ∧ x ≠ 2 := fun x hx =>
      ⟨hP x (hSP x hx), fun h => h2P (h ▸ hSP x hx)⟩
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS2
    have haS : a ∈ S := by rw [hSab]; simp
    have hbS : b ∈ S := by rw [hSab]; simp
    have hmSab : mass S = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
      rw [hSab]; unfold mass; rw [Finset.sum_pair hab]
    have hx : mass S ≤ 1 / 3 + 1 / 5 := by
      rw [hmSab]
      rcases lt_or_gt_of_ne hab with h | h
      · exact two_odd_primes_mass (hSodd a haS).1 (hSodd b hbS).1 (hSodd a haS).2
          (hSodd b hbS).2 h
      · rw [add_comm]
        exact two_odd_primes_mass (hSodd b hbS).1 (hSodd a haS).1 (hSodd b hbS).2
          (hSodd a haS).2 h
    have hdSQ : Disjoint S Q :=
      Finset.disjoint_of_subset_left (fun x hx => hSP x hx) hdisj
    have hV : ∀ x ∈ S ∪ Q, x.Prime := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (hSodd x h).1
      · exact hQ x h
    have hVc : ((S ∪ Q).card : ℚ) ≤ 207 := by
      rw [Finset.card_union_of_disjoint hdSQ, hS2]
      exact_mod_cast (by omega : 2 + Q.card ≤ 207)
    have hup := mass_le_tbl (X := []) hV (fun _ _ h => by simp at h)
    have hVm : mass (S ∪ Q) = mass S + mass Q := by
      unfold mass; exact Finset.sum_union hdSQ
    set y := mass S + 1 / 10 ^ 12 with hy
    have hy0 : 0 < y := by positivity
    have hy54 : y ≤ 54 / 100 := by rw [hy]; linarith
    have hinv : 23 / 10 - y ≤ 1 / y := by
      rw [le_div_iff₀ hy0]
      nlinarith [mul_nonneg (sub_nonneg.2 hy54) (by linarith : (0 : ℚ) ≤ 176 / 100 - y)]
    linarith [tbl_odd]

end Erdos307
