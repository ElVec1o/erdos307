import Erdos307.L61SideCases
import Erdos307.L61FiveRun

/-!
# Level 61, side of five primes: case (I) proved

`sidePartI_five : SidePartI 5`. Let `P` be the member with five primes, `z = max P`, in case (I).
* (F1) `2 ∈ P`; `A = P ∖ {z} = {2, a, b, c}` with `2 < a < b < c ≤ 3000` odd primes (case (I)).
* Window: `S(A) > 0.9254` (`l61_mass_A_gt`), hence `(a, b)` is one of seven pairs (`prune5`:
  `a ≥ 11` gives `S(A) ≤ 1/2 + 3/11`; `a = 3, b ≥ 23` gives `≤ 1/2 + 1/3 + 1/23 + 1/24`; …).
* `F5.check5_true` (kernel, `L61FiveRun.lean`): for each of the `1015` sets in the window, a prime
  `q ≤ 167` outside `A` divides `N(A)` (excluded by the premise of `SidePartI`, i.e. `lem:l61local`(b)), or
  the certificate `z₀` has `z₀ < M = ∏_{Q₀} q²`, the congruences of `lem:l61local`(b) at every `q ∈ Q₀`, and
  both bounds of `L61ZMax.lean` below `z₀ N(A) D(F)`. Then `M ∣ z − z₀` (`l61_residue_dvd`, with
  `Q₀ = Q ∩ [0, 167]` by `cor:l61n167`) while `0 < z₀ − z < M`: impossible.

So case (I) of `k = 5` rests on `cor:l61n167` only; `l61_no_side_five_of` excludes a member of five primes
from `cor:l61n167` and the two named computations `SidePartII 5`, `SidePartIII 5` (the paper's cases (II),
(III): 5 window candidates / 3 subset tests, and 19,683 tests; `code/level61c/sides`, `part23_k5.out`).

The window here is coarser than the program's (`1015` sets against `922`): the program also bounds the
primes of `U` in `(167, 3000]`. GP (scratchpad `cert5.gp`): `652` sets have a killing prime, the `363` others
have a certificate; the smallest margin `ln(z₀ / z_max)` is `16.2` with the paper's bound and stays positive
with the weaker proved one.

Paper: Proposition `prop:l61sides`, case `k = 5`, case (I). Adds no label (`prop:l61sides` stays partial).
-/

namespace Erdos307
open Finset

/-! ### Lists and finsets -/

lemma lprod_eq (l : List ℕ) : F5.lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => show a * F5.lprod l = (a :: l).prod; rw [List.prod_cons, ih]

lemma foldr_add_eq_sum (l : List ℕ) : l.foldr (· + ·) 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, List.sum_cons, ih]

lemma dprod_toFinset {l : List ℕ} (hl : l.Nodup) : dprod l.toFinset = F5.lprod l := by
  unfold dprod; rw [List.prod_toFinset _ hl, lprod_eq, List.map_id']

lemma csum_toFinset {l : List ℕ} (hl : l.Nodup) : csum l.toFinset = F5.lcsum l := by
  unfold csum; rw [dprod_toFinset hl, List.sum_toFinset _ hl, F5.lcsum, foldr_add_eq_sum]

lemma S167l_nodup : P3000.S167l.Nodup := by decide
lemma S167_sub_l : ∀ x ∈ S167, x ∈ P3000.S167l := by decide

lemma q0_nodup (A : List ℕ) : (F5.q0 A).Nodup := S167l_nodup.filter _

lemma DT21_eq : dprod T21s = F5.DT21 := by decide +kernel
lemma DT20_eq : dprod T20s = F5.DT20 := by decide +kernel

lemma plist_eq : P3000.plist3000 = 2 :: F5.odd3000 := rfl

/-! ### The seven pairs -/

lemma inv_le_of_le {x n : ℕ} (hn : 0 < n) (h : n ≤ x) : (1 : ℚ) / x ≤ 1 / n :=
  one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast h)

theorem prune5 {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (h2a : 2 < a) (hab : a < b) (hbc : b < c)
    (hm : (9254 : ℚ) / 10000 < 1 / 2 + 1 / a + 1 / b + 1 / c) : (a, b) ∈ F5.pairs5 := by
  have ha11 : a < 11 := by
    by_contra h
    push Not at h
    have h1 := inv_le_of_le (by norm_num) h
    have h2 := inv_le_of_le (by norm_num) (show 11 ≤ b by omega)
    have h3 := inv_le_of_le (by norm_num) (show 11 ≤ c by omega)
    linarith
  interval_cases a <;> norm_num at ha
  · -- a = 3
    have hb23 : b < 23 := by
      by_contra h
      push Not at h
      have h2 := inv_le_of_le (by norm_num) h
      have h3 := inv_le_of_le (by norm_num) (show 24 ≤ c by omega)
      norm_num at hm h2 h3
      linarith
    interval_cases b <;> norm_num at hb <;> decide
  · -- a = 5
    have hb11 : b < 11 := by
      by_contra h
      push Not at h
      have h2 := inv_le_of_le (by norm_num) h
      have h3 := inv_le_of_le (by norm_num) (show 12 ≤ c by omega)
      norm_num at hm h2 h3
      linarith
    interval_cases b <;> norm_num at hb <;> decide
  · -- a = 7
    exfalso
    have h2 := inv_le_of_le (by norm_num) (show 8 ≤ b by omega)
    have h3 := inv_le_of_le (by norm_num) (show 9 ≤ c by omega)
    norm_num at hm h2 h3
    linarith

/-! ### Case (I) for `k = 5` -/

theorem sidePartI_five : SidePartI 5 := by
  intro P Q h hc hk h167 z hzP hz hz7 hI hnokill
  obtain ⟨hdisj, -, -⟩ := h.structure
  set A := P.erase z with hAdef
  have h2P : 2 ∈ P := l61_two_mem_odd h hc (by rw [hk]; decide)
  have h2A : 2 ∈ A := Finset.mem_erase.mpr ⟨by omega, h2P⟩
  have hA4 : A.card = 4 := by rw [hAdef, Finset.card_erase_of_mem hzP, hk]
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => h.1 x (Finset.mem_of_mem_erase hx)
  have hA3000 : ∀ x ∈ A, x ≤ 3000 := by
    intro x hx
    have hxU : x ∈ (P ∪ Q).erase z :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)⟩
    rcases hI x hxU with h1 | ⟨hxQ, -⟩
    · exact h1
    · exact absurd hxQ (Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hx))
  have hmA := l61_mass_A_gt h hc hzP hz (by omega)
  -- the three odd primes, sorted
  set B := A.erase 2 with hBdef
  have hB3 : B.card = 3 := by rw [hBdef, Finset.card_erase_of_mem h2A, hA4]
  have hlen : (B.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hB3]
  have hsorted : (B.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  obtain ⟨a, b, c, hL⟩ : ∃ a b c, B.sort (· ≤ ·) = [a, b, c] := by
    rcases hs : B.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> rw [hs] at hlen <;>
      simp at hlen
    exact ⟨a, b, c, rfl⟩
  rw [hL] at hsorted
  have hab : a < b := by simp at hsorted; omega
  have hbc : b < c := by simp at hsorted; omega
  have hmemB : ∀ x, x ∈ B ↔ x = a ∨ x = b ∨ x = c := by
    intro x; rw [← Finset.mem_sort (· ≤ ·), hL]; simp
  have haB : a ∈ B := (hmemB a).mpr (Or.inl rfl)
  have hbB : b ∈ B := (hmemB b).mpr (Or.inr (Or.inl rfl))
  have hcB : c ∈ B := (hmemB c).mpr (Or.inr (Or.inr rfl))
  have hBA : ∀ x ∈ B, x ∈ A ∧ x ≠ 2 := fun x hx => ⟨Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1⟩
  have ha := hAp a (hBA a haB).1
  have hb := hAp b (hBA b hbB).1
  have hcp := hAp c (hBA c hcB).1
  have h2a : 2 < a := by have := ha.two_le; have := (hBA a haB).2; omega
  have hc3000 := hA3000 c (hBA c hcB).1
  -- A as a list
  have hAl : A = [2, c, b, a].toFinset := by
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hx2 : x = 2
      · exact Or.inl hx2
      · have := (hmemB x).mp (Finset.mem_erase.mpr ⟨hx2, hx⟩); tauto
    · rintro (rfl | rfl | rfl | rfl | h0)
      · exact h2A
      · exact (hBA _ hcB).1
      · exact (hBA _ hbB).1
      · exact (hBA _ haB).1
      · simp at h0
  have hnd : [2, c, b, a].Nodup := by simp; omega
  -- the window, as integers
  have hmass4 : mass A = 1 / 2 + 1 / a + 1 / b + 1 / c := by
    rw [hAl]; unfold mass
    rw [List.sum_toFinset _ hnd]; simp; ring
  have hwin : 9254 * F5.lprod [2, c, b, a] < 10000 * F5.lcsum [2, c, b, a] := by
    have hre := recipSum_eq A hAp
    rw [hAl, dprod_toFinset hnd, csum_toFinset hnd] at hre
    have hpos : (0 : ℚ) < F5.lprod [2, c, b, a] := by
      rw [← dprod_toFinset hnd, ← hAl]; exact_mod_cast dprod_pos hAp
    have h1 : (9254 : ℚ) / 10000 < (F5.lcsum [2, c, b, a] : ℚ) / F5.lprod [2, c, b, a] := by
      rw [← hre]; have h0 := hmA; rw [← hAdef, hAl] at h0; unfold mass at h0; exact h0
    rw [div_lt_div_iff₀ (by norm_num) hpos] at h1
    exact_mod_cast (by linarith : (9254 : ℚ) * F5.lprod [2, c, b, a] < 10000 * F5.lcsum [2, c, b, a])
  have hpair := prune5 ha hb h2a hab hbc (by rw [← hmass4]; exact hmA)
  have hcodd : c ∈ F5.odd3000 := by
    have := prime_mem_plist3000 hc3000 hcp
    rw [plist_eq, List.mem_cons] at this
    rcases this with h0 | h0
    · omega
    · exact h0
  -- the kernel run
  have hrun := F5.check5_true
  unfold F5.check5 at hrun
  rw [List.all_eq_true] at hrun
  have hrun2 := hrun (a, b) hpair
  simp only [List.all_eq_true] at hrun2
  have hleaf0 := hrun2 c hcodd
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hleaf0
  have hleaf : F5.leaf5 [c, b, a] = true := by
    rcases hleaf0 with (h0 | h0) | h0
    · exact absurd hbc h0
    · exact absurd hwin h0
    · exact h0
  -- z > 167, and Q₀
  have hz167 : 167 < z := by omega
  have hQ0eq : (F5.q0 [2, c, b, a]).toFinset = Q.filter (· ≤ 167) := by
    ext q
    simp only [List.mem_toFinset, F5.q0, List.mem_filter, Bool.not_eq_true', Finset.mem_filter]
    constructor
    · rintro ⟨hqS, hqA⟩
      have hqS' : q ∈ S167 := S167l_sub q hqS
      have hqp := S167_prime q hqS'
      have hq167 := S167_le q hqS'
      have hqA' : q ∉ A := by
        rw [hAl, List.mem_toFinset]; intro hm
        have : ([2, c, b, a].contains q) = true := List.contains_iff_mem.mpr hm
        rw [this] at hqA; exact absurd hqA (by decide)
      have hqP : q ∉ P := by
        intro hqP; exact hqA' (Finset.mem_erase.mpr ⟨by omega, hqP⟩)
      rcases Finset.mem_union.mp (h167 q hqp hq167) with h0 | h0
      · exact absurd h0 hqP
      · exact ⟨h0, hq167⟩
    · rintro ⟨hqQ, hq167⟩
      have hqp := h.2.1 q hqQ
      refine ⟨S167_sub_l q (mem_S167 hqp hq167), ?_⟩
      have hqA : q ∉ A := fun hm => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hm) hqQ
      rw [hAl, List.mem_toFinset] at hqA
      cases hcq : [2, c, b, a].contains q
      · rfl
      · exact absurd (List.contains_iff_mem.mp hcq) hqA
  rw [F5.leaf5, Bool.or_eq_true] at hleaf
  rcases hleaf with hkill | hcert
  · -- a killing prime
    unfold F5.kill at hkill
    rw [List.any_eq_true] at hkill
    obtain ⟨q, hq, hqd⟩ := hkill
    have hqF : q ∈ Q.filter (· ≤ 167) := by rw [← hQ0eq]; exact List.mem_toFinset.mpr hq
    obtain ⟨hqQ, hq167⟩ := Finset.mem_filter.mp hqF
    have hdvd : q ∣ csum A := by
      rw [hAl, csum_toFinset hnd]
      exact Nat.dvd_of_mod_eq_zero (by simpa using hqd)
    exact hnokill q (h.2.1 q hqQ) hq167 (fun hqP => Finset.disjoint_left.mp hdisj hqP hqQ) hdvd
  · -- a certificate
    cases hlk : F5.certs5.lookup [c, b, a] with
    | none => rw [hlk] at hcert; exact absurd hcert (by simp)
    | some z0 =>
      rw [hlk] at hcert
      simp only [F5.certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hcert
      obtain ⟨⟨⟨hzM, hcong⟩, hb21⟩, hb20⟩ := hcert
      set A' := [2, c, b, a] with hA'
      set Q0 := Q.filter (· ≤ 167) with hQ0
      have hQ0sub : Q0 ⊆ Q := Finset.filter_subset _ _
      have hDQ0 : dprod Q0 = F5.lprod (F5.q0 A') := by
        rw [← hQ0eq, dprod_toFinset (q0_nodup _)]
      have hFeq : (P.erase z).filter (fun p => ¬ p ≤ 167) =
          (A'.filter (fun p => !(decide (p ≤ 167)))).toFinset := by
        rw [List.toFinset_filter, ← hAl, hAdef]; ext x; simp
      have hFnd : (A'.filter (fun p => !(decide (p ≤ 167)))).Nodup := hnd.filter _
      have hDF : dprod ((P.erase z).filter (fun p => ¬ p ≤ 167)) =
          F5.lprod (A'.filter (fun p => !(decide (p ≤ 167)))) := by
        rw [hFeq, dprod_toFinset hFnd]
      have hN : csum (P.erase z) = F5.lcsum A' := by rw [← hAdef, hAl, csum_toFinset hnd]
      have hD : dprod (P.erase z) = F5.lprod A' := by rw [← hAdef, hAl, dprod_toFinset hnd]
      -- z < z0
      have hNpos : 0 < F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167)))) := by
        rw [← hN, ← hDF]
        exact Nat.mul_pos (by
          have hre := recipSum_eq A hAp
          have : 0 < csum A := by
            by_contra h0; push Not at h0
            have h00 : csum A = 0 := by omega
            rw [h00] at hre; simp at hre
            have : (0 : ℚ) < mass A := by linarith
            unfold mass at this; linarith
          exact this)
          (dprod_pos (fun x hx => hAp x (Finset.mem_filter.mp hx).1))
      have hzz0 : z < z0 := by
        rcases caseI_split h hc hzP (by omega) hI with hall | ⟨u, huQ, hu3, hu30, hrest⟩
        · have hb := l61_zmax_noU h hc h167 hzP hz7 hall
          rw [hN, hDF, hDQ0, DT21_eq] at hb
          have : z * (F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167))))) <
              z0 * (F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167))))) := by
            calc _ = z * F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167)))) := by ring
              _ < _ := lt_of_lt_of_le hb hb21
              _ = _ := by ring
          exact Nat.lt_of_mul_lt_mul_right this
        · have hb := l61_zmax_uQ h hc h167 hzP hz7 huQ hu3 hu30 hrest
          rw [hN, hDF, hDQ0, DT20_eq] at hb
          have : z * (F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167))))) <
              z0 * (F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167))))) := by
            calc _ = z * F5.lcsum A' * F5.lprod (A'.filter (fun p => !(decide (p ≤ 167)))) := by ring
              _ < _ := lt_of_lt_of_le hb hb20
              _ = _ := by ring
          exact Nat.lt_of_mul_lt_mul_right this
      -- the congruences
      have hz0c : ∀ q ∈ Q0, (q : ℤ) ^ 2 ∣ (z0 : ℤ) * ((q : ℤ) * dprod (P.erase z) - csum (P.erase z)) -
          dprod (P.erase z) := by
        intro q hq
        have hq' : q ∈ F5.q0 A' := by rw [← List.mem_toFinset, hQ0eq]; exact hq
        obtain ⟨hle, hmod⟩ := hcong q hq'
        rw [hN, hD]
        have hmodeq : Nat.ModEq (q * q) (z0 * (q * F5.lprod A' - F5.lcsum A')) (F5.lprod A') := hmod
        have hdv := (Nat.ModEq.dvd hmodeq.symm)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul] at hdv
        rw [sq]
        exact hdv
      have hPA : P = P.erase z ∪ {z} := (union_erase_singleton hzP).symm
      have hdiv := l61_residue_dvd h (Finset.notMem_erase z P) hPA hQ0sub hz0c
      -- M
      have hMeq : (∏ q ∈ Q0, (q : ℤ) ^ 2) = ((F5.lprod ((F5.q0 A').map (fun q => q * q)) : ℕ) : ℤ) := by
        rw [← hQ0eq, List.prod_toFinset _ (q0_nodup _), lprod_eq, Nat.cast_list_prod, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        simp [sq]
      rw [hMeq] at hdiv
      have hlt0 : |((z : ℤ) - z0)| < ((F5.lprod ((F5.q0 A').map (fun q => q * q)) : ℕ) : ℤ) := by
        rw [abs_sub_comm, abs_of_pos (by omega)]
        have : (z0 : ℤ) < F5.lprod ((F5.q0 A').map (fun q => q * q)) := by exact_mod_cast hzM
        omega
      have := Int.eq_zero_of_abs_lt_dvd hdiv hlt0
      omega

/-- **`k = 5`, reduced** to `cor:l61n167` (as a hypothesis) and the two named computations of cases (II),
(III); case (I) is proved (`sidePartI_five`). -/
theorem l61_no_side_five_of (hII : SidePartII 5) (hIII : SidePartIII 5)
    {P Q : Finset ℕ} (h : Sol P Q) (hc : (P ∪ Q).card = 61) (hk : P.card = 5)
    (h167 : ∀ p, p.Prime → p ≤ 167 → p ∈ P ∪ Q) : False :=
  l61_no_side_of sidePartI_five hII hIII h hc hk h167
    (fun z _ hz => le_trans (by norm_num) (l61_Z5 h hc hk hz))

end Erdos307
