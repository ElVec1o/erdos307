import Erdos307.KillSearch
import Erdos307.Count59Run
import Mathlib.Tactic.NormNum.Prime

/-!
# The level-59 count, from the two pins

`cor:count59`. The admissible supports at level `59` (sets `U` of `59` primes with `σ(U) > 2`) are
exactly the sets `{p ≤ 167} ∪ S` with `S` a set of `20` primes in `(167, 787]` and
`∑_{p ∈ S} 1/p ≥ 2 − T₃₉` (equality is impossible, `level59_ne_two`), and there are `49,961` of them.

* `countA` counts the leaves of the pruned search of `KillSearch.enumA` without building them;
  `countA_eq` proves that it counts the `need`-element sublists `V` of the pool with
  `thrM ≤ cur + wsum V` (the pruning is sound by `wsum_sublist_le`), and `countA_run` evaluates
  `countA pool99 20 0 = 49961` in the kernel (`decide +kernel` in the import-free module `Count59Run`, 10 s, 1.9 GB).
* `pool99_facts`: the pool is the `99` primes in `(167, 787]` (and every prime of `(167, 795]` is in
  it, `pool99_complete`).
* `level59_iff`: a `59`-set of primes has `σ(U) > 2` iff `U = forced39 ∪ V` for a `20`-element
  sublist `V` of the pool with `T₃₉ + σ(V) ≥ 2`.
* `count59`: there is a duplicate-free list of exactly `49,961` sets that are exactly the admissible
  supports.

Paper: Corollary `cor:count59`.
-/

namespace Erdos307
open Finset

/-- The number of leaves of `enumA l need cur chosen`, without building them. -/
def countA : List ℕ → ℕ → ℕ → ℕ
  | _, 0, cur => if thrM ≤ cur then 1 else 0
  | [], _ + 1, _ => 0
  | x :: xs, need + 1, cur =>
    if cur + wsum ((x :: xs).take (need + 1)) < thrM then 0
    else countA xs need (cur + wt x) + countA xs (need + 1) cur

/-- The copy in `Count59Run` is the same function on the same data. -/
lemma thrM_eq_C59 : thrM = C59.thrM := rfl

lemma wt_eq_C59 (x : ℕ) : wt x = C59.wt x := rfl

lemma wsum_eq_C59 (l : List ℕ) : wsum l = C59.wsum l := by
  have hf : wt = C59.wt := funext wt_eq_C59
  simp only [wsum, C59.wsum, hf]

theorem countA_eq_C59 : ∀ l n c, countA l n c = C59.countA l n c := by
  intro l
  induction l with
  | nil => intro n c; cases n <;> simp [countA, C59.countA, thrM_eq_C59]
  | cons x xs ih =>
    intro n c
    cases n with
    | zero => simp [countA, C59.countA, thrM_eq_C59]
    | succ n => simp only [countA, C59.countA, ih, wsum_eq_C59, wt_eq_C59, thrM_eq_C59]

theorem pool99_eq_C59 : pool99 = C59.pool := rfl

/-- The kernel run, transported: `49,961`. -/
theorem countA_run : countA pool99 20 0 = 49961 := by
  rw [countA_eq_C59, pool99_eq_C59]; exact C59.countA_run

lemma wsum_cons' (x : ℕ) (V : List ℕ) : wsum (x :: V) = wt x + wsum V := by simp [wsum]

/-- `countA` counts the qualifying sublists. -/
theorem countA_eq : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, 0 < x) →
    (∀ x ∈ l, x ∣ Mscale) → ∀ (need cur : ℕ), countA l need cur =
      ((l.sublistsLen need).filter (fun V => decide (thrM ≤ cur + wsum V))).length := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ need cur
    cases need with
    | zero =>
      simp only [countA, List.sublistsLen_zero, wsum, List.map_nil, List.sum_nil, Nat.add_zero]
      split_ifs with h <;> simp [h]
    | succ n => simp [countA]
  | cons x xs ih =>
    intro hs hpos hdvd need cur
    cases need with
    | zero =>
      simp only [countA, List.sublistsLen_zero, wsum, List.map_nil, List.sum_nil, Nat.add_zero]
      split_ifs with h <;> simp [h]
    | succ n =>
      have hs' := (List.pairwise_cons.mp hs).2
      have hpos' : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
      have hdvd' : ∀ y ∈ xs, y ∣ Mscale := fun y hy => hdvd y (List.mem_cons_of_mem _ hy)
      simp only [countA]
      split_ifs with hprune
      · symm
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro V hV
        have hV' := List.mem_sublistsLen.mp hV
        have hle := wsum_sublist_le hs hpos hdvd hV'.1
        rw [hV'.2] at hle
        simp only [decide_eq_true_eq, not_le]
        omega
      · rw [List.sublistsLen_succ_cons, List.filter_append, List.length_append, List.filter_map,
          List.length_map, ih hs' hpos' hdvd' (n + 1) cur, ih hs' hpos' hdvd' n (cur + wt x)]
        have e : ((fun V => decide (thrM ≤ cur + wsum V)) ∘ List.cons x) =
            fun V => decide (thrM ≤ cur + wt x + wsum V) := by
          funext V; simp [Function.comp, wsum_cons', Nat.add_assoc]
        rw [e, Nat.add_comm]

lemma pool99_range : ∀ x ∈ pool99, 167 < x ∧ x ≤ 787 := by decide

set_option maxHeartbeats 4000000 in
lemma pool99_prime : ∀ x ∈ pool99, x.Prime := by
  simp only [pool99, List.forall_mem_cons, List.forall_mem_nil, and_true]
  norm_num

/-- The pool: the `99` primes in `(167, 787]`. -/
lemma pool99_facts : ∀ x ∈ pool99, x.Prime ∧ 167 < x ∧ x ≤ 787 :=
  fun x hx => ⟨pool99_prime x hx, pool99_range x hx⟩

lemma pool99_nodup : pool99.Nodup := pool99_pairwise.imp (fun h => ne_of_lt h)

/-- For a sublist of the pool, the scaled threshold is the rational one. -/
lemma thrM_iff {V : List ℕ} (hV : V.Sublist pool99) : thrM ≤ wsum V ↔ thr ≤ rsum V := by
  have hVp : ∀ x ∈ V, 0 < x := fun x hx => pool99_pos x (hV.subset hx)
  have hVd : ∀ x ∈ V, x ∣ Mscale := fun x hx => pool99_dvd x (hV.subset hx)
  have hM : (0 : ℚ) < Mscale := by unfold Mscale; norm_num
  rw [← Nat.cast_le (α := ℚ), wsum_cast hVp hVd, thrM_cast]
  exact mul_le_mul_iff_right₀ hM

/-- The `59`-set from a pool sublist: nodup, `59` primes, and its mass. -/
lemma pool_set {V : List ℕ} (hV : V.Sublist pool99) (hlen : V.length = 20) :
    (forced39 ++ V).Nodup ∧ (∀ r ∈ (forced39 ++ V).toFinset, r.Prime) ∧
      (forced39 ++ V).toFinset.card = 59 ∧
      ∑ r ∈ (forced39 ++ V).toFinset, (r : ℚ)⁻¹ = rsum forced39 + rsum V := by
  have hVnd : V.Nodup := pool99_nodup.sublist hV
  have hnd : (forced39 ++ V).Nodup := by
    rw [List.nodup_append]
    refine ⟨forced39_nodup, hVnd, ?_⟩
    intro a ha b hb hab
    have h1 := (forced39_facts a ha).2
    have h2 := (pool99_facts b (hV.subset hb)).2.1
    omega
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp (List.mem_toFinset.mp hr) with h | h
    · exact (forced39_facts r h).1
    · exact (pool99_facts r (hV.subset h)).1
  · rw [List.toFinset_card_of_nodup hnd, List.length_append, hlen]
    have : forced39.length = 39 := by decide
    omega
  · rw [List.sum_toFinset _ hnd, ← rsum_append]; rfl

/-- `σ(U) = 2` is impossible for a nonempty set of primes (rigidity). -/
lemma level59_ne_two {U : Finset ℕ} (hU : ∀ r ∈ U, r.Prime) (hne : U.Nonempty) :
    ∑ r ∈ U, (r : ℚ)⁻¹ ≠ 2 := by
  intro h
  rw [recipSum_eq U hU, div_eq_iff (by exact_mod_cast (dprod_pos hU).ne')] at h
  have hn : csum U = 2 * dprod U := by exact_mod_cast h
  have hcop := rigidity_coprime U hU
  rw [hn] at hcop
  have h1 : dprod U = 1 := by
    have := Nat.Coprime.coprime_mul_left hcop
    exact (Nat.coprime_self _).mp this
  obtain ⟨p, hp⟩ := hne
  have hd : p ∣ dprod U := by unfold dprod; exact Finset.dvd_prod_of_mem (fun q => q) hp
  rw [h1] at hd
  exact (hU p hp).one_lt.ne' (Nat.dvd_one.mp hd)

theorem window_pool_sub {S : Finset ℕ} (hU : ∀ r ∈ S, r.Prime) (hc : S.card = 59)
    (hT : (2 : ℚ) ≤ ∑ r ∈ S, (r : ℚ)⁻¹) :
    ∃ V : List ℕ, V.Sublist pool99 ∧ V.length = 20 ∧ thr ≤ rsum V ∧ S = (forced39 ++ V).toFinset := by
  have hforced : ∀ p ∈ forced39, p ∈ S := fun p hp =>
    forced_mem hU hc hT (forced39_facts p hp).1 (forced39_facts p hp).2
  have hFsub : forced39.toFinset ⊆ S := fun p hp => hforced p (List.mem_toFinset.mp hp)
  set W := S \ forced39.toFinset with hW
  have hVcard : W.card = 20 := by
    rw [hW, Finset.card_sdiff, Finset.inter_eq_left.mpr hFsub, hc, forced39_card]
  have hVpool : ∀ r ∈ W, r ∈ pool99 := by
    intro r hrV
    have hrU : r ∈ S := (Finset.mem_sdiff.mp hrV).1
    have hrF : r ∉ forced39.toFinset := (Finset.mem_sdiff.mp hrV).2
    have hrp : r.Prime := hU r hrU
    have hle : r ≤ 795 := elt_le_795 hU hc hT hrU
    have hgt : 167 < r := by
      by_contra hle167
      have h167 : r ≤ 167 := by omega
      exact hrF (List.mem_toFinset.mpr (forced39_complete r (by omega) hrp))
    exact pool99_complete r (by omega) hrp hgt
  set V := W.sort (· ≤ ·) with hV
  have hVsorted : V.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hVsub : V.Sublist pool99 := by
    refine sublist_of_pairwise_lt hVsorted pool99_pairwise ?_
    intro x hx
    exact hVpool x ((Finset.mem_sort (· ≤ ·)).mp hx)
  have hVlen : V.length = 20 := by rw [hV, Finset.length_sort, hVcard]
  have hUsplit : forced39.toFinset ∪ W = S := Finset.union_sdiff_of_subset hFsub
  have hFdisj : Disjoint forced39.toFinset W := Finset.disjoint_sdiff
  have hthrV : thr ≤ 0 + rsum V := by
    have hsplitsum : ∑ r ∈ forced39.toFinset, (r : ℚ)⁻¹ + ∑ r ∈ W, (r : ℚ)⁻¹
        = ∑ r ∈ S, (r : ℚ)⁻¹ := by
      rw [← Finset.sum_union hFdisj, hUsplit]
    rw [hV, rsum_sort]
    unfold thr
    rw [← forced39_sum]
    linarith
  refine ⟨V, hVsub, hVlen, by simpa using hthrV, ?_⟩
  have hVfin : V.toFinset = W := by rw [hV]; exact Finset.sort_toFinset _ _
  rw [List.toFinset_append, hVfin, hUsplit]

/-- **`cor:count59`, the characterisation.** -/
theorem level59_iff {U : Finset ℕ} (hU : ∀ r ∈ U, r.Prime) (hc : U.card = 59) :
    2 < ∑ r ∈ U, (r : ℚ)⁻¹ ↔
      ∃ V ∈ pool99.sublistsLen 20, thr ≤ rsum V ∧ U = (forced39 ++ V).toFinset := by
  constructor
  · intro h2
    obtain ⟨V, hVsub, hVlen, hthr, hUV⟩ := window_pool_sub hU hc h2.le
    exact ⟨V, List.mem_sublistsLen.mpr ⟨hVsub, hVlen⟩, hthr, hUV⟩
  · rintro ⟨V, hV, hthr, rfl⟩
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hV
    obtain ⟨-, hpr, -, hsum⟩ := pool_set hsub hlen
    rw [hsum]
    have hge : 2 ≤ rsum forced39 + rsum V := by unfold thr at hthr; linarith
    have hne := level59_ne_two hpr (Finset.card_pos.mp (by rw [hc]; norm_num))
    rw [hsum] at hne
    exact lt_of_le_of_ne hge (Ne.symm hne)

/-- Two pool sublists giving the same `59`-set are equal. -/
lemma pool_set_inj {V₁ V₂ : List ℕ} (h₁ : V₁.Sublist pool99) (h₂ : V₂.Sublist pool99)
    (he : (forced39 ++ V₁).toFinset = (forced39 ++ V₂).toFinset) : V₁ = V₂ := by
  have key : ∀ {V : List ℕ}, V.Sublist pool99 →
      V.toFinset = (forced39 ++ V).toFinset.filter (fun x => 167 < x) := by
    intro V hV
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, List.mem_append]
    constructor
    · intro hx; exact ⟨Or.inr hx, (pool99_facts x (hV.subset hx)).2.1⟩
    · rintro ⟨hx | hx, hgt⟩
      · have := (forced39_facts x hx).2; omega
      · exact hx
  have hf : V₁.toFinset = V₂.toFinset := by rw [key h₁, key h₂, he]
  have hp : V₁.Perm V₂ :=
    List.perm_of_nodup_nodup_toFinset_eq (pool99_nodup.sublist h₁) (pool99_nodup.sublist h₂) hf
  exact hp.eq_of_pairwise' ((pool99_pairwise.sublist h₁).imp le_of_lt)
    ((pool99_pairwise.sublist h₂).imp le_of_lt)

/-- **`cor:count59`.** The admissible level-`59` supports are exactly the members of a duplicate-free
list of length `49,961`. -/
theorem count59 : ∃ L : List (Finset ℕ), L.Nodup ∧ L.length = 49961 ∧
    ∀ U : Finset ℕ, ((∀ r ∈ U, r.Prime) ∧ U.card = 59 ∧ 2 < ∑ r ∈ U, (r : ℚ)⁻¹) ↔ U ∈ L := by
  set F := (pool99.sublistsLen 20).filter (fun V => decide (thrM ≤ 0 + wsum V)) with hF
  have hFmem : ∀ V, V ∈ F ↔ V ∈ pool99.sublistsLen 20 ∧ thr ≤ rsum V := by
    intro V
    rw [hF, List.mem_filter, decide_eq_true_eq, Nat.zero_add]
    constructor
    · rintro ⟨hV, h⟩; exact ⟨hV, (thrM_iff (List.mem_sublistsLen.mp hV).1).mp h⟩
    · rintro ⟨hV, h⟩; exact ⟨hV, (thrM_iff (List.mem_sublistsLen.mp hV).1).mpr h⟩
  refine ⟨F.map (fun V => (forced39 ++ V).toFinset), ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ ((List.nodup_sublistsLen 20 pool99_nodup).filter _)
    intro V₁ hV₁ V₂ hV₂ he
    exact pool_set_inj (List.mem_sublistsLen.mp ((hFmem V₁).mp hV₁).1).1
      (List.mem_sublistsLen.mp ((hFmem V₂).mp hV₂).1).1 he
  · rw [List.length_map, hF, ← countA_eq pool99 pool99_pairwise pool99_pos pool99_dvd 20 0, countA_run]
  · intro U
    rw [List.mem_map]
    constructor
    · rintro ⟨hU, hc, h2⟩
      obtain ⟨V, hV, hthr, rfl⟩ := (level59_iff hU hc).mp h2
      exact ⟨V, (hFmem V).mpr ⟨hV, hthr⟩, rfl⟩
    · rintro ⟨V, hVF, rfl⟩
      obtain ⟨hV, hthr⟩ := (hFmem V).mp hVF
      obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hV
      obtain ⟨-, hpr, hcard, -⟩ := pool_set hsub hlen
      exact ⟨hpr, hcard, (level59_iff hpr hcard).mpr ⟨V, hV, hthr, rfl⟩⟩

end Erdos307
