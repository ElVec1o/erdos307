import Erdos307.Sixty

/-!
# The enumeration behind the side of eight primes at level 61

Every seven-element sublist `V` of the odd primes up to `47` with reciprocal sum `> 0.9254` is one
of ten (`dfs8_sound` applied to `dfs8_run`; the ten are listed reversed in `listA8R`). The search is a
pruned depth-first search (a branch is cut when even the smallest available primes cannot lift the
sum above `0.9254`, `rsum_sublist_le`), checked by the kernel (`decide +kernel`). A brute-force
kernel check of all `3432` sublists exceeded the 6 GB memory cap; the pruned search is small.
GP: the largest reciprocal sum outside the ten is `0.924122…` (`{3,5,7,11,13,17,47}`), the smallest
inside `0.926101…`.

Paper: Proposition `prop:l61sides`, case `k = 8`, the enumeration of `A = P ∖ {z}` (used in
`L61Eight.lean`).
-/

namespace Erdos307

/-- The odd primes up to `47`. -/
def odd47 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

lemma odd47_pairwise : odd47.Pairwise (· < ·) := by decide

lemma odd47_pos : ∀ x ∈ odd47, 0 < x := by decide

lemma mem_odd47 {x : ℕ} (hp : x.Prime) (h2 : x ≠ 2) (h : x ≤ 47) : x ∈ odd47 := by
  interval_cases x <;> first | decide | exact absurd rfl h2 | (exfalso; norm_num at hp)

/-- The ten sets of the window, as decreasing lists. -/
def listA8R : List (List ℕ) :=
  [[19, 17, 13, 11, 7, 5, 3], [23, 17, 13, 11, 7, 5, 3], [29, 17, 13, 11, 7, 5, 3],
   [31, 17, 13, 11, 7, 5, 3], [37, 17, 13, 11, 7, 5, 3], [41, 17, 13, 11, 7, 5, 3],
   [43, 17, 13, 11, 7, 5, 3], [23, 19, 13, 11, 7, 5, 3], [29, 19, 13, 11, 7, 5, 3],
   [31, 19, 13, 11, 7, 5, 3]]

/-- Pruned DFS: `true` iff every completion `V` (a `need`-sublist of `l`) with
`0.9254 < cur + rsum V` has `V.reverse ++ chosen ∈ listA8R`. -/
def dfs8 : List ℕ → ℕ → ℚ → List ℕ → Bool
  | _, 0, cur, chosen => if (9254 : ℚ) / 10000 < cur then decide (chosen ∈ listA8R) else true
  | [], _ + 1, _, _ => true
  | x :: xs, need + 1, cur, chosen =>
    if cur + rsum ((x :: xs).take (need + 1)) ≤ (9254 : ℚ) / 10000 then true
    else dfs8 xs need (cur + (x : ℚ)⁻¹) (x :: chosen) && dfs8 xs (need + 1) cur chosen

theorem dfs8_sound : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, 0 < x) →
    ∀ (need : ℕ) (cur : ℚ) (chosen : List ℕ), dfs8 l need cur chosen = true →
    ∀ V : List ℕ, V.Sublist l → V.length = need → (9254 : ℚ) / 10000 < cur + rsum V →
    V.reverse ++ chosen ∈ listA8R := by
  intro l
  induction l with
  | nil =>
    intro _ _ need cur chosen hdfs V hV hlen hthr
    have hVnil : V = [] := List.sublist_nil.mp hV
    subst hVnil
    simp only [List.length_nil] at hlen
    subst hlen
    rw [dfs8] at hdfs
    rw [rsum_nil, add_zero] at hthr
    rw [if_pos hthr] at hdfs
    simpa using hdfs
  | cons x xs ih =>
    intro hs hpos need cur chosen hdfs V hV hlen hthr
    obtain ⟨_, hstail⟩ := List.pairwise_cons.mp hs
    have hptail : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    cases need with
    | zero =>
      have hVnil : V = [] := List.length_eq_zero_iff.mp hlen
      subst hVnil
      rw [dfs8] at hdfs
      rw [rsum_nil, add_zero] at hthr
      rw [if_pos hthr] at hdfs
      simpa using hdfs
    | succ n =>
      rw [dfs8] at hdfs
      by_cases hprune : cur + rsum ((x :: xs).take (n + 1)) ≤ (9254 : ℚ) / 10000
      · exfalso
        have hdom : rsum V ≤ rsum ((x :: xs).take (n + 1)) := by
          have := rsum_sublist_le hs hpos hV
          rwa [hlen] at this
        linarith
      · rw [if_neg hprune, Bool.and_eq_true] at hdfs
        obtain ⟨h1, h2⟩ := hdfs
        cases hV with
        | cons _ hV' =>
          exact ih hstail hptail (n + 1) cur chosen h2 V hV' hlen hthr
        | cons_cons _ hV' =>
          rename_i V'
          have hlen' : V'.length = n := by simpa using hlen
          have hthr' : (9254 : ℚ) / 10000 < (cur + (x : ℚ)⁻¹) + rsum V' := by
            rw [rsum_cons] at hthr; linarith
          have hres := ih hstail hptail n (cur + (x : ℚ)⁻¹) (x :: chosen) h1 V' hV' hlen' hthr'
          simpa using hres

/-- The kernel run. -/
theorem dfs8_run : dfs8 odd47 7 0 [] = true := by decide +kernel

/-- **The search.** A seven-element sublist of `odd47` with reciprocal sum `> 0.9254` is, reversed,
one of the ten of `listA8R`. -/
theorem search8 {V : List ℕ} (hV : V.Sublist odd47) (hlen : V.length = 7)
    (hs : (9254 : ℚ) / 10000 < rsum V) : V.reverse ∈ listA8R := by
  have h := dfs8_sound odd47 odd47_pairwise odd47_pos 7 0 [] dfs8_run V hV hlen (by rwa [zero_add])
  simpa using h

end Erdos307
