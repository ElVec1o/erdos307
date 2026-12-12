import Erdos307.Frame
import Erdos307.ParityFloor

/-!
# The δ-recursion, infinitely many plus gaps, and the even-gap floor

`δ(n) = n' − n`; for `n = ∏S` squarefree, `delta S = csum S − dprod S` (in `ℤ`).

* `prop:delta`. `δ(Mp) = p·δ(M) + M` for a prime `p ∉ M` (`delta_rec`); the child rule
  `p·e = M − d` from a parent on the minus line `δ(M) = −e` (`delta_child`); the genealogies of the
  Giuga numbers `30, 858, 1722, 66198, 2214408306` and of the seed `6 → 66 → 1518 → 47058`
  (`delta_genealogy`, `genealogy_products`, `prime_47057`); two members of a two-cycle never share a
  parent (`no_shared_parent`; the paper's sibling estimate `2Md/e > d` from `e = M − M' < 2M` is
  `sibling_gap`). Not formalised: the literature remarks, and "checked on 10³ random pairs".
* `prop:plusinf`. `δ(30p) = p + 30` for primes `p > 5` (`delta_30p`), so infinitely many gaps carry a
  nonempty plus line (`plus_gaps_infinite`); from any Giuga number `G`, `δ(Gp) = p + G`
  (`delta_giuga_p`); the census tail `330, 390, 510, 570` on the gaps `41, 43, 47, 49`
  (`census_tail`). (Per-gap infinitude is stated as open; nothing to prove.)
* `prop:oddthr`. `δ(2u) = 2u' − u` is odd (`delta_two_mul`, `delta_two_mul_odd`), so a member of an
  even gap is odd with `ω` odd (`even_delta_odd`); an odd squarefree `n` with `σ(n) > 1` has
  `n ≥ 3·5⋯29 = 3,234,846,615` (`oddthr_floor`, via `floor_odd` and extremality), attained
  (`oddthr_attained`, which also checks `σ(3⋯23) < 1`); hence every plus line of even gap is empty
  below `3,234,846,615` (`oddthr`). The census remark ("no even-gap plus member to `2·10⁷`") follows.

Paper: Proposition `prop:delta`; Proposition `prop:plusinf`; Proposition `prop:oddthr`.
-/

namespace Erdos307
open Finset

/-- `δ(n) = n' − n` for `n = ∏S`. -/
def delta (S : Finset ℕ) : ℤ := (csum S : ℤ) - dprod S

/-! ### prop:delta -/

/-- **The δ-recursion** (Leibniz). -/
theorem delta_rec {M : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpM : p ∉ M) :
    delta (M ∪ {p}) = p * delta M + dprod M := by
  unfold delta
  rw [csum_insert_prime hpM hp.pos, dprod_insert_prime hpM]
  push_cast; ring

/-- **The child rule.** From a parent on the minus line `δ(M) = −e`, a child on the line `δ = d`
has `p·e = M − d`. -/
theorem delta_child {M : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpM : p ∉ M) {e d : ℤ}
    (he : delta M = -e) (hd : delta (M ∪ {p}) = d) : (p : ℤ) * e = dprod M - d := by
  rw [delta_rec hp hpM, he] at hd; linarith

/-- The genealogies: `30 = 6·5`, `858 = 66·13`, `1722 = 42·41`, `66198 = 1122·59`,
`2214408306 = 47058·47057`, and `6 → 66 → 1518 → 47058` with `δ = −1, −5, −49, −1`. -/
theorem delta_genealogy :
    delta {2, 3} = -1 ∧ delta {2, 3, 5} = 1 ∧
    delta {2, 3, 11} = -5 ∧ delta {2, 3, 11, 13} = 1 ∧
    delta {2, 3, 7} = -1 ∧ delta {2, 3, 7, 41} = 1 ∧
    delta {2, 3, 11, 17} = -19 ∧ delta {2, 3, 11, 17, 59} = 1 ∧
    delta {2, 3, 11, 23} = -49 ∧ delta {2, 3, 11, 23, 31} = -1 ∧
    delta {2, 3, 11, 23, 31, 47057} = 1 := by
  decide +kernel

theorem genealogy_products :
    dprod {2, 3, 5} = 30 ∧ dprod {2, 3, 11} = 66 ∧ dprod {2, 3, 11, 13} = 858 ∧
    dprod {2, 3, 7} = 42 ∧ dprod {2, 3, 7, 41} = 1722 ∧ dprod {2, 3, 11, 17} = 1122 ∧
    dprod {2, 3, 11, 17, 59} = 66198 ∧ dprod {2, 3, 11, 23} = 1518 ∧
    dprod {2, 3, 11, 23, 31} = 47058 ∧ dprod {2, 3, 11, 23, 31, 47057} = 2214408306 := by
  decide +kernel

theorem prime_47057 : Nat.Prime 47057 := by norm_num

/-- **Two members of a two-cycle never share a parent**: `a = Mp`, `b = Mq` with `a' = b`,
`b' = a` is impossible. -/
theorem no_shared_parent {M : Finset ℕ} (hM : ∀ x ∈ M, x.Prime) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpM : p ∉ M) (hqM : q ∉ M)
    (h1 : csum (M ∪ {p}) = dprod (M ∪ {q})) (h2 : csum (M ∪ {q}) = dprod (M ∪ {p})) : False := by
  have h1' := h1
  rw [csum_insert_prime hpM hp.pos, dprod_insert_prime hqM] at h1
  rw [csum_insert_prime hqM hq.pos, dprod_insert_prime hpM] at h2
  have hD : 0 < dprod M := dprod_pos hM
  have h1z : (p : ℤ) * csum M + dprod M = dprod M * q := by exact_mod_cast h1
  have h2z : (q : ℤ) * csum M + dprod M = dprod M * p := by exact_mod_cast h2
  have e : ((p : ℤ) - q) * (csum M + dprod M) = 0 := by linear_combination h1z - h2z
  rcases mul_eq_zero.mp e with h | h
  · have hpqz : (p : ℤ) = q := by linarith
    have hpq : p = q := by exact_mod_cast hpqz
    subst hpq
    have hS : ∀ x ∈ M ∪ {p}, x.Prime := by
      intro x hx
      rcases Finset.mem_union.mp hx with h' | h'
      · exact hM x h'
      · rw [Finset.mem_singleton.mp h']; exact hp
    have hcop := rigidity_coprime (M ∪ {p}) hS
    rw [h1', Nat.coprime_self, dprod_insert_prime hpM] at hcop
    exact hp.one_lt.ne' (Nat.dvd_one.mp (Dvd.intro_left _ hcop))
  · have : (0 : ℤ) < dprod M := by exact_mod_cast hD
    have : (0 : ℤ) ≤ csum M := by positivity
    linarith

/-- The paper's sibling estimate: `e = M − M' < 2M`, so siblings `M(M ± d)/e` differ by
`2Md/e > d`. -/
theorem sibling_gap {M : Finset ℕ} (hM : ∀ x ∈ M, x.Prime) {e d : ℚ}
    (he : e = (dprod M : ℚ) - csum M) (he0 : 0 < e) (hd : 0 < d) :
    e < 2 * dprod M ∧ d < 2 * dprod M * d / e := by
  have hD : (0 : ℚ) < dprod M := by exact_mod_cast dprod_pos hM
  have hc : (0 : ℚ) ≤ csum M := by positivity
  have h1 : e < 2 * dprod M := by linarith
  refine ⟨h1, ?_⟩
  rw [lt_div_iff₀ he0]
  nlinarith

/-! ### prop:plusinf -/

lemma mem_235p {p : ℕ} (hp : p.Prime) : ∀ q ∈ ({2, 3, 5} : Finset ℕ) ∪ {p}, q.Prime := by
  intro q hq
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with ((rfl | rfl | rfl) | rfl) <;> first | exact hp | norm_num

/-- `δ(30p) = p + 30` for every prime `p > 5`. -/
theorem delta_30p {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    delta (({2, 3, 5} : Finset ℕ) ∪ {p}) = p + 30 := by
  have hpM : p ∉ ({2, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [delta_rec hp hpM]
  have h30 : delta ({2, 3, 5} : Finset ℕ) = 1 := by decide +kernel
  have hd : dprod ({2, 3, 5} : Finset ℕ) = 30 := by decide +kernel
  rw [h30, hd]; push_cast; ring

/-- From any Giuga number `G` (`δ(G) = 1`): `δ(Gp) = p + G`. -/
theorem delta_giuga_p {G : Finset ℕ} (hG : delta G = 1) {p : ℕ} (hp : p.Prime) (hpG : p ∉ G) :
    delta (G ∪ {p}) = p + dprod G := by
  rw [delta_rec hp hpG, hG]; ring

/-- **Infinitely many gaps carry a nonempty plus line.** -/
theorem plus_gaps_infinite :
    Set.Infinite {d : ℕ | ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ csum S = dprod S + d} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (B + 6)
  have hmem : p + 30 ∈ {d : ℕ | ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ csum S = dprod S + d} := by
    refine ⟨({2, 3, 5} : Finset ℕ) ∪ {p}, mem_235p hp, ?_⟩
    have h := delta_30p hp (by omega)
    unfold delta at h
    omega
  have := hB hmem
  omega

/-- The census tail: `330, 390, 510, 570` lie on the gaps `41, 43, 47, 49`. -/
theorem census_tail :
    dprod {2, 3, 5, 11} = 330 ∧ delta {2, 3, 5, 11} = 41 ∧
    dprod {2, 3, 5, 13} = 390 ∧ delta {2, 3, 5, 13} = 43 ∧
    dprod {2, 3, 5, 17} = 510 ∧ delta {2, 3, 5, 17} = 47 ∧
    dprod {2, 3, 5, 19} = 570 ∧ delta {2, 3, 5, 19} = 49 := by
  decide +kernel

/-! ### prop:oddthr -/

/-- `δ(2u) = 2u' − u`. -/
theorem delta_two_mul {U : Finset ℕ} (h2 : 2 ∉ U) :
    delta (U ∪ {2}) = 2 * (csum U : ℤ) - dprod U := by
  rw [delta_rec Nat.prime_two h2]; unfold delta; push_cast; ring

lemma odd_of_not_two {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (h2 : 2 ∉ U) : ∀ p ∈ U, Odd p :=
  fun p hp => (hU p hp).odd_of_ne_two (fun e => h2 (e ▸ hp))

/-- `δ(2u)` is odd. -/
theorem delta_two_mul_odd {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (h2 : 2 ∉ U) :
    Odd (delta (U ∪ {2})) := by
  rw [delta_two_mul h2]
  obtain ⟨k, hk⟩ := dprod_odd (odd_of_not_two hU h2)
  exact ⟨(csum U : ℤ) - k - 1, by rw [hk]; push_cast; ring⟩

/-- **A member of an even gap is odd, with `ω` odd.** -/
theorem even_delta_odd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hev : Even (delta S)) :
    2 ∉ S ∧ Odd S.card := by
  have h2 : 2 ∉ S := by
    intro h2S
    have hU : ∀ p ∈ S.erase 2, p.Prime := fun p hp => hS p (Finset.mem_of_mem_erase hp)
    have hodd := delta_two_mul_odd hU (Finset.notMem_erase 2 S)
    have hSe : S.erase 2 ∪ {2} = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨_, h⟩ | rfl)
        · exact h
        · exact h2S
      · intro hx
        by_cases h : x = 2
        · exact Or.inr h
        · exact Or.inl ⟨h, hx⟩
    rw [hSe] at hodd
    exact (Int.not_even_iff_odd.mpr hodd) hev
  refine ⟨h2, ?_⟩
  have hpar := parity_law hS (odd_of_not_two hS h2)
  obtain ⟨j, hj⟩ := dprod_odd (odd_of_not_two hS h2)
  obtain ⟨k, hk⟩ := hev
  unfold delta at hk
  rw [Nat.odd_iff]
  omega

/-- **The odd floor.** An odd squarefree `n` with `σ(n) > 1` has `n ≥ 3·5⋯29`. -/
theorem oddthr_floor {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hplus : dprod S < csum S) : 3234846615 ≤ dprod S := by
  have hne : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with he | he
    · rw [he] at hplus; simp [csum, dprod] at hplus
    · exact he
  have hodd := dprod_odd (odd_of_not_two hS h2)
  have hcop : Nat.Coprime (dprod S) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    rw [Nat.odd_iff] at hodd; omega
  have h9 := floor_odd hS hne hcop (by omega)
  have hS2 : ∀ p ∈ S ∪ {2}, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hS p h
    · rw [Finset.mem_singleton.mp h]; exact Nat.prime_two
  have hext := prod_first_primes_le hS2
  have hcard : (S ∪ {2}).card = S.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr h2), Finset.card_singleton]
  have hprod : ∏ p ∈ S ∪ {2}, p = dprod S * 2 := dprod_insert_prime h2
  rw [hcard, hprod] at hext
  have hmono : ∏ i ∈ Finset.range 10, Nat.nth Nat.Prime i ≤
      ∏ i ∈ Finset.range (S.card + 1), Nat.nth Nat.Prime i :=
    Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => (Nat.prime_nth_prime i).one_lt.le)
  have h10 : ∏ i ∈ Finset.range 10, Nat.nth Nat.Prime i = 6469693230 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, np0, np1, np2, np3, np4, np5, np6,
      np7, np8, np9]
    all_goals norm_num
  omega

/-- The floor is attained: `σ(3·5⋯29) > 1`, while `σ(3·5⋯23) < 1`. -/
theorem oddthr_attained :
    dprod {3, 5, 7, 11, 13, 17, 19, 23, 29} = 3234846615 ∧
      dprod {3, 5, 7, 11, 13, 17, 19, 23, 29} < csum {3, 5, 7, 11, 13, 17, 19, 23, 29} ∧
      dprod {3, 5, 7, 11, 13, 17, 19, 23} = 111546435 ∧
      csum {3, 5, 7, 11, 13, 17, 19, 23} < dprod {3, 5, 7, 11, 13, 17, 19, 23} := by
  decide +kernel

/-- **`prop:oddthr`.** Every plus line of even gap is empty below `3,234,846,615`. -/
theorem oddthr {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {d : ℕ} (hd : 0 < d) (hev : Even d)
    (hline : csum S = dprod S + d) : 3234846615 ≤ dprod S := by
  have hδ : delta S = d := by unfold delta; rw [hline]; push_cast; ring
  have hevz : Even (delta S) := by rw [hδ]; exact (Int.even_coe_nat d).mpr hev
  exact oddthr_floor hS (even_delta_odd hS hevz).1 (by omega)

end Erdos307
