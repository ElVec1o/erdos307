import Erdos307.L61Nec

/-!
# A law modulo 4

`prop:onemodfour`: let `N` be an even squarefree integer with `N' + 2N` a perfect square. Then the
number of primes `p ∣ N` with `p ≡ 1 (mod 4)` is `≡ 2 (mod 4)`. For a two-cycle with one member
even, `N' + 2N = (a+b)²`, so the count over `P ∪ Q` is `≡ 2 (mod 4)`.

Formal setting: `N = dprod U` with `U` a finite set of primes containing `2`, `N' = csum U`.
Write `V = U ∖ {2}`, `M = ∏V`, `w = |V|`, `t = #{r ∈ V : r ≡ 3 (mod 4)}`.

1. `local_one`: for `r ∈ V`, `(N/r | r) = 1` (`cofactor_survival`: `s² ≡ N/r`, and `r ∤ N/r`).
2. `recip_prod`: `∏_{r ∈ V} (M/r | r) = sgn4 t`, where `sgn4 t = (-1)^(t choose 2)` is written as
   `1` for `t ≡ 0, 1` and `-1` for `t ≡ 2, 3 (mod 4)`; induction on `V` with
   `jacobiSym.quadratic_reciprocity_if`. With step 1 this gives `(2 | M) = sgn4 t`.
3. `M' ≡ M ∑ r (mod 8)` (`r² ≡ 1`), `s` odd, so `M (5 + 2 ∑ r) ≡ 1 (mod 8)`; `∑ r ≡ w + 2t`,
   `M ≡ (-1)^t (mod 4)`.
4. `core_table`: the finitely many residues compatible with 2 and 3 all have `w - t ≡ 2 (mod 4)`.

`two_tail_mod4` is the consequence used in `rem:l61modfour` for a two-tail support `W ∪ {u, v}`.

Paper: Proposition `prop:onemodfour`.
-/

namespace Erdos307

open Finset

/-- Number of primes `≡ 1 (mod 4)` in `U`. -/
def count1mod4 (U : Finset ℕ) : ℕ := (U.filter (fun p => p % 4 = 1)).card

/-- Number of primes `≡ 3 (mod 4)` in `U`. -/
def count3mod4 (U : Finset ℕ) : ℕ := (U.filter (fun p => p % 4 = 3)).card

/-- `(-1)^(t choose 2)`, by the class of `t` modulo `4`. -/
def sgn4 (t : ℕ) : ℤ := if t % 4 = 0 ∨ t % 4 = 1 then 1 else -1

lemma sgn4_mul_self (t : ℕ) : sgn4 t * sgn4 t = 1 := by
  unfold sgn4; split_ifs <;> norm_num

lemma odd_of_prime_ne_two {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : r % 2 = 1 :=
  (hr.eq_two_or_odd).resolve_left h2

lemma count3_insert {V : Finset ℕ} {p : ℕ} (hp : p ∉ V) :
    count3mod4 (insert p V) = count3mod4 V + (if p % 4 = 3 then 1 else 0) := by
  unfold count3mod4
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hp (Finset.mem_filter.mp hm).1)]
  · rfl

/-- The product of odd primes is `≡ (-1)^t (mod 4)`. -/
lemma prod_mod4 (V : Finset ℕ) (hV : ∀ r ∈ V, r.Prime ∧ r ≠ 2) :
    dprod V % 4 = if count3mod4 V % 2 = 0 then 1 else 3 := by
  induction V using Finset.induction_on with
  | empty => simp [dprod, count3mod4]
  | insert p V hpV ih =>
    have hp := hV p (Finset.mem_insert_self p V)
    have ih' := ih (fun r hr => hV r (Finset.mem_insert_of_mem hr))
    have hp2 := odd_of_prime_ne_two hp.1 hp.2
    have hdp : dprod (insert p V) = p * dprod V := by
      unfold dprod; rw [Finset.prod_insert hpV]
    rw [hdp, count3_insert hpV, Nat.mul_mod]
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4 <;> rw [h4] <;> split_ifs at ih' ⊢ <;> rw [ih'] <;> omega

/-- The sum of odd primes is `≡ w + 2t (mod 4)`. -/
lemma sum_mod4 (V : Finset ℕ) (hV : ∀ r ∈ V, r.Prime ∧ r ≠ 2) :
    (∑ r ∈ V, r) % 4 = (V.card + 2 * count3mod4 V) % 4 := by
  induction V using Finset.induction_on with
  | empty => simp [count3mod4]
  | insert p V hpV ih =>
    have hp := hV p (Finset.mem_insert_self p V)
    have ih' := ih (fun r hr => hV r (Finset.mem_insert_of_mem hr))
    have hp2 := odd_of_prime_ne_two hp.1 hp.2
    rw [Finset.sum_insert hpV, Finset.card_insert_of_notMem hpV, count3_insert hpV]
    split_ifs <;> omega

/-- `J(a | ∏ V) = ∏_{r ∈ V} J(a | r)`. -/
lemma jacobi_prod_right (a : ℤ) (V : Finset ℕ) (hV : ∀ r ∈ V, r ≠ 0) :
    jacobiSym a (dprod V) = ∏ r ∈ V, jacobiSym a r := by
  induction V using Finset.induction_on with
  | empty => simp [dprod, jacobiSym.one_right]
  | insert p V hpV ih =>
    have hp0 := hV p (Finset.mem_insert_self p V)
    have ih' := ih (fun r hr => hV r (Finset.mem_insert_of_mem hr))
    have hV0 : dprod V ≠ 0 := by
      unfold dprod
      exact Finset.prod_ne_zero_iff.mpr (fun r hr => hV r (Finset.mem_insert_of_mem hr))
    have hdp : dprod (insert p V) = p * dprod V := by
      unfold dprod; rw [Finset.prod_insert hpV]
    rw [hdp, jacobiSym.mul_right' a hp0 hV0, ih', Finset.prod_insert hpV]

/-- Step 2: the reciprocity product. -/
lemma recip_prod (V : Finset ℕ) (hV : ∀ r ∈ V, r.Prime ∧ r ≠ 2) :
    ∏ r ∈ V, jacobiSym (dprod (V.erase r) : ℤ) r = sgn4 (count3mod4 V) := by
  induction V using Finset.induction_on with
  | empty => simp [count3mod4, sgn4]
  | insert p V hpV ih =>
    have hp := hV p (Finset.mem_insert_self p V)
    have hVp : ∀ r ∈ V, r.Prime ∧ r ≠ 2 := fun r hr => hV r (Finset.mem_insert_of_mem hr)
    have ih' := ih hVp
    have hp2 := odd_of_prime_ne_two hp.1 hp.2
    rw [Finset.prod_insert hpV, Finset.erase_insert hpV]
    -- the factors at `r ∈ V`
    have hfac : ∀ r ∈ V, jacobiSym (dprod ((insert p V).erase r) : ℤ) r =
        jacobiSym (p : ℤ) r * jacobiSym (dprod (V.erase r) : ℤ) r := by
      intro r hr
      have hne : r ≠ p := fun h => hpV (h ▸ hr)
      rw [Finset.erase_insert_of_ne hne.symm]
      have : dprod (insert p (V.erase r)) = p * dprod (V.erase r) := by
        unfold dprod
        rw [Finset.prod_insert (fun hm => hpV (Finset.mem_of_mem_erase hm))]
      rw [this]; push_cast; exact jacobiSym.mul_left _ _ _
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ih',
      ← jacobi_prod_right (p : ℤ) V (fun r hr => (hVp r hr).1.ne_zero)]
    -- reciprocity between `p` and `M = ∏ V`
    have hM4 := prod_mod4 V hVp
    have hMo : dprod V % 2 = 1 := by split_ifs at hM4 <;> omega
    have hcop : Int.gcd (p : ℤ) (dprod V : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp.1).mpr (not_dvd_dprod (fun r hr => (hVp r hr).1)
        hp.1 hpV)
    have hsq := jacobiSym.sq_one hcop
    have hqr := jacobiSym.quadratic_reciprocity_if hMo hp2
    have hprod : jacobiSym (dprod V : ℤ) p * jacobiSym (p : ℤ) (dprod V) =
        if dprod V % 4 = 3 ∧ p % 4 = 3 then -1 else 1 := by
      rw [← hqr]
      split_ifs
      · rw [neg_mul, ← sq, hsq]
      · rw [← sq, hsq]
    rw [count3_insert hpV, ← mul_assoc, hprod]
    unfold sgn4
    split_ifs at hM4 ⊢ <;> omega

/-- `x² ≡ 1 (mod 8)` for odd `x`. -/
lemma odd_sq_zmod8 {x : ℕ} (hx : x % 2 = 1) : ((x : ZMod 8)) ^ 2 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [← ZMod.natCast_mod x 8]
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- Step 4: the finite residue table. -/
lemma core_table : ∀ mm < 8, ∀ ss < 8, ∀ a < 4, ∀ b < 4,
    (5 * mm + 2 * mm * ss) % 8 = 1 → ss % 4 = (a + 2 * b) % 4 →
    mm % 4 = (if b % 2 = 0 then 1 else 3) → ((mm = 1 ∨ mm = 7) ↔ (b = 0 ∨ b = 1)) →
    (a + 4 - b) % 4 = 2 := by
  intro mm hmm ss hss a ha b hb h8 hs h4 hchi
  interval_cases mm <;> interval_cases b <;> simp at h4 hchi <;> omega

/-- **`prop:onemodfour`.** -/
theorem one_mod_four {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (h2 : 2 ∈ U) {s : ℕ}
    (hsq : csum U + 2 * dprod U = s ^ 2) :
    count1mod4 U % 4 = 2 := by
  set V := U.erase 2 with hVdef
  have hV : ∀ r ∈ V, r.Prime ∧ r ≠ 2 := fun r hr =>
    ⟨hU r (Finset.mem_of_mem_erase hr), Finset.ne_of_mem_erase hr⟩
  have hVpos : ∀ r ∈ V, 0 < r := fun r hr => (hV r hr).1.pos
  set M := dprod V with hMdef
  have hN : dprod U = 2 * M := by
    unfold M dprod; exact (Finset.mul_prod_erase U (fun x => x) h2).symm
  -- `csum U = M + 2 csum V`
  have hcs : csum U = M + 2 * csum V := by
    unfold csum
    rw [← Finset.add_sum_erase U _ h2, hN, Nat.mul_div_cancel_left _ (by norm_num), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrM : r ∣ M := Finset.dvd_prod_of_mem _ hr
    exact Nat.mul_div_assoc 2 hrM
  have hM4 := prod_mod4 V hV
  have hMo : M % 2 = 1 := by split_ifs at hM4 <;> omega
  -- Step 1 and 2: `(2 | M) = sgn4 t`.
  have hloc : ∀ r ∈ V, jacobiSym 2 r * jacobiSym (dprod (V.erase r) : ℤ) r = 1 := by
    intro r hr
    have hrU : r ∈ U := Finset.mem_of_mem_erase hr
    haveI : Fact r.Prime := ⟨(hV r hr).1⟩
    have hcof := cofactor_survival hU hrU
    have hdiv : dprod U / r = 2 * dprod (V.erase r) := by
      rw [dprod_div U hrU (hVpos r hr)]
      have h2' : 2 ∈ U.erase r := Finset.mem_erase.mpr ⟨fun h => (hV r hr).2 h.symm, h2⟩
      rw [← Finset.mul_prod_erase (U.erase r) (fun x => x) h2', Finset.erase_right_comm]
      rfl
    have hne : ((dprod U / r : ℕ) : ZMod r) ≠ 0 := by
      rw [dprod_div U hrU (hVpos r hr)]
      intro h0
      exact not_dvd_dprod (fun x hx => hU x (Finset.mem_of_mem_erase hx)) (hV r hr).1
        (fun hm => (Finset.ne_of_mem_erase hm) rfl) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hL : legendreSym r ((dprod U / r : ℕ) : ℤ) = 1 := by
      refine (legendreSym.eq_one_iff' r hne).mpr ⟨(s : ZMod r), ?_⟩
      rw [← hcof, hsq]; push_cast; ring
    rw [jacobiSym.legendreSym.to_jacobiSym, hdiv] at hL
    push_cast at hL
    rw [jacobiSym.mul_left] at hL
    exact hL
  have h2M : jacobiSym 2 M = sgn4 (count3mod4 V) := by
    have hp := Finset.prod_eq_one hloc
    rw [Finset.prod_mul_distrib, recip_prod V hV,
      ← jacobi_prod_right 2 V (fun r hr => (hVpos r hr).ne')] at hp
    have := sgn4_mul_self (count3mod4 V)
    calc jacobiSym 2 M = jacobiSym 2 M * (sgn4 (count3mod4 V) * sgn4 (count3mod4 V)) := by
          rw [this, mul_one]
      _ = sgn4 (count3mod4 V) := by rw [← mul_assoc, hp, one_mul]
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hMo), ZMod.χ₈_nat_eq_if_mod_eight] at h2M
  -- Step 3: the congruence modulo 8.
  have hcsV : (csum V : ZMod 8) = (M : ZMod 8) * ((∑ r ∈ V, r : ℕ) : ZMod 8) := by
    unfold csum
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrM : r ∣ M := Finset.dvd_prod_of_mem _ hr
    obtain ⟨k, hk⟩ := hrM
    have hr0 := hVpos r hr
    have hk' : dprod V / r = k := by
      rw [← hMdef, hk, Nat.mul_div_cancel_left _ hr0]
    rw [hk', hk]
    push_cast
    have := odd_sq_zmod8 (odd_of_prime_ne_two (hV r hr).1 (hV r hr).2)
    linear_combination (k : ZMod 8) * (-this)
  have hs2 : s ^ 2 % 2 = 1 := by rw [← hsq, hcs, hN]; omega
  have hso : s % 2 = 1 := by
    rcases Nat.even_or_odd s with he | ho
    · exfalso
      have : Even (s ^ 2) := (Nat.even_pow' (by norm_num)).mpr he
      rw [Nat.even_iff] at this; omega
    · exact Nat.odd_iff.mp ho
  have h8 : ((5 * (M % 8) + 2 * (M % 8) * ((∑ r ∈ V, r) % 8) : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by
    have e1 := odd_sq_zmod8 hso
    have e2 : ((s ^ 2 : ℕ) : ZMod 8) = ((csum U + 2 * dprod U : ℕ) : ZMod 8) := by rw [hsq]
    rw [hcs, hN] at e2
    push_cast at e2 ⊢
    rw [hcsV] at e2
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    linear_combination e2.symm.trans e1
  rw [ZMod.natCast_eq_natCast_iff'] at h8
  -- Step 4: residues.
  have hsum := sum_mod4 V hV
  have hcard : count1mod4 U = V.card - count3mod4 V := by
    have hpart := Finset.card_filter_add_card_filter_not (s := V) (fun p => p % 4 = 3)
    have h1 : U.filter (fun p => p % 4 = 1) = V.filter (fun p => ¬ p % 4 = 3) := by
      ext x
      simp only [Finset.mem_filter, hVdef, Finset.mem_erase]
      constructor
      · rintro ⟨hx, h1⟩; exact ⟨⟨by omega, hx⟩, by omega⟩
      · rintro ⟨⟨hx2, hx⟩, h3⟩
        have := odd_of_prime_ne_two (hU x hx) hx2
        exact ⟨hx, by omega⟩
    unfold count1mod4 count3mod4
    rw [h1]; omega
  have htw : count3mod4 V ≤ V.card := Finset.card_filter_le _ _
  have key := core_table (M % 8) (Nat.mod_lt _ (by norm_num)) ((∑ r ∈ V, r) % 8)
    (Nat.mod_lt _ (by norm_num)) (V.card % 4) (Nat.mod_lt _ (by norm_num))
    (count3mod4 V % 4) (Nat.mod_lt _ (by norm_num)) (by simpa using h8) (by omega)
    (by split_ifs at hM4 ⊢ <;> omega)
    (by
      have hM2 : ¬ (M % 2 = 0) := by omega
      rw [if_neg hM2] at h2M
      unfold sgn4 at h2M
      split_ifs at h2M <;> constructor <;> intro <;> omega)
  rw [hcard]; omega

/-- The form used at level 61: for a solution whose support contains `2`. -/
theorem one_mod_four_solution {P Q : Finset ℕ} (hs : Sol P Q) (h2 : 2 ∈ P ∪ Q) :
    count1mod4 (P ∪ Q) % 4 = 2 := by
  obtain ⟨hdisj, h1, h2'⟩ := hs.structure
  exact one_mod_four hs.primes h2 (plus_square hdisj h1 h2')

/-- Every odd prime is `1` or `3` modulo `4`: `count1 + count3 + 1 = |U|` when `2 ∈ U`. -/
lemma count13 {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) (h2 : 2 ∈ U) :
    count1mod4 U + count3mod4 U + 1 = U.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := U) (fun p => p % 4 = 3)
  have h1 : U.filter (fun p => ¬ p % 4 = 3) = insert 2 (U.filter (fun p => p % 4 = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, h3⟩
      rcases (hU x hx).eq_two_or_odd with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (rfl | ⟨hx, h1⟩)
      · exact ⟨h2, by norm_num⟩
      · exact ⟨hx, by omega⟩
  have h2n : 2 ∉ U.filter (fun p => p % 4 = 1) := by simp
  rw [h1, Finset.card_insert_of_notMem h2n] at hpart
  unfold count1mod4 count3mod4
  omega

/-- At `|U| = 61` with `2 ∈ U`, the number of primes `≡ 3 (mod 4)` is `≡ 2 (mod 4)`. -/
theorem count3_mod4_61 {P Q : Finset ℕ} (hs : Sol P Q) (h2 : 2 ∈ P ∪ Q)
    (hc : (P ∪ Q).card = 61) : count3mod4 (P ∪ Q) % 4 = 2 := by
  have h1 := one_mod_four_solution hs h2
  have h13 := count13 hs.primes h2
  omega

/-- `rem:l61modfour`, the consequence for a two-tail support `U = W ∪ {u, v}` with `2 ∈ W` and
`|U| = 61`: `t_W + e ≡ 2 (mod 4)` with `e` the number of `u, v` that are `≡ 3 (mod 4)`. In
particular `t_W ≡ 3 (mod 4)` admits no completion. -/
theorem two_tail_mod4 {P Q W : Finset ℕ} {u v : ℕ} (hs : Sol P Q) (hc : (P ∪ Q).card = 61)
    (h2 : 2 ∈ W) (hU : P ∪ Q = insert u (insert v W)) (huW : u ∉ W) (hvW : v ∉ W)
    (huv : u ≠ v) :
    (count3mod4 W + (if u % 4 = 3 then 1 else 0) + (if v % 4 = 3 then 1 else 0)) % 4 = 2 := by
  have h2U : 2 ∈ P ∪ Q := by rw [hU]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)
  have h := count3_mod4_61 hs h2U hc
  have huvW : u ∉ insert v W := by
    simp only [Finset.mem_insert, not_or]; exact ⟨huv, huW⟩
  rw [hU, count3_insert huvW, count3_insert hvW] at h
  omega

end Erdos307
