import Erdos307.L61Nec
import Erdos307.Bridge
import Erdos307.SubsetForm
import Erdos307.Ladder
import Erdos307.Level61Bound

/-!
# Corollaries for a solution, assembled as the paper states them

Completes statements whose earlier anchors were a generic core only (strict calibration of
2026-12-12). A solution is `Sol P Q`: finite prime sets with `σ(P)σ(Q) = 1`.

* `cor:ua` (`ua_no_solution`, `ua_refuted_by_solution`): for any map `D : ℕ → ℕ` that is the
  arithmetic derivative on squarefree numbers (`D(∏S) = ∑_{p∈S} ∏S/p` for every set of primes `S`;
  the arithmetic derivative is such a map, and so is `ad`), if every cycle of `D` has period one
  then \#307 has no solution; a solution gives a cycle `a ≠ b`, `D a = b`, `D b = a` of `D`, which
  refutes the weak Ufnarovski-Åhlander statement.
* `cor:qr` (`qr_solution`): for `ℓ ∈ P ∪ Q`, `ℓ` divides exactly one of `a = ∏P`, `b = ∏Q`,
  `ℓ ∤ a + b`, and `N/ℓ` (`N = ab`) is a nonzero square mod `ℓ`, `(N/ℓ | ℓ) = 1`. The heuristic
  pruning factor `2^{-|P ∪ Q|}` and the comparison with Bado are prose, not formalised.
* `cor:maxbound` (`maxbound`): for every `q ∈ U = P ∪ Q` (in particular `max U`), with
  `S = U \ {q}`, `D = ∏S`, `N = ∑_{p∈S} D/p`: `N < 2D ⟹ q ≤ D/(2D - N)` and
  `N ≥ 2D ⟹ q ≤ (N + √(N² - 4D² + 4D))/2`.
* `prop:twoside` (`twoside_family`): for a family `B` of positive integers (pairwise coprimality
  is not needed), `β = ∏B`, `1 ≤ u < β`: `(1/u + 1/(β - u))·∑_B 1/b = 1` iff `D(B) = u(β - u)`
  (`D(B) = ∑_{b∈B} β/b`) iff `∑_B 1/b = u(β - u)/β`.
* `prop:ladder` (1), finiteness (`ladder_finite`): `k ≤ 0` and `|k| < min(b/a, σ(b))`. The further
  `σ(b) ≤ log log b + O(1)` (Mertens) and part (5) (Bado's uniqueness) are not formalised.

Paper: Corollary `cor:ua`, Corollary `cor:qr`, Corollary `cor:maxbound`, Proposition `prop:twoside`,
Proposition `prop:ladder`.
-/

namespace Erdos307

open Finset

lemma Sol.swap {P Q : Finset ℕ} (h : Sol P Q) : Sol Q P :=
  ⟨h.2.1, h.1, by rw [mul_comm]; exact h.2.2⟩

/-! ### `cor:ua` -/

/-- `D` is the arithmetic derivative on squarefree numbers (Leibniz on products of distinct
primes). -/
def DerivOnSquarefree (D : ℕ → ℕ) : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → D (dprod S) = csum S

/-- The weak Ufnarovski-Åhlander statement for `D`: every cycle has period one. -/
def UAWeak (D : ℕ → ℕ) : Prop := ∀ n k : ℕ, 0 < k → D^[k] n = n → D n = n

lemma ad_deriv : DerivOnSquarefree ad := fun _ hS => ad_dprod hS

/-- **`cor:ua`, converse half.** A solution gives a period-two cycle `a ≠ b` of `D`, so it refutes
the weak UA statement. -/
theorem ua_refuted_by_solution {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {P Q : Finset ℕ}
    (h : Sol P Q) : (∃ a b : ℕ, a ≠ b ∧ D a = b ∧ D b = a) ∧ ¬ UAWeak D := by
  obtain ⟨hdisj, h1, h2⟩ := h.structure
  obtain ⟨hPne, -⟩ := (ne_empty_of_eq h.2.2).symm
  have hab : dprod P ≠ dprod Q := by
    have hdP : dprod P ≠ 0 := (dprod_pos h.1).ne'
    have hdQ : dprod Q ≠ 0 := (dprod_pos h.2.1).ne'
    have heq' : (csum P : ℚ) / dprod P * ((csum Q : ℚ) / dprod Q) = 1 := by
      rw [← recipSum_eq P h.1, ← recipSum_eq Q h.2.1]; exact h.2.2
    exact (bridge_forward h.1 h.2.1 hPne hdP hdQ heq').2.2
  have hDa : D (dprod P) = dprod Q := by rw [hD P h.1, h1]
  have hDb : D (dprod Q) = dprod P := by rw [hD Q h.2.1, h2]
  refine ⟨⟨dprod P, dprod Q, hab, hDa, hDb⟩, fun hUA => ?_⟩
  have h2it : D^[2] (dprod P) = dprod P := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [hDa, hDb]
  have := hUA (dprod P) 2 (by norm_num) h2it
  rw [hDa] at this
  exact hab this.symm

/-- **`cor:ua`.** If every cycle of the arithmetic derivative has period one, \#307 has answer
no. -/
theorem ua_no_solution {D : ℕ → ℕ} (hD : DerivOnSquarefree D) (hUA : UAWeak D) :
    ¬ ∃ P Q : Finset ℕ, Sol P Q := by
  rintro ⟨P, Q, h⟩
  exact (ua_refuted_by_solution hD h).2 hUA

/-! ### `cor:qr` -/

/-- **`cor:qr`.** For a solution and `ℓ ∈ P ∪ Q`: `ℓ` divides exactly one of `a = ∏P`, `b = ∏Q`,
so `ℓ ∤ a + b`; and `N/ℓ` is a nonzero square modulo `ℓ`, i.e. `(N/ℓ | ℓ) = +1`. -/
theorem qr_solution {P Q : Finset ℕ} (h : Sol P Q) {ℓ : ℕ} [hf : Fact ℓ.Prime] (hℓ : ℓ ∈ P ∪ Q) :
    (ℓ ∣ dprod P ↔ ¬ ℓ ∣ dprod Q) ∧ ¬ ℓ ∣ dprod P + dprod Q ∧
      ((dprod (P ∪ Q) / ℓ : ℕ) : ZMod ℓ) ≠ 0 ∧ IsSquare ((dprod (P ∪ Q) / ℓ : ℕ) : ZMod ℓ) ∧
      legendreSym ℓ ((dprod (P ∪ Q) / ℓ : ℕ) : ℤ) = 1 := by
  obtain ⟨hdisj, h1, h2⟩ := h.structure
  have hexact : (ℓ ∣ dprod P ↔ ¬ ℓ ∣ dprod Q) := by
    rcases Finset.mem_union.mp hℓ with hP | hQ
    · exact ⟨fun _ => not_dvd_dprod h.2.1 hf.out (Finset.disjoint_left.mp hdisj hP),
        fun _ => Finset.dvd_prod_of_mem _ hP⟩
    · exact ⟨fun hd => absurd hd (not_dvd_dprod h.1 hf.out (Finset.disjoint_right.mp hdisj hQ)),
        fun hn => absurd (Finset.dvd_prod_of_mem _ hQ) hn⟩
  have hsum : ¬ ℓ ∣ dprod P + dprod Q := by
    intro hd
    by_cases hP : ℓ ∣ dprod P
    · exact (hexact.mp hP) ((Nat.dvd_add_right hP).mp hd)
    · exact hP ((Nat.dvd_add_left (not_not.mp (fun hq => hP (hexact.mpr hq)))).mp hd)
  have hsq := plus_square hdisj h1 h2
  have hns : (((dprod P + dprod Q : ℕ) : ℕ) : ZMod ℓ) ≠ 0 := fun h0 =>
    hsum ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  obtain ⟨hne, hsqr⟩ := qr_filter h.primes hℓ hsq hns
  exact ⟨hexact, hsum, hne, hsqr, l61nec_L h hℓ⟩

/-! ### `cor:maxbound` -/

/-- The identity behind `cor:maxbound`: for `q ∈ P`, with `S = (P ∪ Q) \ {q}`,
`q·N + D = q²·a₀² + b²` and `D = a₀·b` (`a₀ = ∏(P \ {q})`, `b = ∏Q`). -/
lemma maxbound_identity {P Q : Finset ℕ} (h : Sol P Q) {q : ℕ} (hq : q ∈ P) :
    q * csum ((P ∪ Q).erase q) + dprod ((P ∪ Q).erase q)
        = q ^ 2 * dprod (P.erase q) ^ 2 + dprod Q ^ 2 ∧
      dprod ((P ∪ Q).erase q) = dprod (P.erase q) * dprod Q := by
  obtain ⟨hdisj, h1, h2⟩ := h.structure
  have hqQ : q ∉ Q := Finset.disjoint_left.mp hdisj hq
  have hS : (P ∪ Q).erase q = P.erase q ∪ Q := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hqQ]
  have hdisj0 : Disjoint (P.erase q) Q :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
  have hD : dprod ((P ∪ Q).erase q) = dprod (P.erase q) * dprod Q := by
    rw [hS]; unfold dprod; exact Finset.prod_union hdisj0
  have hPq : dprod P = q * dprod (P.erase q) := by
    unfold dprod; exact (Finset.mul_prod_erase P (fun x => x) hq).symm
  have hqU : q ∈ P ∪ Q := Finset.mem_union_left _ hq
  have hnot : q ∉ (P ∪ Q).erase q := Finset.notMem_erase q _
  have hins : {q} ∪ (P ∪ Q).erase q = P ∪ Q := by
    rw [← Finset.insert_eq, Finset.insert_erase hqU]
  have hd1 : Disjoint ({q} : Finset ℕ) ((P ∪ Q).erase q) := Finset.disjoint_singleton_left.mpr hnot
  have hq0 : 0 < q := (h.1 q hq).pos
  have hcs := csum_union_eq hd1
  rw [hins] at hcs
  have hcq : csum ({q} : Finset ℕ) = 1 := by
    simp [csum, dprod, Nat.div_self hq0]
  have hdq : dprod ({q} : Finset ℕ) = q := by simp [dprod]
  rw [hcq, hdq] at hcs
  have hpy := pyth_sum_of_squares hdisj h1 h2
  refine ⟨?_, hD⟩
  rw [hPq] at hpy
  calc q * csum ((P ∪ Q).erase q) + dprod ((P ∪ Q).erase q) = csum (P ∪ Q) := by rw [hcs]; ring
    _ = _ := by rw [hpy]; ring

/-- The real-number core of `cor:maxbound`. -/
lemma maxbound_real {q a0 b D N : ℝ} (hq : 2 ≤ q) (ha0 : 1 ≤ a0) (hb : 1 ≤ b) (hD : D = a0 * b)
    (hid : q * N + D = q ^ 2 * a0 ^ 2 + b ^ 2) (hcase : a0 = 1 ∨ 2 ≤ a0) :
    (N < 2 * D → q ≤ D / (2 * D - N)) ∧
      (2 * D ≤ N → q ≤ (N + Real.sqrt (N ^ 2 - 4 * D ^ 2 + 4 * D)) / 2) := by
  constructor
  · intro hN
    have hpos : 0 < 2 * D - N := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg (q * a0 - b)]
  · intro hN
    rcases hcase with h1 | h2
    · subst h1
      have hDb : D = b := by rw [hD]; ring
      subst hDb
      have hsq : (2 * q - N) ^ 2 = N ^ 2 - 4 * D ^ 2 + 4 * D := by
        rw [hD]; nlinarith [hid]
      have := Real.abs_le_sqrt (le_of_eq hsq)
      have := le_abs_self (2 * q - N)
      linarith
    · have hD1 : D ≤ N / 2 := by linarith
      have hqN : q ≤ N / 2 := by
        by_contra hlt; push Not at hlt
        have hqpos : 0 < q := by linarith
        have hA : 4 * q ^ 2 ≤ q ^ 2 * a0 ^ 2 := by
          have : (4 : ℝ) ≤ a0 ^ 2 := by nlinarith
          nlinarith
        have hB : q * N < 2 * q ^ 2 := by nlinarith
        have hb2 : 1 ≤ b ^ 2 := by nlinarith
        nlinarith
      have := Real.sqrt_nonneg (N ^ 2 - 4 * D ^ 2 + 4 * D)
      linarith

/-- **`cor:maxbound`.** For a solution `(P, Q)` and every `q ∈ U = P ∪ Q` (in particular
`q = max U`), with `S = U \ {q}`, `D = ∏S`, `N = ∑_{p∈S} D/p`:
`N < 2D ⟹ q ≤ D/(2D - N)` and `N ≥ 2D ⟹ q ≤ (N + √(N² - 4D² + 4D))/2`. -/
theorem maxbound {P Q : Finset ℕ} (h : Sol P Q) {q : ℕ} (hq : q ∈ P ∪ Q) :
    ((csum ((P ∪ Q).erase q) : ℝ) < 2 * (dprod ((P ∪ Q).erase q) : ℝ) →
        (q : ℝ) ≤ (dprod ((P ∪ Q).erase q) : ℝ) /
          (2 * (dprod ((P ∪ Q).erase q) : ℝ) - (csum ((P ∪ Q).erase q) : ℝ))) ∧
      (2 * (dprod ((P ∪ Q).erase q) : ℝ) ≤ (csum ((P ∪ Q).erase q) : ℝ) →
        (q : ℝ) ≤ ((csum ((P ∪ Q).erase q) : ℝ) +
          Real.sqrt ((csum ((P ∪ Q).erase q) : ℝ) ^ 2 - 4 * (dprod ((P ∪ Q).erase q) : ℝ) ^ 2
            + 4 * (dprod ((P ∪ Q).erase q) : ℝ))) / 2) := by
  -- reduce to `q ∈ P` by symmetry
  have key : ∀ {P Q : Finset ℕ}, Sol P Q → q ∈ P →
      ((csum ((P ∪ Q).erase q) : ℝ) < 2 * (dprod ((P ∪ Q).erase q) : ℝ) →
        (q : ℝ) ≤ (dprod ((P ∪ Q).erase q) : ℝ) /
          (2 * (dprod ((P ∪ Q).erase q) : ℝ) - (csum ((P ∪ Q).erase q) : ℝ))) ∧
      (2 * (dprod ((P ∪ Q).erase q) : ℝ) ≤ (csum ((P ∪ Q).erase q) : ℝ) →
        (q : ℝ) ≤ ((csum ((P ∪ Q).erase q) : ℝ) +
          Real.sqrt ((csum ((P ∪ Q).erase q) : ℝ) ^ 2 - 4 * (dprod ((P ∪ Q).erase q) : ℝ) ^ 2
            + 4 * (dprod ((P ∪ Q).erase q) : ℝ))) / 2) := by
    intro P Q h hq
    obtain ⟨hid, hD⟩ := maxbound_identity h hq
    have hP0 : ∀ x ∈ P.erase q, x.Prime := fun x hx => h.1 x (Finset.mem_of_mem_erase hx)
    have ha0 : 1 ≤ dprod (P.erase q) := dprod_pos hP0
    have hb : 1 ≤ dprod Q := dprod_pos h.2.1
    have hq2 : 2 ≤ q := (h.1 q hq).two_le
    have hcase : (dprod (P.erase q) : ℝ) = 1 ∨ 2 ≤ (dprod (P.erase q) : ℝ) := by
      rcases Nat.lt_or_ge (dprod (P.erase q)) 2 with hl | hl
      · left; have : dprod (P.erase q) = 1 := by omega
        rw [this]; norm_num
      · right; exact_mod_cast hl
    exact maxbound_real (q := (q : ℝ)) (a0 := (dprod (P.erase q) : ℝ)) (b := (dprod Q : ℝ))
      (D := (dprod ((P ∪ Q).erase q) : ℝ)) (N := (csum ((P ∪ Q).erase q) : ℝ)) (by exact_mod_cast hq2) (by exact_mod_cast ha0) (by exact_mod_cast hb)
      (by exact_mod_cast hD) (by exact_mod_cast hid) hcase
  rcases Finset.mem_union.mp hq with hP | hQ
  · exact key h hP
  · have := key h.swap hQ
    rwa [Finset.union_comm] at this

/-! ### `prop:twoside` -/

lemma recip_family {B : Finset ℕ} (hB : ∀ b ∈ B, 0 < b) :
    (csum B : ℚ) = (dprod B : ℚ) * ∑ b ∈ B, (b : ℚ)⁻¹ := by
  rw [csum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b hb => cast_dprod_div hb (hB b hb).ne')

/-- **`prop:twoside`.** For a family `B` of positive integers, `β = ∏B` and an integer `u` with
`1 ≤ u < β`: `{u, β - u}` and `B` satisfy `(1/u + 1/(β - u))·∑_B 1/b = 1` iff `D(B) = u(β - u)`
iff `∑_B 1/b = u(β - u)/β`. -/
theorem twoside_family {B : Finset ℕ} (hB : ∀ b ∈ B, 0 < b) {u : ℕ} (hu : 1 ≤ u)
    (huβ : u < dprod B) :
    (((1 : ℚ) / u + 1 / ((dprod B : ℚ) - u)) * ∑ b ∈ B, (b : ℚ)⁻¹ = 1 ↔
        csum B = u * (dprod B - u)) ∧
      (((1 : ℚ) / u + 1 / ((dprod B : ℚ) - u)) * ∑ b ∈ B, (b : ℚ)⁻¹ = 1 ↔
        ∑ b ∈ B, (b : ℚ)⁻¹ = (u : ℚ) * ((dprod B : ℚ) - u) / (dprod B : ℚ)) := by
  have hβ : (dprod B : ℚ) ≠ 0 := by
    have : 0 < dprod B := by omega
    exact_mod_cast this.ne'
  have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have hv : (dprod B : ℚ) - u ≠ 0 := by
    have : (u : ℚ) < dprod B := by exact_mod_cast huβ
    linarith
  refine ⟨?_, twoside_iff hβ hu0 hv⟩
  rw [twoside_iff_D hβ hu0 hv, ← recip_family hB]
  have hcast : ((u * (dprod B - u) : ℕ) : ℚ) = (u : ℚ) * ((dprod B : ℚ) - u) := by
    rw [Nat.cast_mul, Nat.cast_sub huβ.le]
  rw [← hcast]
  exact_mod_cast Iff.rfl

/-! ### `prop:ladder` (1): the ladder is finite -/

/-- **`prop:ladder` (1).** For a Pythagorean pair on prime sets (`a = ∏A < b = ∏B`, `A` nonempty)
with parameter `k` (`a' = b + ak`, `b' = a - bk`): `k ≤ 0` and `|k| < min(b/a, σ(b))`. -/
theorem ladder_finite {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime)
    (hAne : A.Nonempty) {k : ℤ} (hab : dprod A < dprod B)
    (h1 : (csum A : ℤ) = dprod B + dprod A * k) (h2 : (csum B : ℤ) = dprod A - dprod B * k) :
    k ≤ 0 ∧ ((-k : ℤ) : ℚ) < (dprod B : ℚ) / (dprod A : ℚ) ∧
      ((-k : ℤ) : ℚ) < ∑ q ∈ B, (q : ℚ)⁻¹ := by
  have ha : (0 : ℚ) < (dprod A : ℚ) := by exact_mod_cast dprod_pos hA
  have hb : (0 : ℚ) < (dprod B : ℚ) := by exact_mod_cast dprod_pos hB
  have habZ : (dprod A : ℤ) < (dprod B : ℤ) := by exact_mod_cast hab
  have hk : k ≤ 0 := by
    by_contra hk; push Not at hk
    have hcB : (0 : ℤ) ≤ (csum B : ℤ) := by positivity
    nlinarith
  have hsA : 0 < ∑ p ∈ A, (p : ℚ)⁻¹ :=
    Finset.sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast (hA p hp).pos)) hAne
  have hcA : (0 : ℚ) < (csum A : ℚ) := by
    rw [recipSum_eq A hA] at hsA
    exact (div_pos_iff_of_pos_right ha).mp hsA
  have h1Q : (csum A : ℚ) = (dprod B : ℚ) + (dprod A : ℚ) * (k : ℚ) := by exact_mod_cast h1
  have h2Q : (csum B : ℚ) = (dprod A : ℚ) - (dprod B : ℚ) * (k : ℚ) := by exact_mod_cast h2
  refine ⟨hk, ?_, ?_⟩
  · push_cast
    rw [lt_div_iff₀ ha]
    nlinarith
  · push_cast
    rw [recipSum_eq B hB, lt_div_iff₀ hb, h2Q]
    nlinarith

end Erdos307
