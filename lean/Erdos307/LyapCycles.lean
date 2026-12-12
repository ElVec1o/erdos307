import Erdos307.WindowCost
import Erdos307.SolutionCorollaries
import Erdos307.HalfLyap

/-!
# The half-mass Lyapunov function on integers, and no cycle in its region

Completes `thm:halflyap` and `cor:lyapbarrier`, whose anchors (`HalfLyap.lean`) were the real
inequalities `log_lt_half_sub`, `delta_decreasing`, `two_le_add_of_mul_eq_one` only (the
arithmetic inputs, coprimality of `n, n'` and `n' = n σ(n)`, were left to the reader).
Here `σ(m) = ∑_{p ∣ m} 1/p` over the prime factors (`sig`), `δ(m) = log m + σ(m)/2` (`halfDelta`), and
the derivative is any `D : ℕ → ℕ` that is the arithmetic derivative on squarefree numbers
(`DerivOnSquarefree D`; the arithmetic derivative is one, `ad` is another); on squarefree `n`,
`D n = ad n` (`deriv_eq_ad`).

* `thm:halflyap` (`halflyap_full`): `n` squarefree, `n'` squarefree, `σ(n n') < 2` ⟹
  `δ(n') < δ(n)`.
* `cor:lyapbarrier` (`lyapbarrier_cycles`, `lyapbarrier_two`): no cycle `n₀ → n₁ → ⋯ → n_L = n₀`
  (`L ≥ 1`) of `D` with squarefree members and `σ(n_i n_i') < 2` for every `i`; a two-cycle
  `a' = b`, `b' = a`, `a ≠ b`, with squarefree members has `σ(ab) = σ(a) + σ(b) > 2` and
  `ab ≥ Π₅₉`. (The squarefreeness of two-cycle members is `thm:structure`; for the derivative
  itself it is not formalised here, since the library has no derivative on all of `ℕ`.)

Paper: Theorem `thm:halflyap`, Corollary `cor:lyapbarrier`.
-/

namespace Erdos307

open Finset

/-- `σ(m)`, the reciprocal sum over the prime factors. -/
noncomputable def sig (m : ℕ) : ℝ := ∑ p ∈ m.primeFactors, ((p : ℕ) : ℝ)⁻¹

/-- `δ(m) = log m + σ(m)/2`. -/
noncomputable def halfDelta (m : ℕ) : ℝ := Real.log m + sig m / 2

lemma deriv_eq_ad {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {n : ℕ} (hn : Squarefree n) :
    D n = ad n := by
  have h := hD n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hd : dprod n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hn
  rw [hd] at h
  exact h

lemma disjoint_ad (n : ℕ) : Disjoint n.primeFactors (ad n).primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  have hA : ∀ q ∈ n.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have h1 : p ∣ dprod n.primeFactors := Finset.dvd_prod_of_mem _ hpA
  have h2 : p ∣ csum n.primeFactors := Nat.dvd_of_mem_primeFactors hpB
  have h3 : p ∣ Nat.gcd (csum n.primeFactors) (dprod n.primeFactors) := Nat.dvd_gcd h2 h1
  rw [Nat.Coprime.gcd_eq_one (rigidity_coprime _ hA)] at h3
  exact (hA p hpA).one_lt.ne' (Nat.dvd_one.mp h3)

/-- `σ(n n') = σ(n) + σ(n')` for `n, n' ≠ 0`. -/
lemma sig_mul_ad {n : ℕ} (hn : n ≠ 0) (had : ad n ≠ 0) : sig (n * ad n) = sig n + sig (ad n) := by
  unfold sig
  rw [Nat.primeFactors_mul hn had, Finset.sum_union (disjoint_ad n)]

/-- `n' = n σ(n)` for squarefree `n`. -/
lemma ad_eq_mul_sig {n : ℕ} (hn : Squarefree n) : (ad n : ℝ) = (n : ℝ) * sig n := by
  have hA : ∀ q ∈ n.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hd : dprod n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hn
  have hdpos : (0 : ℚ) < (dprod n.primeFactors : ℚ) := by exact_mod_cast dprod_pos hA
  have hq := recipSum_eq n.primeFactors hA
  have hq0 : (csum n.primeFactors : ℚ) = (dprod n.primeFactors : ℚ) * ∑ p ∈ n.primeFactors, (p : ℚ)⁻¹ := by
    rw [hq]; field_simp
  have hq' : (csum n.primeFactors : ℚ) = (n : ℚ) * ∑ p ∈ n.primeFactors, (p : ℚ)⁻¹ := by
    have e : (dprod n.primeFactors : ℚ) = (n : ℚ) := by exact_mod_cast hd
    rw [hq0, e]
  have hr := congrArg (fun z : ℚ => (z : ℝ)) hq'
  simp only [Rat.cast_natCast, Rat.cast_mul] at hr
  unfold sig
  rw [← recipR_cast]
  exact hr

/-- **`thm:halflyap`, on integers.** `n` squarefree, `n'` squarefree, `σ(n n') < 2` ⟹
`δ(n') < δ(n)`. -/
theorem halflyap_full {n : ℕ} (hn : Squarefree n) (hn' : Squarefree (ad n))
    (h : sig (n * ad n) < 2) : halfDelta (ad n) < halfDelta n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have had0 : ad n ≠ 0 := hn'.ne_zero
  rw [sig_mul_ad hn0 had0] at h
  have hsig0 : 0 < sig n := by
    have hne : n.primeFactors.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply had0
      unfold ad csum; rw [hem]; rfl
    exact Finset.sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).pos)) hne
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlog : Real.log (ad n : ℝ) = Real.log n + Real.log (sig n) := by
    rw [ad_eq_mul_sig hn, Real.log_mul hnpos.ne' hsig0.ne']
  have hd := delta_decreasing hsig0 h
  unfold halfDelta
  rw [hlog]
  linarith

/-- **`cor:lyapbarrier`, cycles of every length.** No cycle `n₀ → ⋯ → n_L = n₀` (`L ≥ 1`) of the
derivative with squarefree members has `σ(n_i n_i') < 2` at every step. -/
theorem lyapbarrier_cycles {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {L : ℕ} (hL : 0 < L)
    (c : ℕ → ℕ) (hstep : ∀ i < L, c (i + 1) = D (c i)) (hper : c L = c 0)
    (hsq : ∀ i < L, Squarefree (c i)) (hmass : ∀ i < L, sig (c i * D (c i)) < 2) : False := by
  have hdec : ∀ i < L, halfDelta (c (i + 1)) < halfDelta (c i) := by
    intro i hi
    have hsqi := hsq i hi
    have hsq' : Squarefree (ad (c i)) := by
      rw [← deriv_eq_ad hD hsqi, ← hstep i hi]
      rcases Nat.lt_or_ge (i + 1) L with h' | h'
      · exact hsq _ h'
      · have : i + 1 = L := by omega
        rw [this, hper]; exact hsq 0 hL
    have hm := hmass i hi
    rw [deriv_eq_ad hD hsqi] at hm
    rw [hstep i hi, deriv_eq_ad hD hsqi]
    exact halflyap_full hsqi hsq' hm
  have hchain : ∀ k, 1 ≤ k → k ≤ L → halfDelta (c k) < halfDelta (c 0) := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact hdec 0 hL
      · exact lt_trans (hdec m (by omega)) (ih h0 (by omega))
  have := hchain L hL le_rfl
  rw [hper] at this
  exact lt_irrefl _ this

/-- **`cor:lyapbarrier`, the two-cycle.** A two-cycle `D a = b`, `D b = a`, `a ≠ b`, with squarefree
members has `σ(ab) = σ(a) + σ(b) ≥ 2√(σ(a)σ(b)) = 2`, in fact `σ(ab) > 2`, and `ab ≥ Π₅₉`. -/
theorem lyapbarrier_two {D : ℕ → ℕ} (hD : DerivOnSquarefree D) {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : D a = b) (hba : D b = a) (_hne : a ≠ b) :
    sig (a * b) = sig a + sig b ∧ sig a * sig b = 1 ∧ 2 ≤ sig a + sig b ∧ 2 < sig (a * b) ∧
      (P59 : ℚ) ≤ ((a * b : ℕ) : ℚ) := by
  have hab' : ad a = b := (deriv_eq_ad hD ha).symm.trans hab
  have hba' : ad b = a := (deriv_eq_ad hD hb).symm.trans hba
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hsplit : sig (a * b) = sig a + sig b := by
    have := sig_mul_ad ha0 (by rw [hab']; exact hb0)
    rwa [hab'] at this
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have e1 : (b : ℝ) = (a : ℝ) * sig a := by rw [← hab']; exact ad_eq_mul_sig ha
  have e2 : (a : ℝ) = (b : ℝ) * sig b := by rw [← hba']; exact ad_eq_mul_sig hb
  have hprod : sig a * sig b = 1 := by
    have : (a : ℝ) * 1 = (a : ℝ) * (sig a * sig b) := by
      calc (a : ℝ) * 1 = (b : ℝ) * sig b := by rw [mul_one]; exact e2
        _ = (a : ℝ) * (sig a * sig b) := by rw [e1]; ring
    exact (mul_left_cancel₀ hapos.ne' this).symm
  have hsa0 : 0 ≤ sig a := Finset.sum_nonneg (fun p _ => by positivity)
  have hsb0 : 0 ≤ sig b := Finset.sum_nonneg (fun p _ => by positivity)
  have hsapos : 0 < sig a := by
    rcases lt_or_eq_of_le hsa0 with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hprod; norm_num at hprod
  have hsbpos : 0 < sig b := by
    rcases lt_or_eq_of_le hsb0 with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hprod; norm_num at hprod
  have h2 := two_le_add_of_mul_eq_one hsapos hsbpos hprod
  -- the prime-set solution
  set P := a.primeFactors with hP
  set Q := b.primeFactors with hQ
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hheq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
    have : (((∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      rw [Rat.cast_mul, recipR_cast, recipR_cast, Rat.cast_one]; exact hprod
    exact_mod_cast this
  have hsol : Sol P Q := ⟨hPp, hQp, hheq⟩
  have hM := l61nec_M hsol
  have hM' : (2 : ℝ) < sig (a * b) := by
    have h2' : ((2 : ℚ) : ℝ) < ((mass (P ∪ Q) : ℚ) : ℝ) := by exact_mod_cast hM
    unfold mass at h2'
    rw [recipR_cast] at h2'
    unfold sig
    rw [Nat.primeFactors_mul ha0 hb0]
    simpa using h2'
  obtain ⟨-, hbar, -⟩ := erdos307_barrier_sharp hPp hQp hheq
  have hdisj : Disjoint P Q := hsol.structure.1
  have hR : dprod (P ∪ Q) = a * b := by
    unfold dprod; rw [Finset.prod_union hdisj]
    have h1 : ∏ p ∈ P, p = a := Nat.prod_primeFactors_of_squarefree ha
    have h2 : ∏ p ∈ Q, p = b := Nat.prod_primeFactors_of_squarefree hb
    rw [h1, h2]
  rw [hR] at hbar
  exact ⟨hsplit, hprod, h2, hM', hbar⟩

end Erdos307
