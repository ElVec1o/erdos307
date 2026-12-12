import Erdos307.Lvl60Factor
import Erdos307.RootCount

/-!
# Single-tail families are decided by factoring: the root count

Completes `prop:lvl60factor`. `Lvl60Factor.lvl60_factor` proves: `A = A_S = N + 2D` is odd and
coprime to `D = D_S`, and `x = a + b` satisfies `x² = A q + D`, `0 < x < A`. The count was missing
(strict calibration of 2026-12-12: borderline). Here:

* `sqrtSet_card_le` : for `n` odd and `gcd(d, n) = 1`, the square roots of `d` in `ZMod n` number at
  most `2^ω(n)` (CRT submultiplicativity; at most two roots modulo an odd prime power, since a root
  is a unit and `(x - y)(x + y) = 0` with `x - y`, `x + y` summing to the unit `2x`).
* `lvl60factor_full` : every prime `q` completing `S` (with `2 ∈ S`) to a solution support lies in
  the explicit candidate set `{(r̄² - D)/A : r ∈ ZMod A, r² = D}` (`r̄` the representative in
  `[0, A)`), which has at most `2^ω(A)` elements; and `x mod A` is one of those square roots, with
  `x` its representative. So the family is decided by the square roots of `D` modulo `A` (one
  factorisation of `A` computes them) and one primality test per candidate.

The "one factorisation" and "`O(2^ω)` primality tests" are the cost of the algorithm this
describes; what is proved is the finiteness and the bound on the candidate list.

Paper: Proposition `prop:lvl60factor`.
-/

namespace Erdos307

open Finset

/-- The square roots of `d` in `ZMod n`. -/
def sqrtSet (n d : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun x => x ^ 2 = (d : ZMod n)

theorem mem_sqrtSet {n d : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ sqrtSet n d ↔ x ^ 2 = (d : ZMod n) := by
  simp [sqrtSet]

theorem sqrtSet_card_mul_le {a b d : ℕ} [NeZero a] [NeZero b] (h : Nat.Coprime a b) :
    haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    (sqrtSet (a * b) d).card ≤ (sqrtSet a d).card * (sqrtSet b d).card := by
  haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  classical
  let e := ZMod.chineseRemainder h
  have hmap : ∀ x ∈ sqrtSet (a * b) d, e x ∈ (sqrtSet a d) ×ˢ (sqrtSet b d) := by
    intro x hx
    rw [mem_sqrtSet] at hx
    have : e (x ^ 2) = e (d : ZMod (a * b)) := by rw [hx]
    rw [map_pow, map_natCast] at this
    have h1 : (e x).1 ∈ sqrtSet a d := by
      rw [mem_sqrtSet]
      have := congrArg Prod.fst this
      simpa using this
    have h2 : (e x).2 ∈ sqrtSet b d := by
      rw [mem_sqrtSet]
      have := congrArg Prod.snd this
      simpa using this
    exact Finset.mem_product.mpr ⟨h1, h2⟩
  have := Finset.card_le_card_of_injOn (fun x => e x) hmap
    (fun x _ y _ hxy => e.injective hxy)
  simpa [Finset.card_product] using this

/-- Two square roots of a unit modulo an odd prime power agree up to sign. -/
theorem sqrt_eq_or_eq_neg {p k d : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 0 < k)
    [NeZero (p ^ k)] (hd : Nat.Coprime d (p ^ k)) {x y : ZMod (p ^ k)}
    (hx : x ^ 2 = (d : ZMod (p ^ k))) (hy : y ^ 2 = (d : ZMod (p ^ k))) : y = x ∨ y = -x := by
  have hdu : IsUnit (d : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime d (p ^ k)).mpr hd
  have hxu : IsUnit x := by
    rw [← hx] at hdu; exact (isUnit_pow_iff (by norm_num)).mp hdu
  have h2 : IsUnit (2 : ZMod (p ^ k)) := by
    have hc : Nat.Coprime 2 (p ^ k) :=
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hodd)).pow_right k
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hc
  have h2x : IsUnit (2 * x) := h2.mul hxu
  have hzero : (x - y) * (x + y) = 0 := by linear_combination hx - hy
  have hnot : ¬ (p ∣ (x - y).val ∧ p ∣ (x + y).val) := by
    rintro ⟨h1, h2'⟩
    have hsum : p ∣ ((x - y) + (x + y)).val := by
      rw [ZMod.val_add]
      exact (Nat.dvd_mod_iff (dvd_pow_self p hk.ne')).mpr (Nat.dvd_add h1 h2')
    rw [show (x - y) + (x + y) = 2 * x by ring] at hsum
    exact ((isUnit_iff_not_dvd_val hp hk _).mp h2x) hsum
  rcases Classical.em (p ∣ (x - y).val) with hd' | hd'
  · have hnd : ¬ p ∣ (x + y).val := fun h => hnot ⟨hd', h⟩
    have hcop : Nat.Coprime (p ^ k) (x + y).val :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).pow_left k
    have hdvd : p ^ k ∣ (x - y).val * (x + y).val := by
      have : ((x - y) * (x + y)).val = 0 := by rw [hzero]; simp
      have hmul := ZMod.val_mul (x - y) (x + y)
      rw [this] at hmul
      exact Nat.dvd_iff_mod_eq_zero.mpr hmul.symm
    have : p ^ k ∣ (x - y).val := (Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd)
    have hlt := ZMod.val_lt (x - y)
    have h0 : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt this hlt
    left
    have := (ZMod.val_eq_zero (x - y)).mp h0
    linear_combination -this
  · have hcop : Nat.Coprime (p ^ k) (x - y).val :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd').pow_left k
    have hdvd : p ^ k ∣ (x + y).val * (x - y).val := by
      have : ((x - y) * (x + y)).val = 0 := by rw [hzero]; simp
      have hmul := ZMod.val_mul (x - y) (x + y)
      rw [this] at hmul
      rw [mul_comm]
      exact Nat.dvd_iff_mod_eq_zero.mpr hmul.symm
    have hdd : p ^ k ∣ (x + y).val := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    have hlt := ZMod.val_lt (x + y)
    have h0 : (x + y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdd hlt
    right
    have := (ZMod.val_eq_zero (x + y)).mp h0
    linear_combination this

theorem sqrtSet_card_prime_pow_le_two {p k d : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hk : 0 < k)
    [NeZero (p ^ k)] (hd : Nat.Coprime d (p ^ k)) : (sqrtSet (p ^ k) d).card ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty (sqrtSet (p ^ k) d) with he | ⟨x, hx⟩
  · simp [he]
  · have hsub : sqrtSet (p ^ k) d ⊆ {x, -x} := by
      intro y hy
      rcases sqrt_eq_or_eq_neg hp hodd hk hd (mem_sqrtSet.mp hx) (mem_sqrtSet.mp hy) with h | h
      · simp [h]
      · simp [h]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _ |>.trans (by simp))

/-- **At most `2^ω(n)` square roots** of `d` modulo an odd `n` coprime to `d`. -/
theorem sqrtSet_card_le (d : ℕ) : ∀ n : ℕ, ∀ h : NeZero n, Odd n → Nat.Coprime d n →
    (@sqrtSet n d h).card ≤ 2 ^ n.primeFactors.card := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      intro h hodd hd
      haveI := h
      have hpn : p.Prime := hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
      refine le_trans (sqrtSet_card_prime_pow_le_two hpn hp2 hk hd) ?_
      rw [Nat.primeFactors_prime_pow hk.ne' hpn]
      simp
  | zero => intro h; exact absurd rfl (NeZero.ne 0)
  | one =>
      intro h _ _
      haveI := h
      calc (sqrtSet 1 d).card ≤ Fintype.card (ZMod 1) := Finset.card_le_univ _
        _ = 1 := by simp
        _ = 2 ^ (Nat.primeFactors 1).card := by simp
  | coprime a b ha hb hab iha ihb =>
      intro h hodd hd
      haveI hA : NeZero a := ⟨by omega⟩
      haveI hB : NeZero b := ⟨by omega⟩
      haveI := h
      have hoa : Odd a := (Nat.odd_mul.mp hodd).1
      have hob : Odd b := (Nat.odd_mul.mp hodd).2
      have hda : Nat.Coprime d a := Nat.Coprime.coprime_dvd_right (dvd_mul_right a b) hd
      have hdb : Nat.Coprime d b := Nat.Coprime.coprime_dvd_right (dvd_mul_left b a) hd
      calc (sqrtSet (a * b) d).card
          ≤ (sqrtSet a d).card * (sqrtSet b d).card := sqrtSet_card_mul_le hab
        _ ≤ 2 ^ a.primeFactors.card * 2 ^ b.primeFactors.card :=
            Nat.mul_le_mul (iha hA hoa hda) (ihb hB hob hdb)
        _ = 2 ^ (a.primeFactors.card + b.primeFactors.card) := (pow_add 2 _ _).symm
        _ = 2 ^ (a * b).primeFactors.card := by
            rw [Nat.primeFactors_mul (NeZero.ne a) (NeZero.ne b),
              Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hab)]

/-- **`prop:lvl60factor`, as printed.** `S` a set of primes with `2 ∈ S`, `D = ∏S`, `N = csum S`,
`A = N + 2D`; `q ∉ S` a prime with `S ∪ {q} = P ⊔ Q` a solution support (`csum P = ∏Q`,
`csum Q = ∏P`). Then `A` is odd and coprime to `D`; `x = a + b` has `x² = Aq + D`, `0 < x < A`;
`x mod A` is a square root of `D` modulo `A` with representative `x`; and `q` lies in the candidate
set `{(r̄² - D)/A : r² = D in ZMod A}`, which has at most `2^ω(A)` elements. -/
theorem lvl60factor_full {S P Q : Finset ℕ} {q : ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S)
    (hq : q.Prime) (hqS : q ∉ S) (hdisj : Disjoint P Q) (hU : P ∪ Q = S ∪ {q})
    (h1 : csum P = dprod Q) (h2' : csum Q = dprod P) :
    haveI : NeZero (csum S + 2 * dprod S) := ⟨by have := dprod_pos hS; omega⟩
    Odd (csum S + 2 * dprod S) ∧ Nat.Coprime (csum S + 2 * dprod S) (dprod S) ∧
      (∃ x : ℕ, x ^ 2 = (csum S + 2 * dprod S) * q + dprod S ∧ 0 < x ∧
        x < csum S + 2 * dprod S ∧
        (x : ZMod (csum S + 2 * dprod S)) ∈ sqrtSet (csum S + 2 * dprod S) (dprod S) ∧
        (x : ZMod (csum S + 2 * dprod S)).val = x) ∧
      q ∈ (sqrtSet (csum S + 2 * dprod S) (dprod S)).image
          (fun r => (r.val ^ 2 - dprod S) / (csum S + 2 * dprod S)) ∧
      ((sqrtSet (csum S + 2 * dprod S) (dprod S)).image
          (fun r => (r.val ^ 2 - dprod S) / (csum S + 2 * dprod S))).card
        ≤ 2 ^ (csum S + 2 * dprod S).primeFactors.card := by
  haveI hNZ : NeZero (csum S + 2 * dprod S) := ⟨by have := dprod_pos hS; omega⟩
  obtain ⟨hodd, hcop, x, hx, hxpos, hxlt⟩ := lvl60_factor hS h2 hq hqS hdisj hU h1 h2'
  set A := csum S + 2 * dprod S with hA
  set D := dprod S with hD
  have hApos : 0 < A := by have := dprod_pos hS; omega
  have hval : (x : ZMod A).val = x := ZMod.val_natCast_of_lt hxlt
  have hmem : (x : ZMod A) ∈ sqrtSet A D := by
    rw [mem_sqrtSet]
    have := congrArg (fun n : ℕ => (n : ZMod A)) hx
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add] at this
    exact this
  refine ⟨hodd, hcop, ⟨x, hx, hxpos, hxlt, hmem, hval⟩, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(x : ZMod A), hmem, ?_⟩
    show ((x : ZMod A).val ^ 2 - D) / A = q
    rw [hval, hx, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hApos]
  · exact le_trans Finset.card_image_le (sqrtSet_card_le D A hNZ hodd (Nat.Coprime.symm hcop))

end Erdos307
