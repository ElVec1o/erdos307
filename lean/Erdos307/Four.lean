import Erdos307.Giant
import Erdos307.FourTable

/-!
# Four primes force `66`

`prop:four`. If one member of a two-cycle has exactly four primes, then `|U| ≥ 66`.

Proof (the paper's). An odd member is `prop:giant` (b) (`giant_b`: `|U| ≥ 132`). Let the member
`A = 2prg` be even, `g` its largest prime, `d = 2pr`, `p < r`. The barrier gives `g > 10¹²`, so
`σ(B) > 1/(σ(d) + 10⁻¹²)` for the other member `B`; `B = d'g + d` with `d' = pr + 2p + 2r`, so no
prime of `B` divides `2pr·d'`; and `ω(B)` is even (`omega_even_of_even_derivative`). If
`|U| < 66` then `ω(B) ≤ 60`, and `chk_contra` (`FourTable.lean`) refutes this: for the
`6,728` pairs `p ≤ 60`, `r ≤ 3000` with `σ(d)` exact (`pair_ok`), for `p ≤ 60 < 3000 < r` with
`σ(d) ≤ 1/2 + 1/p + 1/3001` and only `2, p` excluded (`tail_ok`), and for `p > 60` with
`σ(d) ≤ 1/2 + 2/61` and only `2` excluded (`big_ok`).

The Lean proof shows `ω(B) ≥ 62` in every even case, which is what `|U| ≥ 66` needs; it does not
compute the paper's per-pair minima (the smallest of which is what makes `66` sharp for this method).

Paper: Proposition `prop:four`.
-/

namespace Erdos307

open Finset

lemma four_core {Q : Finset ℕ} {p r : ℕ} (hQ : ∀ q ∈ Q, q.Prime) (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpr : p < r) (hQ2 : ∀ q ∈ Q, q ≠ 2) (hQp : ∀ q ∈ Q, q ≠ p)
    (hQr : ∀ q ∈ Q, q ≠ r) (hQd : ∀ q ∈ Q, ¬ q ∣ dpr p r) (hc : Q.card ≤ 60)
    (hm : 1 / (1 / 2 + (p : ℚ)⁻¹ + (r : ℚ)⁻¹ + 1 / 10 ^ 12) < mass Q) : False := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr.pos
  have hdv2 : ∀ q ∈ Q, ¬ q ∣ 2 := fun q hq h =>
    hQ2 q hq ((Nat.prime_dvd_prime_iff_eq (hQ q hq) Nat.prime_two).mp h)
  have hdvp : ∀ q ∈ Q, ¬ q ∣ p := fun q hq h =>
    hQp q hq ((Nat.prime_dvd_prime_iff_eq (hQ q hq) hp).mp h)
  have hdvr : ∀ q ∈ Q, ¬ q ∣ r := fun q hq h =>
    hQr q hq ((Nat.prime_dvd_prime_iff_eq (hQ q hq) hr).mp h)
  have hdv2p : ∀ q ∈ Q, ¬ q ∣ 2 * p := fun q hq h => by
    rcases (hQ q hq).dvd_mul.mp h with h' | h'
    exacts [hdv2 q hq h', hdvp q hq h']
  by_cases hp60 : p ≤ 60
  · by_cases hr3 : r ≤ 3000
    · apply chk_contra (N := 2 * p * r * dpr p r) (sn := dpr p r) (sd := 2 * p * r)
        (Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) hr.pos) hQ ?_ hc (pair_ok hp hp3 hp60 hr hpr hr3) ?_
      · intro q hq h
        rcases (hQ q hq).dvd_mul.mp h with h' | h'
        · rcases (hQ q hq).dvd_mul.mp h' with h'' | h''
          exacts [hdv2p q hq h'', hdvr q hq h'']
        · exact hQd q hq h'
      · have e : ((dpr p r : ℕ) : ℚ) / ((2 * p * r : ℕ) : ℚ) = 1 / 2 + (p : ℚ)⁻¹ + (r : ℚ)⁻¹ := by
          unfold dpr; push_cast; field_simp; try ring
        rw [e]; exact hm
    · have hr' : (3001 : ℚ) ≤ r := by exact_mod_cast (by omega : 3001 ≤ r)
      have hri : (r : ℚ)⁻¹ ≤ 1 / 3001 := by rw [one_div]; exact inv_anti₀ (by norm_num) hr'
      have ht : chk (2 * p) (3003 * p + 6002) (6002 * p) = true := by
        have := tail_ok hp hp3 hp60; unfold tailOK at this; exact this
      apply chk_contra (sd := 6002 * p) (Nat.mul_pos (by norm_num) hp.pos) hQ hdv2p hc ht
      have e : ((3003 * p + 6002 : ℕ) : ℚ) / ((6002 * p : ℕ) : ℚ) = 1 / 2 + (p : ℚ)⁻¹ + 1 / 3001 := by
        push_cast; field_simp; ring
      rw [e]
      refine lt_of_le_of_lt ?_ hm
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have hp' : (61 : ℚ) ≤ p := by exact_mod_cast (by omega : 61 ≤ p)
    have hr' : (61 : ℚ) ≤ r := by exact_mod_cast (by omega : 61 ≤ r)
    have hpi : (p : ℚ)⁻¹ ≤ 1 / 61 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp'
    have hri : (r : ℚ)⁻¹ ≤ 1 / 61 := by rw [one_div]; exact inv_anti₀ (by norm_num) hr'
    apply chk_contra (N := 2) (sn := 65) (sd := 122) (by norm_num) hQ hdv2 hc big_ok
    refine lt_of_le_of_lt ?_ hm
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

/-- The even case of `prop:four`. -/
lemma four_even {P Q : Finset ℕ} (hs : Sol P Q) (h4 : P.card = 4) (h2P : 2 ∈ P)
    (hlt : (P ∪ Q).card < 66) : False := by
  obtain ⟨hdisj, h1, h2⟩ := hs.structure
  obtain ⟨hP, hQ, heq⟩ := hs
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
    have hd : dprod P ≤ g ^ 4 := by
      unfold dprod; rw [← h4]; exact Finset.prod_le_pow_card P (fun x => x) g hgle
    have hd' : dprod P ≤ 10 ^ 48 :=
      le_trans hd (le_trans (Nat.pow_le_pow_left hle 4) (by norm_num))
    have : (dprod P : ℚ) ≤ 10 ^ 48 := by exact_mod_cast hd'
    have h0 : (0 : ℚ) ≤ dprod P := by positivity
    nlinarith
  set S := P.erase g with hSdef
  have hS3 : S.card = 3 := by rw [hSdef, Finset.card_erase_of_mem hgP, h4]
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
  have hcardU : (P ∪ Q).card = 4 + Q.card := by
    rw [Finset.card_union_of_disjoint hdisj, h4]
  have h2S : 2 ∈ S := Finset.mem_erase.mpr ⟨by omega, h2P⟩
  obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp
    (show (S.erase 2).card = 2 by rw [Finset.card_erase_of_mem h2S, hS3])
  have hS_ab : S = ({2} ∪ {a}) ∪ {b} := by
    rw [← union_erase_singleton h2S, hTab]; ext x; simp; tauto
  have hS_ba : S = ({2} ∪ {b}) ∪ {a} := by
    rw [hS_ab]; ext x; simp; tauto
  obtain ⟨p, r, hpr, hpE, hSpr⟩ : ∃ p r, p < r ∧ p ∈ S.erase 2 ∧ S = ({2} ∪ {p}) ∪ {r} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, by rw [hTab]; simp, hS_ab⟩
    · exact ⟨b, a, h, by rw [hTab]; simp, hS_ba⟩
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hpE
  have hpS : p ∈ S := Finset.mem_of_mem_erase hpE
  have hrS : r ∈ S := by rw [hSpr]; simp
  have hp : p.Prime := hP p (hSP p hpS)
  have hr : r.Prime := hP r (hSP r hrS)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr2 : r ≠ 2 := by omega
  have hd2p : Disjoint ({2} : Finset ℕ) {p} := Finset.disjoint_singleton.mpr (Ne.symm hp2)
  have hrn : r ∉ ({2} ∪ {p} : Finset ℕ) := by simp; omega
  have hpn : p ∉ ({2} : Finset ℕ) := by simp; omega
  have hmS' : mass S = 1 / 2 + (p : ℚ)⁻¹ + (r : ℚ)⁻¹ := by
    rw [hSpr]; unfold mass
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hrn), Finset.sum_union hd2p]
    simp
  have hcS : csum S = dpr p r := by
    rw [hSpr, csum_insert_prime hrn hr.pos, csum_insert_prime hpn hp.pos,
      dprod_insert_prime hpn]
    simp [csum, dprod, dpr]; ring
  have hdS : dprod S = 2 * p * r := by
    rw [hSpr, dprod_insert_prime hrn, dprod_insert_prime hpn]; simp [dprod]
  have hgS : g ∉ S := Finset.notMem_erase g P
  have hPeq : P = S ∪ {g} := (union_erase_singleton hgP).symm
  have hdQ : dprod Q = g * dpr p r + 2 * p * r := by
    rw [← h1, hPeq, csum_insert_prime hgS (by omega), hcS, hdS]
  have hQ2 : ∀ q ∈ Q, q ≠ 2 := fun q hq h => Finset.disjoint_right.mp hdisj hq (h ▸ h2P)
  have hQp : ∀ q ∈ Q, q ≠ p := fun q hq h => Finset.disjoint_right.mp hdisj hq (h ▸ hSP p hpS)
  have hQr : ∀ q ∈ Q, q ≠ r := fun q hq h => Finset.disjoint_right.mp hdisj hq (h ▸ hSP r hrS)
  have hQd : ∀ q ∈ Q, ¬ q ∣ dpr p r := by
    intro q hq hdiv
    have hqd : q ∣ dprod Q := Finset.dvd_prod_of_mem _ hq
    rw [hdQ] at hqd
    have h2pr : q ∣ 2 * p * r := (Nat.dvd_add_right (Dvd.dvd.mul_left hdiv g)).mp hqd
    have hqp := hQ q hq
    rcases hqp.dvd_mul.mp h2pr with h | h
    · rcases hqp.dvd_mul.mp h with h' | h'
      · exact hQ2 q hq ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h')
      · exact hQp q hq ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h')
    · exact hQr q hq ((Nat.prime_dvd_prime_iff_eq hqp hr).mp h)
  have hev : Even Q.card := by
    apply omega_even_of_even_derivative hQ
    · intro q hq; exact (hQ q hq).odd_of_ne_two (hQ2 q hq)
    · rw [h2]; exact (even_iff_two_dvd).mpr (Finset.dvd_prod_of_mem _ h2P)
  have hQc : Q.card ≤ 60 := by rcases hev with ⟨k, hk⟩; omega
  rw [hmS'] at hmQ
  exact four_core hQ hp hr hp3 hpr hQ2 hQp hQr hQd hQc hmQ

/-- **`prop:four`.** If one member of a two-cycle has exactly four primes, then `|U| ≥ 66`. -/
theorem four_primes_66 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (h4 : P.card = 4) :
    66 ≤ (P ∪ Q).card := by
  by_cases h2P : 2 ∈ P
  · by_contra hlt
    push Not at hlt
    exact four_even ⟨hP, hQ, heq⟩ h4 h2P hlt
  · have := (giant_b hP hQ heq h2P).2.1 h4
    omega

end Erdos307
