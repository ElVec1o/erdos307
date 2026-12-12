import Erdos307.BarrierSharp
import Erdos307.RhoBarrier
import Erdos307.Coprime
import Erdos307.Coprime60

/-!
# The coprime variant inherits the closed level, as stated

Completes `cor:coprime60`, whose earlier anchor (`Coprime60.lean`) was the per-element loss bound
only. Setting: finite sets `P, Q` of integers `≥ 2`, disjoint, whose elements are pairwise coprime
(the open form of the variant, `1 ∉ P ∪ Q`), with `(∑_P 1/e)(∑_Q 1/e) = 1`.

`coprime60_full`: `|P ∪ Q| ≥ 60` and `∏P, ∏Q > 3.50·10⁵⁷` (in fact `> 3.5053·10⁵⁷`).

The proof is the paper's. Least prime factors `ℓ(e)` are distinct (`minFac_injOn`), so
`T(U) ≤ ∑ 1/ℓ(e)` is a reciprocal sum over `|U|` distinct primes; rigidity holds for coprime
families (`Coprime.coprime_numerator`), and `s ≠ 1` (`Coprime.sum_inv_ne_one`), so `T(U) > 2` and
`|U| ≥ 59`. At `|U| = 59` a composite `e` (so `e ≥ ℓ²`) costs at least `276/277²` if `ℓ ≤ 277`
(`loss_at_277`), more than the slack `T₅₉ - 2`, and leaves at most `T₅₈ + 1/281² < 2` if
`ℓ ≥ 281`; so every element is prime and `erdos307_sixty` (`prop:close59`) applies. The product
bound is `thm:barrier`(b) with `ratio_of_extremal` run on the least prime factors at `|U| ≥ 60`.

Paper: Corollary `cor:coprime60`.
-/

namespace Erdos307

open Finset

/-- Least prime factors are injective on a pairwise coprime family of integers `≥ 2`. -/
lemma minFac_injOn {U : Finset ℕ} (h2 : ∀ e ∈ U, 2 ≤ e)
    (hcop : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → Nat.Coprime a b) :
    ∀ a ∈ U, ∀ b ∈ U, Nat.minFac a = Nat.minFac b → a = b := by
  intro a ha b hb hab
  by_contra hne
  have hg := hcop a ha b hb hne
  have h1 : Nat.minFac a ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.minFac_dvd a) (hab ▸ Nat.minFac_dvd b)
  rw [Nat.Coprime.gcd_eq_one hg, Nat.dvd_one, Nat.minFac_eq_one_iff] at h1
  have := h2 a ha; omega

/-- For a family of positive integers, `csum S = dprod S · ∑ 1/e`. -/
lemma csum_eq_general {S : Finset ℕ} (hS : ∀ e ∈ S, 0 < e) :
    (csum S : ℚ) = (dprod S : ℚ) * ∑ e ∈ S, (e : ℚ)⁻¹ := by
  unfold csum
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hdvd : e ∣ dprod S := Finset.dvd_prod_of_mem _ he
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast (hS e he).ne'
  rw [Nat.cast_div hdvd he0, div_eq_mul_inv]

lemma prime_gt_277 {l : ℕ} (hl : l.Prime) (h : 277 < l) : 281 ≤ l := by
  by_contra h'
  push Not at h'
  interval_cases l <;> norm_num at hl

lemma T59_slack : (N59 : ℚ) / (P59 : ℚ) - 276 / 277 ^ 2 < 2 := by unfold N59 P59; norm_num
lemma T58_slack : (N58 : ℚ) / (P58 : ℚ) + 1 / 281 ^ 2 < 2 := by unfold N58 P58; norm_num

/-- One side of `cor:coprime60`: `|U| ≥ 60` and `(∏P)² ≥ Π₆₀/T₆₀`. -/
theorem coprime60_side {P Q : Finset ℕ} (h2 : ∀ e ∈ P ∪ Q, 2 ≤ e) (hdisj : Disjoint P Q)
    (hcop : ∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → Nat.Coprime a b)
    (heq : (∑ e ∈ P, (e : ℚ)⁻¹) * (∑ e ∈ Q, (e : ℚ)⁻¹) = 1) :
    60 ≤ (P ∪ Q).card ∧ C60s ≤ (dprod P : ℚ) ^ 2 := by
  set U := P ∪ Q with hUdef
  have hpos : ∀ e ∈ U, 0 < e := fun e he => by have := h2 e he; omega
  have hinj := minFac_injOn h2 hcop
  set L := U.image Nat.minFac with hLdef
  have hLp : ∀ p ∈ L, p.Prime := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.minFac_prime (by have := h2 e he; omega)
  have hLcard : L.card = U.card := Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)
  have hsumL : ∑ p ∈ L, (p : ℚ)⁻¹ = ∑ e ∈ U, ((Nat.minFac e : ℕ) : ℚ)⁻¹ :=
    Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)
  have hle_min : ∀ e ∈ U, (e : ℚ)⁻¹ ≤ ((Nat.minFac e : ℕ) : ℚ)⁻¹ := by
    intro e he
    have hm : 0 < Nat.minFac e := Nat.minFac_pos e
    have hle : Nat.minFac e ≤ e := Nat.minFac_le (hpos e he)
    exact inv_anti₀ (by exact_mod_cast hm) (by exact_mod_cast hle)
  have hTL : ∑ e ∈ U, (e : ℚ)⁻¹ ≤ ∑ p ∈ L, (p : ℚ)⁻¹ := by
    rw [hsumL]; exact Finset.sum_le_sum hle_min
  -- the masses
  set s := ∑ e ∈ P, (e : ℚ)⁻¹ with hs
  set t := ∑ e ∈ Q, (e : ℚ)⁻¹ with ht
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun e _ => by positivity)
  have hspos : 0 < s := by
    rcases lt_or_eq_of_le hs0 with h' | h'
    · exact h'
    · rw [← h', zero_mul] at heq; norm_num at heq
  have hs1 : s ≠ 1 := by
    have hP2 : ∀ a ∈ P, 2 ≤ a := fun a ha => h2 a (Finset.mem_union_left _ ha)
    have hPc : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Nat.Coprime a b := fun a ha b hb =>
      hcop a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)
    have := Coprime.sum_inv_ne_one hP2 hPc
    simpa [one_div] using this
  have hT2 : 2 < s + t := reciprocal_sum_gt_two hspos heq hs1
  have hTU : ∑ e ∈ U, (e : ℚ)⁻¹ = s + t := Finset.sum_union hdisj
  have hL2 : (2 : ℚ) ≤ ∑ p ∈ L, (p : ℚ)⁻¹ := by linarith
  have h59 : 59 ≤ U.card := hLcard ▸ card_ge_59_of_recipSum_ge_two hLp hL2
  -- at 59 elements every element is prime
  have h60 : 60 ≤ U.card := by
    by_contra hlt
    push Not at hlt
    have hc : U.card = 59 := by omega
    have hall : ∀ e ∈ U, e.Prime := by
      intro e he
      by_contra hnp
      set l := Nat.minFac e with hl
      have hlp : l.Prime := Nat.minFac_prime (by have := h2 e he; omega)
      have hsq : l ^ 2 ≤ e := Nat.minFac_sq_le_self (hpos e he) hnp
      -- the other 58
      set L' := (U.erase e).image Nat.minFac with hL'
      have hinj' : ∀ a ∈ U.erase e, ∀ b ∈ U.erase e, Nat.minFac a = Nat.minFac b → a = b :=
        fun a ha b hb h => hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h
      have hL'p : ∀ p ∈ L', p.Prime := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact Nat.minFac_prime (by have := h2 x (Finset.mem_of_mem_erase hx); omega)
      have hL'card : L'.card = 58 := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj' a ha b hb h),
          Finset.card_erase_of_mem he, hc]
      have hlL' : l ∉ L' := by
        intro hm
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
        have := hinj x (Finset.mem_of_mem_erase hx) e he hxe
        exact (Finset.ne_of_mem_erase hx) this
      have hsplitU : ∑ x ∈ U, (x : ℚ)⁻¹ = (e : ℚ)⁻¹ + ∑ x ∈ U.erase e, (x : ℚ)⁻¹ := by
        exact (Finset.add_sum_erase U (fun x => (x : ℚ)⁻¹) he).symm
      have hrest : ∑ x ∈ U.erase e, (x : ℚ)⁻¹ ≤ ∑ p ∈ L', (p : ℚ)⁻¹ := by
        rw [Finset.sum_image (fun a ha b hb h => hinj' a ha b hb h)]
        exact Finset.sum_le_sum (fun x hx => hle_min x (Finset.mem_of_mem_erase hx))
      have hl0 : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hlp.pos
      have hel : (e : ℚ)⁻¹ ≤ ((l : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast hsq)
      have hTU2 : (2 : ℚ) < ∑ x ∈ U, (x : ℚ)⁻¹ := by rw [hTU]; exact hT2
      by_cases hsmall : l ≤ 277
      · -- the loss exceeds the slack
        have hW : ∀ p ∈ insert l L', p.Prime := by
          intro p hp; rcases Finset.mem_insert.mp hp with h' | h'
          · exact h' ▸ hlp
          · exact hL'p p h'
        have hb := recipSum_le_first_primes hW
        rw [Finset.card_insert_of_notMem hlL', hL'card, Finset.sum_insert hlL', sum_first59] at hb
        have hloss := coprime_loss (l := (l : ℚ)) (e := (e : ℚ)) (by exact_mod_cast hlp.two_le)
          (by exact_mod_cast hsq)
        have h277 := loss_at_277 (l := (l : ℚ)) (by exact_mod_cast hlp.two_le)
          (by exact_mod_cast hsmall)
        have hslack := T59_slack
        rw [one_div, one_div] at hloss
        linarith
      · -- a large least prime factor leaves at most `T₅₈ + 1/281²`
        have h281 : 281 ≤ l := prime_gt_277 hlp (by omega)
        have hb := recipSum_le_first_primes hL'p
        rw [hL'card, sum_first58] at hb
        have h281q : ((l : ℚ) ^ 2)⁻¹ ≤ ((281 : ℚ) ^ 2)⁻¹ :=
          inv_anti₀ (by norm_num) (by
            have : (281 : ℚ) ≤ (l : ℚ) := by exact_mod_cast h281
            nlinarith)
        have hslack := T58_slack
        rw [one_div] at hslack
        linarith
    have hP : ∀ p ∈ P, p.Prime := fun p hp => hall p (Finset.mem_union_left _ hp)
    have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hall q (Finset.mem_union_right _ hq)
    have := erdos307_sixty hP hQ heq
    rw [← hUdef] at this
    omega
  refine ⟨h60, ?_⟩
  -- rigidity for coprime families
  have hPpos : ∀ e ∈ P, 0 < e := fun e he => hpos e (Finset.mem_union_left _ he)
  have hQpos : ∀ e ∈ Q, 0 < e := fun e he => hpos e (Finset.mem_union_right _ he)
  have hcopP : Nat.Coprime (csum P) (dprod P) := by
    apply Nat.Coprime.prod_right
    intro a ha
    exact Coprime.coprime_numerator hPpos (fun x hx y hy =>
      hcop x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)) ha
  have hcopQ : Nat.Coprime (csum Q) (dprod Q) := by
    apply Nat.Coprime.prod_right
    intro a ha
    exact Coprime.coprime_numerator hQpos (fun x hx y hy =>
      hcop x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)) ha
  have hdP : (0 : ℚ) < (dprod P : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun e he => hPpos e he)
  have hdQ : (0 : ℚ) < (dprod Q : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun e he => hQpos e he)
  have hsP : s = (csum P : ℚ) / (dprod P : ℚ) := by
    rw [csum_eq_general hPpos, mul_div_right_comm, div_self hdP.ne', one_mul]
  have htQ : t = (csum Q : ℚ) / (dprod Q : ℚ) := by
    rw [csum_eq_general hQpos, mul_div_right_comm, div_self hdQ.ne', one_mul]
  have heq' : (csum P : ℚ) / (dprod P : ℚ) * ((csum Q : ℚ) / (dprod Q : ℚ)) = 1 := by
    rw [← hsP, ← htQ]; exact heq
  obtain ⟨hNP, -⟩ := solution_structure hcopP hcopQ (by exact_mod_cast hdP.ne')
    (by exact_mod_cast hdQ.ne') heq'
  have hR : (dprod U : ℚ) = (dprod P : ℚ) ^ 2 * s := by
    have : dprod U = dprod P * dprod Q := by
      unfold dprod; rw [Finset.prod_union hdisj]
    rw [this, hsP, hNP]; push_cast; field_simp
  -- the extremal ratio on the least prime factors
  have hc0 : (0 : ℚ) ≤ C60s := by unfold C60s N59 P59; norm_num
  have hratio := ratio_of_extremal hLp hc0 (hmono60s _ (hLcard ▸ h60))
  have hLU : (dprod L : ℚ) ≤ (dprod U : ℚ) := by
    have h1 : dprod L = ∏ e ∈ U, Nat.minFac e := by
      unfold dprod; exact Finset.prod_image (fun a ha b hb h => hinj a ha b hb h)
    have h2' : ∏ e ∈ U, Nat.minFac e ≤ dprod U :=
      Finset.prod_le_prod' (fun e he => Nat.minFac_le (hpos e he))
    rw [h1]; exact_mod_cast h2'
  have hTLpos : 0 < ∑ p ∈ L, (p : ℚ)⁻¹ := by linarith
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun e _ => by positivity)
  exact barrier_algebraic (DP := (dprod P : ℚ)) (s := s) (T := ∑ p ∈ L, (p : ℚ)⁻¹)
    (R := (dprod U : ℚ)) (B := C60s) (by linarith) hTLpos hR.symm (hratio.trans hLU)

/-- **`cor:coprime60`, as printed.** Disjoint finite sets `P, Q` of pairwise coprime integers
`≥ 2` with `(∑_P 1/e)(∑_Q 1/e) = 1` have `|P ∪ Q| ≥ 60` and `∏P, ∏Q > 3.50·10⁵⁷` (indeed
`> 3.5053·10⁵⁷`). -/
theorem coprime60_full {P Q : Finset ℕ} (h2 : ∀ e ∈ P ∪ Q, 2 ≤ e) (hdisj : Disjoint P Q)
    (hcop : ∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → Nat.Coprime a b)
    (heq : (∑ e ∈ P, (e : ℚ)⁻¹) * (∑ e ∈ Q, (e : ℚ)⁻¹) = 1) :
    60 ≤ (P ∪ Q).card ∧ (35053 * 10 ^ 53 : ℚ) < (dprod P : ℚ) ∧
      (35053 * 10 ^ 53 : ℚ) < (dprod Q : ℚ) ∧ (350 * 10 ^ 55 : ℚ) < (dprod P : ℚ) ∧
      (350 * 10 ^ 55 : ℚ) < (dprod Q : ℚ) := by
  obtain ⟨h60, hP⟩ := coprime60_side h2 hdisj hcop heq
  have hU : Q ∪ P = P ∪ Q := Finset.union_comm _ _
  obtain ⟨-, hQ⟩ := coprime60_side (P := Q) (Q := P) (hU ▸ h2) hdisj.symm (hU ▸ hcop)
    (by rw [mul_comm]; exact heq)
  have hlt : (35053 * 10 ^ 53 : ℚ) ^ 2 < C60s := by unfold C60s P59 N59; norm_num
  have hsq : ∀ d : ℚ, 0 ≤ d → C60s ≤ d ^ 2 → (35053 * 10 ^ 53 : ℚ) < d := fun d hd h => by
    by_contra hle; push Not at hle
    have : d ^ 2 ≤ (35053 * 10 ^ 53 : ℚ) ^ 2 := pow_le_pow_left₀ hd hle 2
    linarith
  have a1 := hsq _ (by positivity) hP
  have a2 := hsq _ (by positivity) hQ
  exact ⟨h60, a1, a2, by linarith, by linarith⟩

end Erdos307
