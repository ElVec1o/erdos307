import Erdos307.L61Nec

/-!
# Level 61 by forced completion: the core lemmas

Setting of `sec:level61cores`: a solution `(P, Q)` (so `a = ∏P`, `b = ∏Q`), a prime `q ∈ P`,
the core `D = P ∖ {q}` with `d = ∏D`, `d' = csum D`, `t = d/d'`, and `e = b = ∏Q`. The paper takes
`q` the largest prime of `U` and `|U| = 61`; only `coreforced` uses either.

* `coreid` (`lem:coreid`): `e = d + q d'`; no prime of `e` divides `d` or `d'`;
  `σ(e) = t - d²/(d' e)`, so `σ(e) < t`; and `ω(e) + ω(d) = 60` at `|U| = 61`.
* `coreforced` (`lem:coreforced`): at `|U| = 61` with `q = max U`, every prime `ℓ ≤ 73` not
  dividing `d` divides `e`, and not `d'`.
* `coremass` (`lem:coremass`): with `A_0 < A_1 < …` the primes dividing neither `d` nor `d'`
  (`Nat.nth (corePred d d')`, indexed from `0`), `S_m = ∑_{i<m} 1/A_i`, `E_m = ∏_{i<m} A_i`,
  `k = ω(e)`: `S_k ≥ t - d²/(d' E_k)`.
* `corelarge` (`lem:corelarge`): if `S_{k-2} + 2/C < t - d²/(d' E_k)`, at most one prime of `e`
  is `≥ C`. (The paper also assumes `C ≥ A_{k-2}`; the proof does not need it.)
* `coreforcedr` (`lem:coreforcedr`): for `r ∈ Q`, `R = e/r`, `Δ = dR - d'R'`:
  `rΔ = d'R + d²`, `qΔ = R² + dR'`, `t - σ(R) = (1 + d²/(d'R))/r`, so `σ(R) < t`; and if
  `d²/(d'R) < 1/m` with `m < r`, then `t - σ(R) < 1/m`.

The extremality used by `coremass` is `recipSum_le_first_primes` for an arbitrary infinite set of
positive integers in place of the primes (`recip_le_first_pred`, `prod_first_pred_le`).

Paper: Lemmas `lem:coreid`, `lem:coreforced`, `lem:coremass`, `lem:corelarge`, `lem:coreforcedr`.
-/

namespace Erdos307

open Finset

/-! ### Extremality for an arbitrary infinite predicate -/

lemma nth_pred_le_orderEmb {p : ℕ → Prop} [DecidablePred p] (hinf : (setOf p).Infinite)
    {U : Finset ℕ} (hU : ∀ x ∈ U, p x) (i : Fin U.card) :
    Nat.nth p (i : ℕ) ≤ U.orderEmbOfFin rfl i := by
  set e := U.orderEmbOfFin rfl with he
  have hpe : p (e i) := hU _ (Finset.orderEmbOfFin_mem U rfl i)
  have hsub : (Finset.Iio i).image e ⊆ (Finset.range (e i)).filter p := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_Iio] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨e.strictMono hj, hU _ (Finset.orderEmbOfFin_mem U rfl j)⟩
  have hcard : (i : ℕ) ≤ Nat.count p (e i) := by
    have h1 : ((Finset.Iio i).image e).card = (i : ℕ) := by
      rw [Finset.card_image_of_injective _ e.injective]
      simp [Fin.card_Iio]
    rw [Nat.count_eq_card_filter_range]
    calc (i : ℕ) = ((Finset.Iio i).image e).card := h1.symm
      _ ≤ ((Finset.range (e i)).filter p).card := Finset.card_le_card hsub
  calc Nat.nth p (i : ℕ) ≤ Nat.nth p (Nat.count p (e i)) := Nat.nth_monotone hinf hcard
    _ = e i := Nat.nth_count hpe

lemma recip_le_first_pred {p : ℕ → Prop} [DecidablePred p] (hinf : (setOf p).Infinite)
    (hpos : ∀ x, p x → 0 < x) {U : Finset ℕ} (hU : ∀ x ∈ U, p x) :
    ∑ x ∈ U, (x : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range U.card, ((Nat.nth p i : ℚ))⁻¹ := by
  rw [orderEmb_sum (U := U) (fun x => ((x : ℚ))⁻¹),
      ← Fin.sum_univ_eq_sum_range (fun i => ((Nat.nth p i : ℚ))⁻¹) U.card]
  apply Finset.sum_le_sum
  intro i _
  have hle : (Nat.nth p (i : ℕ) : ℚ) ≤ (U.orderEmbOfFin rfl i : ℚ) := by
    exact_mod_cast nth_pred_le_orderEmb hinf hU i
  have h0 : (0 : ℚ) < (Nat.nth p (i : ℕ) : ℚ) := by
    exact_mod_cast hpos _ (Nat.nth_mem_of_infinite hinf _)
  exact inv_anti₀ h0 hle

lemma prod_first_pred_le {p : ℕ → Prop} [DecidablePred p] (hinf : (setOf p).Infinite)
    {U : Finset ℕ} (hU : ∀ x ∈ U, p x) :
    ∏ i ∈ Finset.range U.card, Nat.nth p i ≤ ∏ x ∈ U, x := by
  rw [orderEmb_prod (U := U) (fun x => x),
      ← Fin.prod_univ_eq_prod_range (fun i => Nat.nth p i) U.card]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => nth_pred_le_orderEmb hinf hU i)

/-! ### The setting -/

/-- Primes dividing neither `d` nor `d'`. -/
def corePred (d d' : ℕ) (x : ℕ) : Prop := x.Prime ∧ ¬ x ∣ d ∧ ¬ x ∣ d'

instance (d d' : ℕ) : DecidablePred (corePred d d') := fun x => by
  unfold corePred; infer_instance

lemma corePred_infinite {d d' : ℕ} (hd : d ≠ 0) (hd' : d' ≠ 0) :
    (setOf (corePred d d')).Infinite := by
  have hfin : ({x | x ∣ d * d'} : Set ℕ).Finite :=
    (Set.finite_Iic (d * d')).subset (fun x hx =>
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hd hd')) hx)
  refine (Nat.infinite_setOf_prime.diff hfin).mono ?_
  rintro x ⟨hp, hn⟩
  exact ⟨hp, fun h => hn (Dvd.dvd.mul_right h _), fun h => hn (Dvd.dvd.mul_left h _)⟩

lemma union_erase_singleton {P : Finset ℕ} {q : ℕ} (hq : q ∈ P) : P.erase q ∪ {q} = P := by
  ext x
  by_cases hx : x = q
  · subst hx; simp [hq]
  · simp [hx]

lemma dprod_eq_one_empty {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h1 : dprod S = 1) : S = ∅ := by
  refine Finset.eq_empty_of_forall_notMem (fun p hp => ?_)
  have hd : p ∣ dprod S := Finset.dvd_prod_of_mem _ hp
  rw [h1] at hd
  exact (hS p hp).one_lt.ne' (Nat.dvd_one.mp hd)

section Core

variable {P Q : Finset ℕ} {q : ℕ}

/-- `e = d + q d'`. -/
lemma core_e (hs : Sol P Q) (hqP : q ∈ P) :
    dprod Q = q * csum (P.erase q) + dprod (P.erase q) := by
  obtain ⟨-, h1, -⟩ := hs.structure
  rw [← h1, ← csum_insert_prime (Finset.notMem_erase q P) (hs.1 q hqP).pos,
    union_erase_singleton hqP]

/-- The core is not empty (`d > 1`). -/
lemma core_nonempty (hs : Sol P Q) (hqP : q ∈ P) : (P.erase q).Nonempty := by
  rcases (P.erase q).eq_empty_or_nonempty with he | hne
  · exfalso
    have he' := core_e hs hqP
    rw [he] at he'
    have hQ1 : dprod Q = 1 := by simpa [csum, dprod] using he'
    have hQ0 := dprod_eq_one_empty hs.2.1 hQ1
    have heq := hs.2.2
    rw [hQ0] at heq
    simp at heq
  · exact hne

lemma core_csum_pos (hs : Sol P Q) (hqP : q ∈ P) : 0 < csum (P.erase q) := by
  obtain ⟨p, hp⟩ := core_nonempty hs hqP
  have hPe : ∀ x ∈ P.erase q, x.Prime := fun x hx => hs.1 x (Finset.mem_of_mem_erase hx)
  unfold csum
  refine Finset.sum_pos' (fun x _ => Nat.zero_le _) ⟨p, hp, ?_⟩
  rw [dprod_div _ hp (hPe p hp).pos]
  exact Finset.prod_pos (fun x hx => (hPe x (Finset.mem_of_mem_erase hx)).pos)

/-- **`lem:coreid`**, divisibility: no prime of `e` divides `d` or `d'`. -/
theorem coreid_coprime (hs : Sol P Q) (hqP : q ∈ P) :
    ∀ ℓ ∈ Q, ¬ ℓ ∣ dprod (P.erase q) ∧ ¬ ℓ ∣ csum (P.erase q) := by
  obtain ⟨hdisj, -, -⟩ := hs.structure
  have hPe : ∀ x ∈ P.erase q, x.Prime := fun x hx => hs.1 x (Finset.mem_of_mem_erase hx)
  intro ℓ hℓ
  have hℓp := hs.2.1 ℓ hℓ
  have hnd : ¬ ℓ ∣ dprod (P.erase q) := not_dvd_dprod hPe hℓp
    (fun hm => Finset.disjoint_right.mp hdisj hℓ (Finset.mem_of_mem_erase hm))
  refine ⟨hnd, fun hd' => hnd ?_⟩
  have he : ℓ ∣ dprod Q := Finset.dvd_prod_of_mem _ hℓ
  rw [core_e hs hqP] at he
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left hd' q)).mp he

/-- **`lem:coreid`**, the identity `σ(e) = t - d²/(d' e)`. -/
theorem coreid_sigma (hs : Sol P Q) (hqP : q ∈ P) :
    mass Q = (dprod (P.erase q) : ℚ) / csum (P.erase q) -
      (dprod (P.erase q) : ℚ) ^ 2 / (csum (P.erase q) * dprod Q) := by
  obtain ⟨-, -, h2⟩ := hs.structure
  have he := core_e hs hqP
  have hd' : (0 : ℚ) < csum (P.erase q) := by exact_mod_cast core_csum_pos hs hqP
  have hePos : (0 : ℚ) < dprod Q := by exact_mod_cast dprod_pos hs.2.1
  have hPd : dprod P = q * dprod (P.erase q) := by
    unfold dprod; exact (Finset.mul_prod_erase P (fun x => x) hqP).symm
  unfold mass
  rw [recipSum_eq Q hs.2.1, h2, hPd]
  have he' : (dprod Q : ℚ) = q * csum (P.erase q) + dprod (P.erase q) := by exact_mod_cast he
  push_cast
  field_simp
  rw [he']
  ring

/-- **`lem:coreid`**, the inequality `σ(e) < t`. -/
theorem coreid_lt (hs : Sol P Q) (hqP : q ∈ P) :
    mass Q < (dprod (P.erase q) : ℚ) / csum (P.erase q) := by
  rw [coreid_sigma hs hqP]
  have hd' : (0 : ℚ) < csum (P.erase q) := by exact_mod_cast core_csum_pos hs hqP
  have hePos : (0 : ℚ) < dprod Q := by exact_mod_cast dprod_pos hs.2.1
  have hd : (0 : ℚ) < dprod (P.erase q) := by
    exact_mod_cast dprod_pos (fun x hx => hs.1 x (Finset.mem_of_mem_erase hx))
  have : (0 : ℚ) < (dprod (P.erase q) : ℚ) ^ 2 / (csum (P.erase q) * dprod Q) := by positivity
  linarith

/-- **`lem:coreid`**, the count `ω(e) + ω(d) = 60` at `|U| = 61`. -/
theorem coreid_card (hs : Sol P Q) (hqP : q ∈ P) (hc : (P ∪ Q).card = 61) :
    Q.card + (P.erase q).card = 60 := by
  obtain ⟨hdisj, -, -⟩ := hs.structure
  rw [Finset.card_union_of_disjoint hdisj] at hc
  rw [Finset.card_erase_of_mem hqP]
  have : 1 ≤ P.card := Finset.card_pos.mpr ⟨q, hqP⟩
  omega

/-- **`lem:coreforced`.** -/
theorem coreforced (hs : Sol P Q) (hqP : q ∈ P) (hc : (P ∪ Q).card = 61)
    (hqmax : ∀ x ∈ P ∪ Q, x ≤ q) {ℓ : ℕ} (hℓ : ℓ.Prime) (h73 : ℓ ≤ 73)
    (hnd : ¬ ℓ ∣ dprod (P.erase q)) :
    ℓ ∈ Q ∧ ¬ ℓ ∣ csum (P.erase q) := by
  have hU := l61nec_P hs hc hℓ h73
  have hℓq : ℓ ≠ q := by
    rintro rfl
    have hsub : P ∪ Q ⊆ (Finset.range 74).filter Nat.Prime := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := hqmax x hx; omega, hs.primes x hx⟩
    have h21 : ((Finset.range 74).filter Nat.Prime).card = 21 := by decide
    have := Finset.card_le_card hsub
    omega
  have hℓQ : ℓ ∈ Q := by
    rcases Finset.mem_union.mp hU with hP | hQ
    · exact absurd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hℓq, hP⟩)) hnd
    · exact hQ
  exact ⟨hℓQ, (coreid_coprime hs hqP ℓ hℓQ).2⟩

/-- `A_i`, `S_m`, `E_m` of the paper (indexed from `0`). -/
noncomputable def coreS (d d' m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range m, ((Nat.nth (corePred d d') i : ℚ))⁻¹

noncomputable def coreE (d d' m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth (corePred d d') i

lemma core_inf (hs : Sol P Q) (hqP : q ∈ P) :
    (setOf (corePred (dprod (P.erase q)) (csum (P.erase q)))).Infinite :=
  corePred_infinite (dprod_pos (fun x hx => hs.1 x (Finset.mem_of_mem_erase hx))).ne'
    (core_csum_pos hs hqP).ne'

lemma core_pred_Q (hs : Sol P Q) (hqP : q ∈ P) :
    ∀ x ∈ Q, corePred (dprod (P.erase q)) (csum (P.erase q)) x := fun x hx =>
  ⟨hs.2.1 x hx, (coreid_coprime hs hqP x hx).1, (coreid_coprime hs hqP x hx).2⟩

/-- `t_k ≤ σ(e)`, the lower half of `lem:coremass`. -/
lemma core_tk_le (hs : Sol P Q) (hqP : q ∈ P) :
    (dprod (P.erase q) : ℚ) / csum (P.erase q) -
      (dprod (P.erase q) : ℚ) ^ 2 /
        (csum (P.erase q) * coreE (dprod (P.erase q)) (csum (P.erase q)) Q.card) ≤ mass Q := by
  rw [coreid_sigma hs hqP]
  have hE := prod_first_pred_le (core_inf hs hqP) (core_pred_Q hs hqP)
  have hEpos : 0 < coreE (dprod (P.erase q)) (csum (P.erase q)) Q.card := by
    unfold coreE
    exact Finset.prod_pos (fun i _ =>
      (Nat.nth_mem_of_infinite (core_inf hs hqP) i).1.pos)
  have hd' : (0 : ℚ) < csum (P.erase q) := by exact_mod_cast core_csum_pos hs hqP
  have hle : (coreE (dprod (P.erase q)) (csum (P.erase q)) Q.card : ℚ) ≤ dprod Q := by
    exact_mod_cast hE
  have hEq : (0 : ℚ) < coreE (dprod (P.erase q)) (csum (P.erase q)) Q.card := by
    exact_mod_cast hEpos
  have hnum : (0 : ℚ) ≤ (dprod (P.erase q) : ℚ) ^ 2 := by positivity
  have := div_le_div_of_nonneg_left hnum (by positivity)
    (mul_le_mul_of_nonneg_left hle hd'.le)
  linarith

/-- **`lem:coremass`.** `S_k ≥ t_k` with `k = ω(e)`. -/
theorem coremass (hs : Sol P Q) (hqP : q ∈ P) :
    (dprod (P.erase q) : ℚ) / csum (P.erase q) -
      (dprod (P.erase q) : ℚ) ^ 2 /
        (csum (P.erase q) * coreE (dprod (P.erase q)) (csum (P.erase q)) Q.card) ≤
      coreS (dprod (P.erase q)) (csum (P.erase q)) Q.card := by
  have h1 := core_tk_le hs hqP
  have h2 := recip_le_first_pred (core_inf hs hqP) (fun x hx => hx.1.pos) (core_pred_Q hs hqP)
  unfold mass at h1
  unfold coreS
  linarith

/-- **`lem:corelarge`.** If `S_{k-2} + 2/C < t_k`, at most one prime of `e` is `≥ C`. -/
theorem corelarge (hs : Sol P Q) (hqP : q ∈ P) {C : ℚ} (hC : 0 < C)
    (hgap : coreS (dprod (P.erase q)) (csum (P.erase q)) (Q.card - 2) + 2 / C <
      (dprod (P.erase q) : ℚ) / csum (P.erase q) -
        (dprod (P.erase q) : ℚ) ^ 2 /
          (csum (P.erase q) * coreE (dprod (P.erase q)) (csum (P.erase q)) Q.card))
    {c₁ c₂ : ℕ} (h₁ : c₁ ∈ Q) (h₂ : c₂ ∈ Q) (hne : c₁ ≠ c₂) (hC₁ : C ≤ c₁) (hC₂ : C ≤ c₂) :
    False := by
  have h1 := core_tk_le hs hqP
  set R := (Q.erase c₁).erase c₂ with hR
  have hc₂ : c₂ ∈ Q.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
  have hsplit : mass Q = mass R + (c₁ : ℚ)⁻¹ + (c₂ : ℚ)⁻¹ := by
    rw [hR, mass_erase hc₂, mass_erase h₁]; ring
  have hRcard : R.card = Q.card - 2 := by
    rw [hR, Finset.card_erase_of_mem hc₂, Finset.card_erase_of_mem h₁]; omega
  have hRp : ∀ x ∈ R, corePred (dprod (P.erase q)) (csum (P.erase q)) x := fun x hx =>
    core_pred_Q hs hqP x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have hRS := recip_le_first_pred (core_inf hs hqP) (fun x hx => hx.1.pos) hRp
  rw [hRcard] at hRS
  have i₁ : (c₁ : ℚ)⁻¹ ≤ C⁻¹ := inv_anti₀ hC hC₁
  have i₂ : (c₂ : ℚ)⁻¹ ≤ C⁻¹ := inv_anti₀ hC hC₂
  have h2C : 2 / C = C⁻¹ + C⁻¹ := by ring
  unfold mass at hsplit h1
  unfold coreS at hgap
  linarith

end Core

/-! ### `lem:coreforcedr` -/

/-- The two identities, from `q d = R' r + R` (`b' = a`) and `R r = d + q d'` (`a' = b`). -/
theorem coreforcedr_identities {d d' R R' r q : ℚ} (e1 : q * d = R' * r + R)
    (e2 : R * r = d + q * d') :
    r * (d * R - d' * R') = d' * R + d ^ 2 ∧ q * (d * R - d' * R') = R ^ 2 + d * R' := by
  constructor
  · linear_combination d * e2 + d' * e1
  · linear_combination R * e1 + R' * e2

/-- `t - σ(R) = (1 + d²/(d'R))/r`, hence `σ(R) < t`; and `t - σ(R) < 1/m` if `d²/(d'R) < 1/m`
and `m < r`. -/
theorem coreforcedr_sigma {d d' R R' r q : ℚ} (e1 : q * d = R' * r + R)
    (e2 : R * r = d + q * d') (hd' : 0 < d') (hR : 0 < R) (hr : 0 < r) :
    d / d' - R' / R = (1 + d ^ 2 / (d' * R)) / r ∧ R' / R < d / d' := by
  have h1 := (coreforcedr_identities e1 e2).1
  have key : d / d' - R' / R = (1 + d ^ 2 / (d' * R)) / r := by
    field_simp
    linear_combination h1
  refine ⟨key, ?_⟩
  have : 0 < (1 + d ^ 2 / (d' * R)) / r := by positivity
  linarith

theorem coreforcedr_window {d d' R r : ℚ} {m : ℕ} (hm : 0 < m)
    (hmr : (m : ℚ) + 1 ≤ r) (hsmall : d ^ 2 / (d' * R) < 1 / m) :
    (1 + d ^ 2 / (d' * R)) / r < 1 / m := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hr : 0 < r := by linarith
  rw [div_lt_div_iff₀ hr hmQ]
  rw [lt_div_iff₀ hmQ] at hsmall
  nlinarith

/-- **`lem:coreforcedr`** in the setting: `r ∈ Q`, `R = ∏(Q ∖ {r})`, `R' = csum (Q ∖ {r})`. -/
theorem coreforcedr {P Q : Finset ℕ} {q r : ℕ} (hs : Sol P Q) (hqP : q ∈ P) (hrQ : r ∈ Q) :
    let d : ℚ := dprod (P.erase q)
    let d' : ℚ := csum (P.erase q)
    let R : ℚ := dprod (Q.erase r)
    let R' : ℚ := csum (Q.erase r)
    (r : ℚ) * (d * R - d' * R') = d' * R + d ^ 2 ∧ (q : ℚ) * (d * R - d' * R') = R ^ 2 + d * R' ∧
      d / d' - R' / R = (1 + d ^ 2 / (d' * R)) / r ∧ mass (Q.erase r) < d / d' := by
  intro d d' R R'
  obtain ⟨-, -, h2⟩ := hs.structure
  have hrp := hs.2.1 r hrQ
  have hQe : ∀ x ∈ Q.erase r, x.Prime := fun x hx => hs.2.1 x (Finset.mem_of_mem_erase hx)
  have hPd : dprod P = q * dprod (P.erase q) := by
    unfold dprod; exact (Finset.mul_prod_erase P (fun x => x) hqP).symm
  have hQd : dprod Q = dprod (Q.erase r) * r := by
    rw [← dprod_insert_prime (Finset.notMem_erase r Q), union_erase_singleton hrQ]
  have hQc : csum Q = r * csum (Q.erase r) + dprod (Q.erase r) := by
    rw [← csum_insert_prime (Finset.notMem_erase r Q) hrp.pos, union_erase_singleton hrQ]
  have he := core_e hs hqP
  -- `q d = R' r + R` and `R r = d + q d'`
  have e1 : (q : ℚ) * d = R' * r + R := by
    have : (csum Q : ℚ) = dprod P := by exact_mod_cast h2
    rw [hQc, hPd] at this; push_cast at this
    simp only [d, R, R']; linarith
  have e2 : R * r = d + (q : ℚ) * d' := by
    have : (dprod Q : ℚ) = q * csum (P.erase q) + dprod (P.erase q) := by exact_mod_cast he
    rw [hQd] at this; push_cast at this
    simp only [d, d', R]; linarith
  have hd' : (0 : ℚ) < d' := by simp only [d']; exact_mod_cast core_csum_pos hs hqP
  have hR : (0 : ℚ) < R := by simp only [R]; exact_mod_cast dprod_pos hQe
  have hr : (0 : ℚ) < r := by exact_mod_cast hrp.pos
  obtain ⟨i1, i2⟩ := coreforcedr_identities e1 e2
  obtain ⟨s1, s2⟩ := coreforcedr_sigma e1 e2 hd' hR hr
  refine ⟨i1, i2, s1, ?_⟩
  unfold mass
  rw [recipSum_eq _ hQe]
  exact s2

end Erdos307
