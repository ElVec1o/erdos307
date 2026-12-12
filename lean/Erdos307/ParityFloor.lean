import Erdos307.Mod8
import Erdos307.FourTable
import Erdos307.Capstone

/-!
# Parity floor for odd line members

`prop:parityfloor`. A squarefree `n = ∏S` (`dprod S`), `n' = csum S`.

* Parity (`parityfloor_even`): for odd squarefree `n` every cofactor `n/p` is odd, so
  `n' ≡ ω(n) (mod 2)` (`Mod8.parity_law`); an odd primary pseudoperfect number (`n' = n - 1`) and an
  odd Giuga number (`n' = n + 1`) have `ω(n)` even.
* Floors (`floor_of_chk`): for an odd squarefree `n` with `σ(n) ≥ 1 - 1/n`, i.e. `n ≤ n' + 1` (every
  member of a plus line `n' = n + d`, `d ≥ 0`, and of a quotient-one line `n' = n ± 1`):
  `ω ≥ 9` (`floor_odd`; the eight smallest odd primes give `0.99896… < 1`), `ω ≥ 27` if `3 ∤ n`
  (`floor_3`), `ω ≥ 66` if `3, 5 ∤ n` (`floor_35`), `ω ≥ 144` if `3, 5, 7 ∤ n` (`floor_357`), and
  `ω ≥ 16` if `5 ∤ n` (`floor_5`; the paper states it for `3 ∣ n`, `5 ∤ n`; the bound holds without
  `3 ∣ n`). Method: for `|S| = k < K` the table bound of `FourTable` (`mass_le_tabA`, with `L` the
  `(k+1)`-st allowed prime) gives `σ(n) ≤ s_k` (fixed point, upward), while `n ≥ 3^k`; the kernel
  checks `s_k + 3^{-k} < 1` for every `1 ≤ k < K` (`floorChk`, in chunks).
* With parity, for odd Giuga and primary pseudoperfect numbers: `ω ≥ 10` (`parityfloor_ten`; the
  paper combines the cited `ω ≥ 9` of Borwein et al.; here `ω ≥ 9` for odd members is proved
  directly) and `ω ≥ 28` if `3 ∤ n` (`parityfloor_28`).
* The remark on minus lines: every prime `p` has `p' = 1 = p - (p - 1)` (`prime_minus_line`).

Not formalised: the phrase "each avoided small prime multiplies the required complexity"
(interpretation).

Paper: Proposition `prop:parityfloor`.
-/

namespace Erdos307

open Finset

/-- **prop:parityfloor, parity.** If `n = ∏S` is odd squarefree and `n' = n ± 1`, then `ω(n)` is
even. (`csum S = n'`.) -/
theorem parityfloor_even {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hodd : ∀ p ∈ S, Odd p)
    (hline : csum S + 1 = dprod S ∨ csum S = dprod S + 1) : Even S.card := by
  have hpar := parity_law hS hodd
  have hd := Nat.odd_iff.mp (dprod_odd hodd)
  rw [Nat.even_iff, ← hpar]
  rcases hline with h | h <;> omega

/-! ### The floors -/

/-- The `(k+1)`-st prime below `1000` not dividing `N` (`1000` if none). -/
def nextL (N k : ℕ) : ℕ := (pl1000.filter (fun q => N % q != 0)).getD k 1000

/-- The check at one `k`. -/
def chk1 (N k : ℕ) : Bool :=
  decide (0 < nextL N k) && decide (nextL N k ≤ 1000) &&
    decide (k ≤ (tabA N (nextL N k)).length) &&
    decide (((tabA N (nextL N k)).map uD).sum * 3 ^ k + 10 ^ 12 < 10 ^ 12 * 3 ^ k)

/-- The checks for `k ∈ [a, a + n)`. -/
def floorChk (N a n : ℕ) : Bool := (List.range' a n).all (chk1 N)

lemma chk1_of_floorChk {N a n k : ℕ} (h : floorChk N a n = true) (hak : a ≤ k) (hk : k < a + n) :
    chk1 N k = true := by
  unfold floorChk at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range'_1.mpr ⟨hak, hk⟩)

lemma not_dvd_of_coprime {N : ℕ} {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime)
    (hcop : Nat.Coprime (dprod B) N) : ∀ q ∈ B, ¬ q ∣ N := by
  intro q hq hd
  have h1 : q ∣ Nat.gcd (dprod B) N := Nat.dvd_gcd (Finset.dvd_prod_of_mem _ hq) hd
  rw [Nat.Coprime.gcd_eq_one hcop] at h1
  exact (hB q hq).one_lt.ne' (Nat.dvd_one.mp h1)

/-- **The floor.** If the check holds at `k = |S|`, an odd squarefree `n = ∏S` prime to `N` with
`n ≤ n' + 1` is impossible. -/
theorem floor_contra {N : ℕ} (h2 : 2 ∣ N) {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime)
    (hcop : Nat.Coprime (dprod B) N) (hline : dprod B ≤ csum B + 1)
    (hchk : chk1 N B.card = true) : False := by
  have hN := not_dvd_of_coprime hB hcop
  unfold chk1 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hL0, hL⟩, hlen⟩, hineq⟩ := hchk
  have hup := mass_le_tabA hL0 hL hB hN hlen
  set S := ((tabA N (nextL N B.card)).map uD).sum with hS
  have h3 : ∀ q ∈ B, 3 ≤ q := by
    intro q hq
    have := (hB q hq).two_le
    have hq2 : q ≠ 2 := fun e => hN q hq (e ▸ h2)
    omega
  have hD : 3 ^ B.card ≤ dprod B := by
    unfold dprod
    exact Finset.pow_card_le_prod B (fun x => x) 3 h3
  have hDq : ((3 ^ B.card : ℕ) : ℚ) ≤ (dprod B : ℚ) := by exact_mod_cast hD
  have ht : (0 : ℚ) < ((3 ^ B.card : ℕ) : ℚ) := by positivity
  have hm : mass B * (dprod B : ℚ) = csum B := by
    have hDpos : (0 : ℚ) < dprod B := by exact_mod_cast dprod_pos hB
    unfold mass; rw [recipSum_eq B hB]; field_simp
  have hlq : (dprod B : ℚ) ≤ csum B + 1 := by exact_mod_cast hline
  have hq : (S : ℚ) * ((3 ^ B.card : ℕ) : ℚ) + 10 ^ 12 < 10 ^ 12 * ((3 ^ B.card : ℕ) : ℚ) := by
    exact_mod_cast hineq
  set s : ℚ := (S : ℚ) / 10 ^ 12 with hsdef
  set t : ℚ := ((3 ^ B.card : ℕ) : ℚ) with htdef
  set D : ℚ := (dprod B : ℚ) with hDdef
  have hst : s * t + 1 < t := by
    have e : s * t + 1 = ((S : ℚ) * t + 10 ^ 12) / 10 ^ 12 := by rw [hsdef]; ring
    rw [e, div_lt_iff₀ (by norm_num)]
    linarith
  have hms : mass B ≤ s := hup
  -- (1 - s) D ≤ 1 from D - 1 ≤ mass·D ≤ s·D, and (1 - s) t > 1 with t ≤ D
  have hD0 : 0 ≤ D := le_trans ht.le hDq
  have h1 : D - 1 ≤ s * D := by nlinarith [mul_le_mul_of_nonneg_right hms hD0]
  have h1s : 0 ≤ 1 - s := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hDq h1s]

/-- From chunked checks covering `[1, K)`: no odd squarefree `n` prime to `N` with `n ≤ n' + 1` has
fewer than `K` prime factors (and `n > 1`). -/
theorem floor_of_all {N K : ℕ} (h2 : 2 ∣ N) (hall : ∀ k, 1 ≤ k → k < K → chk1 N k = true)
    {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty)
    (hcop : Nat.Coprime (dprod B) N) (hline : dprod B ≤ csum B + 1) : K ≤ B.card := by
  by_contra hlt
  push Not at hlt
  exact floor_contra h2 hB hcop hline (hall _ (Finset.card_pos.mpr hne) hlt)

/-! ### The kernel checks -/

theorem chk_odd : floorChk 2 1 8 = true := by decide +kernel
theorem chk_3 : floorChk 6 1 26 = true := by decide +kernel
theorem chk_5 : floorChk 10 1 15 = true := by decide +kernel
theorem chk_35a : floorChk 30 1 33 = true := by decide +kernel
theorem chk_35b : floorChk 30 34 32 = true := by decide +kernel
theorem chk_357a : floorChk 210 1 36 = true := by decide +kernel
theorem chk_357b : floorChk 210 37 36 = true := by decide +kernel
theorem chk_357c : floorChk 210 73 36 = true := by decide +kernel
theorem chk_357d : floorChk 210 109 35 = true := by decide +kernel

/-! ### The floors of `prop:parityfloor` -/

variable {B : Finset ℕ}

/-- Odd: `ω ≥ 9`. -/
theorem floor_odd (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty) (hcop : Nat.Coprime (dprod B) 2)
    (hline : dprod B ≤ csum B + 1) : 9 ≤ B.card :=
  floor_of_all (by norm_num) (fun _ hk1 hkK => chk1_of_floorChk chk_odd hk1 (by omega))
    hB hne hcop hline

/-- Odd, `3 ∤ n`: `ω ≥ 27`. -/
theorem floor_3 (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty) (hcop : Nat.Coprime (dprod B) 6)
    (hline : dprod B ≤ csum B + 1) : 27 ≤ B.card :=
  floor_of_all (by norm_num) (fun _ hk1 hkK => chk1_of_floorChk chk_3 hk1 (by omega))
    hB hne hcop hline

/-- Odd, `5 ∤ n`: `ω ≥ 16`. -/
theorem floor_5 (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty) (hcop : Nat.Coprime (dprod B) 10)
    (hline : dprod B ≤ csum B + 1) : 16 ≤ B.card :=
  floor_of_all (by norm_num) (fun _ hk1 hkK => chk1_of_floorChk chk_5 hk1 (by omega))
    hB hne hcop hline

/-- Odd, `3, 5 ∤ n`: `ω ≥ 66`. -/
theorem floor_35 (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty) (hcop : Nat.Coprime (dprod B) 30)
    (hline : dprod B ≤ csum B + 1) : 66 ≤ B.card := by
  refine floor_of_all (by norm_num) (fun k hk1 hkK => ?_) hB hne hcop hline
  by_cases h : k < 34
  · exact chk1_of_floorChk chk_35a hk1 (by omega)
  · exact chk1_of_floorChk chk_35b (by omega) (by omega)

/-- Odd, `3, 5, 7 ∤ n`: `ω ≥ 144`. -/
theorem floor_357 (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty) (hcop : Nat.Coprime (dprod B) 210)
    (hline : dprod B ≤ csum B + 1) : 144 ≤ B.card := by
  refine floor_of_all (by norm_num) (fun k hk1 hkK => ?_) hB hne hcop hline
  by_cases h1 : k < 37
  · exact chk1_of_floorChk chk_357a hk1 (by omega)
  by_cases h2 : k < 73
  · exact chk1_of_floorChk chk_357b (by omega) (by omega)
  by_cases h3 : k < 109
  · exact chk1_of_floorChk chk_357c (by omega) (by omega)
  · exact chk1_of_floorChk chk_357d (by omega) (by omega)

lemma odd_of_coprime (hB : ∀ q ∈ B, q.Prime) (hcop : Nat.Coprime (dprod B) 2) :
    ∀ p ∈ B, Odd p := by
  intro p hp
  refine (hB p hp).odd_of_ne_two (fun e => not_dvd_of_coprime hB hcop p hp ?_)
  rw [e]

/-- **Odd Giuga and primary pseudoperfect numbers: `ω ≥ 10`.** -/
theorem parityfloor_ten (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty)
    (hcop : Nat.Coprime (dprod B) 2) (hline : csum B + 1 = dprod B ∨ csum B = dprod B + 1) :
    10 ≤ B.card := by
  have h9 := floor_odd hB hne hcop (by rcases hline with h | h <;> omega)
  obtain ⟨m, hm⟩ := parityfloor_even hB (odd_of_coprime hB hcop) hline
  omega

/-- **Odd Giuga and primary pseudoperfect numbers with `3 ∤ n`: `ω ≥ 28`.** -/
theorem parityfloor_28 (hB : ∀ q ∈ B, q.Prime) (hne : B.Nonempty)
    (hcop : Nat.Coprime (dprod B) 6) (hline : csum B + 1 = dprod B ∨ csum B = dprod B + 1) :
    28 ≤ B.card := by
  have h27 := floor_3 hB hne hcop (by rcases hline with h | h <;> omega)
  have hcop2 : Nat.Coprime (dprod B) 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop
  obtain ⟨m, hm⟩ := parityfloor_even hB (odd_of_coprime hB hcop2) hline
  omega

/-- The remark on minus lines: every prime `p` satisfies `p' = p - (p - 1)`. -/
theorem prime_minus_line {p : ℕ} (hp : p.Prime) : csum {p} + (p - 1) = dprod {p} := by
  have h1 : csum ({p} : Finset ℕ) = 1 := by simp [csum, dprod, Nat.div_self hp.pos]
  have h2 : dprod ({p} : Finset ℕ) = p := by simp [dprod]
  rw [h1, h2]; have := hp.two_le; omega

end Erdos307
