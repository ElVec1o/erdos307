import Erdos307.L61Nec
import Erdos307.Capstone
import Erdos307.Mod8
import Erdos307.Sixty

/-!
# Gap stratification: \#307 as adjacency of opposite-sign lines

`prop:gap`, the parts that are statements about two-cycles (all proved here):

* `sol_of_csum`: the converse of `Sol.structure`: prime sets with `∏P' = ∏Q`, `∏Q' = ∏P` (i.e.
  `csum P = dprod Q`, `csum Q = dprod P`) form a solution of `σ(P)σ(Q) = 1`.
* `gap_lines`: for a solution with `a = ∏P > b = ∏Q` and `d = a − b`, the smaller member lies on
  `n' = n + d` and the larger on `n' = n − d`, and `gcd(d, ab) = 1` (`gap_coprime`, over `ℤ`).
* `gap_converse`: conversely, prime sets `X`, `Y` (disjoint) with `∏Y = ∏X + d`,
  `(∏X)' = ∏X + d` and `(∏Y)' = ∏X` are a solution: "#307 holds iff for some `d ≥ 1` the lines
  `n' = n + d` and `n' = n − d` carry members exactly `d` apart" (`gap_iff`).
* `gap_parity_mixed`, `gap_parity_odd`: mixed parity forces `d` odd, both odd forces `d` even
  (both even is excluded by coprimality); a `d = 1` pair has exactly one odd member
  (`gap_one_odd_member`), which lies on `n' = n + 1` or on `n' = n − 1`.
* `gap_cross`: the Leibniz identity of the parenthetical remark: for disjoint `M` on `n' = n − α`
  and `N` on `n' = n + β`, `(MN)' − 2MN = βM − αN`.

Not formalised (cited or data): the identification of the lines with the quotient-one
`μ`-Sondow numbers and with Giuga / primary pseudoperfect numbers (literature definitions;
the file states "odd member of `n' = n ± 1`"); the `10^2519` bound for the both-odd case and the
`ω ≥ 9` for odd Giuga numbers (cited; but see `prop:parityfloor` for `ω ≥ 10`); the tabulation to
`2·10⁶` for `d ≤ 50`. So `prop:gap` is formalised in its algebraic statements only.

Paper: Proposition `prop:gap`.
-/

namespace Erdos307
open Finset

/-- Converse of `Sol.structure`. -/
theorem sol_of_csum {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h1 : csum P = dprod Q) (h2 : csum Q = dprod P) : Sol P Q := by
  refine ⟨hP, hQ, ?_⟩
  rw [recipSum_eq _ hP, recipSum_eq _ hQ, h1, h2]
  have a : (0 : ℚ) < dprod P := by exact_mod_cast dprod_pos hP
  have b : (0 : ℚ) < dprod Q := by exact_mod_cast dprod_pos hQ
  field_simp

/-- Disjoint prime sets have coprime products. -/
theorem dprod_coprime {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hd : Disjoint P Q) : Nat.Coprime (dprod P) (dprod Q) := by
  unfold dprod
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun h => Finset.disjoint_left.mp hd hp (h ▸ hq)
  exact (Nat.coprime_primes (hP p hp) (hQ q hq)).mpr hne

/-- `gcd(a, b) = 1` gives `gcd(a − b, ab) = 1`. -/
theorem gap_coprime {a b : ℤ} (h : IsCoprime a b) : IsCoprime (a - b) (a * b) := by
  obtain ⟨u, v, huv⟩ := h
  refine IsCoprime.mul_right ⟨-v, u + v, ?_⟩ ⟨u, u + v, ?_⟩
  · linear_combination huv
  · linear_combination huv

/-- **`prop:gap`, the lines.** A solution with `a = ∏P > b = ∏Q`, `d = a − b`: `b' = b + d`,
`a' = a − d`, and `gcd(d, ab) = 1`. -/
theorem gap_lines {P Q : Finset ℕ} (h : Sol P Q) :
    ((csum Q : ℤ) = dprod Q + ((dprod P : ℤ) - dprod Q)) ∧
      ((csum P : ℤ) = dprod P - ((dprod P : ℤ) - dprod Q)) ∧
      IsCoprime ((dprod P : ℤ) - dprod Q) ((dprod P : ℤ) * dprod Q) := by
  obtain ⟨hd, h1, h2⟩ := h.structure
  have hc := dprod_coprime h.1 h.2.1 hd
  refine ⟨by rw [h2]; ring, by rw [h1]; ring, gap_coprime ?_⟩
  exact Nat.isCoprime_iff_coprime.mpr hc

/-- **`prop:gap`, the converse.** `x = ∏X` on `n' = n + d` and `x + d = ∏Y` with `(x + d)' = x`
give a two-cycle. -/
theorem gap_converse {X Y : Finset ℕ} (hX : ∀ p ∈ X, p.Prime) (hY : ∀ q ∈ Y, q.Prime) {d : ℕ}
    (hy : dprod Y = dprod X + d) (hx' : csum X = dprod X + d) (hy' : csum Y = dprod X) :
    Sol X Y := sol_of_csum hX hY (by omega) hy'

/-- **`prop:gap`, the equivalence.** There is a solution iff for some `d ≥ 1` there are prime sets
`X`, `Y` with `∏X` on `n' = n + d`, `∏Y` on `n' = n − d`, and `∏Y − ∏X = d`. -/
theorem gap_iff :
    (∃ P Q : Finset ℕ, Sol P Q ∧ dprod Q < dprod P) ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ X Y : Finset ℕ, (∀ p ∈ X, p.Prime) ∧ (∀ q ∈ Y, q.Prime) ∧
        csum X = dprod X + d ∧ csum Y + d = dprod Y ∧ dprod Y = dprod X + d := by
  constructor
  · rintro ⟨P, Q, h, hlt⟩
    obtain ⟨-, h1, h2⟩ := h.structure
    refine ⟨dprod P - dprod Q, by omega, Q, P, h.2.1, h.1, by omega, by omega, by omega⟩
  · rintro ⟨d, hd, X, Y, hX, hY, h1, h2, h3⟩
    exact ⟨Y, X, sol_of_csum hY hX (by omega) (by omega), by omega⟩

/-- **`prop:gap`, mixed parity ⇒ `d` odd.** -/
theorem gap_parity_mixed {a b : ℤ} (ha : Even a) (hb : Odd b) : Odd (a - b) := ha.sub_odd hb

/-- **`prop:gap`, both odd ⇒ `d` even.** -/
theorem gap_parity_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) : Even (a - b) := ha.sub_odd hb

/-- **`prop:gap`, `d = 1`.** Of two consecutive integers exactly one is odd. -/
theorem gap_one_odd_member (b : ℕ) : (Odd b ∧ ¬ Odd (b + 1)) ∨ (¬ Odd b ∧ Odd (b + 1)) := by
  rcases Nat.even_or_odd b with h | h
  · exact Or.inr ⟨Nat.not_odd_iff_even.mpr h, h.add_one⟩
  · exact Or.inl ⟨h, Nat.not_odd_iff_even.mpr h.add_one⟩

/-- **`prop:gap`, the parenthetical Leibniz identity.** `M` on `n' = n − α`, `N` on `n' = n + β`,
coprime (disjoint supports): `(MN)' − 2MN = βM − αN`. -/
theorem gap_cross {M N : Finset ℕ} (hd : Disjoint M N) {α β : ℤ}
    (hM : (csum M : ℤ) = dprod M - α) (hN : (csum N : ℤ) = dprod N + β) :
    (csum (M ∪ N) : ℤ) - 2 * (dprod (M ∪ N) : ℤ) = β * dprod M - α * dprod N := by
  have hc := csum_union_eq hd
  have hp : dprod (M ∪ N) = dprod M * dprod N := by
    unfold dprod; rw [Finset.prod_union hd]
  rw [hc, hp]; push_cast; rw [hM, hN]; ring

end Erdos307
