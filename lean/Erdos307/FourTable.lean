import Erdos307.GiantTable

/-!
# The table behind `prop:four`

For an exclusion modulus `N` and a rational `s = sn/sd > 0`, the Boolean `chk N sn sd` certifies
that **no** set `B` of at most `60` primes, none dividing `N`, has
`σ(B) > 1/(s + 10⁻¹²)` (`chk_contra`). It takes `L` = the `61`-st prime below `1000` not dividing
`N` (`findL`), the list `A` of the allowed primes below `L` (`tabA`, `60` of them), and checks
`∑_{q ∈ A} ⌈10¹²/q⌉ · (sn·10¹² + sd) < 10²⁴ · sd` in `Nat`. The bound behind it is the table
device `σ(B) ≤ ∑_{q ∈ A} (1/q - 1/L) + |B|/L` (`mass_le_tabA`).

The kernel runs `chk` on the `6,728` pairs `(p, r)`, `3 ≤ p ≤ 60`, `p < r ≤ 3000` primes, with
`N = 2pr·d'`, `s = σ(2pr) = d'/(2pr)`, `d' = pr + 2p + 2r` (`pairs_3`, …, `pairs_59`, one theorem
per `p`), on the `16` tails `r > 3000` (`N = 2p`, `s = 1/2 + 1/p + 1/3001`), and on `p > 60`
(`N = 2`, `s = 1/2 + 2/61`). GP (`code/four_primes.gp` logic, rerun with this fixed-point
bound): smallest margin `1/(s+δ) - bound` over the pairs `3.3·10⁻³`, largest `L` `337`.

Paper: Proposition `prop:four` (the table; the proposition is in `Four.lean`).
-/

namespace Erdos307

open Finset

/-- The primes below `1000`. -/
def pl1000 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- The primes up to `3000`. -/
def pl3000 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999]

theorem pl1000_eq : (List.range 1000).filter candB = pl1000 := by decide +kernel

theorem pl3000_eq : (List.range 3001).filter candB = pl3000 := by decide +kernel

theorem pl1000_nodup : pl1000.Nodup := by
  rw [← pl1000_eq]; exact List.nodup_range.filter _

theorem mem_pl1000 {q : ℕ} (hq : q.Prime) (h : q < 1000) : q ∈ pl1000 := by
  rw [← pl1000_eq, List.mem_filter, List.mem_range]; exact ⟨h, candB_of_prime hq⟩

theorem two_le_of_mem_pl1000 {q : ℕ} (h : q ∈ pl1000) : 2 ≤ q := by
  rw [← pl1000_eq, List.mem_filter] at h; exact candB_two_le h.2

theorem mem_pl3000 {q : ℕ} (hq : q.Prime) (h : q ≤ 3000) : q ∈ pl3000 := by
  rw [← pl3000_eq, List.mem_filter, List.mem_range]; exact ⟨by omega, candB_of_prime hq⟩

/-- The `61`-st element of the list not dividing `N` (`1000` if there is none). -/
def findL (N : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1000
  | q :: t, c => if N % q != 0 then (if c = 60 then q else findL N t (c + 1)) else findL N t c

/-- The allowed primes below `L`. -/
def tabA (N L : ℕ) : List ℕ := pl1000.filter (fun q => decide (q < L) && N % q != 0)

def chkL (N sn sd L : ℕ) : Bool :=
  decide (0 < L) && decide (L ≤ 1000) && decide (60 ≤ (tabA N L).length) &&
    decide (((tabA N L).map uD).sum * (sn * 10 ^ 12 + sd) < 10 ^ 24 * sd)

def chk (N sn sd : ℕ) : Bool := chkL N sn sd (findL N pl1000 0)

/-- **The table bound.** A set `B` of primes not dividing `N`, with `|B| ≤ |tabA N L|`, has
`σ(B) ≤ ∑_{q ∈ tabA N L} ⌈10¹²/q⌉ / 10¹²`. -/
theorem mass_le_tabA {B : Finset ℕ} {N L : ℕ} (hL0 : 0 < L) (hL : L ≤ 1000)
    (hB : ∀ q ∈ B, q.Prime) (hN : ∀ q ∈ B, ¬ q ∣ N) (hc : B.card ≤ (tabA N L).length) :
    mass B ≤ (((tabA N L).map uD).sum : ℚ) / 10 ^ 12 := by
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL0
  set A := tabA N L with hA
  have hAnd : A.Nodup := pl1000_nodup.filter _
  have hmemA : ∀ q, q ∈ A ↔ q ∈ pl1000 ∧ q < L ∧ N % q ≠ 0 := by
    intro q
    rw [hA, tabA, List.mem_filter]
    simp [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  set T := A.toFinset with hT
  have hTc : T.card = A.length := List.toFinset_card_of_nodup hAnd
  set f : ℕ → ℚ := fun p => (p : ℚ)⁻¹ - (L : ℚ)⁻¹ with hf
  have e : mass B = ∑ p ∈ B, f p + (B.card : ℚ) / L := by
    unfold mass
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun p => p < L) f
  have hneg : ∑ p ∈ B.filter (fun p => ¬ p < L), f p ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    rw [Finset.mem_filter] at hp
    have h1 : (L : ℚ) ≤ p := by exact_mod_cast (not_lt.mp hp.2)
    simp only [hf, sub_nonpos]
    exact inv_anti₀ hLq h1
  have hsub : B.filter (fun p => p < L) ⊆ T := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [hT, List.mem_toFinset, hmemA]
    refine ⟨mem_pl1000 (hB p hp.1) (by omega), hp.2, fun h0 => hN p hp.1 ?_⟩
    exact Nat.dvd_of_mod_eq_zero h0
  have hnn : ∀ p ∈ T, p ∉ B.filter (fun p => p < L) → 0 ≤ f p := by
    intro p hp _
    rw [hT, List.mem_toFinset, hmemA] at hp
    have h0 : (0 : ℚ) < p := by
      have := two_le_of_mem_pl1000 hp.1
      exact_mod_cast (by omega : 0 < p)
    have h1 : (p : ℚ) ≤ L := by exact_mod_cast hp.2.1.le
    simp only [hf, sub_nonneg]
    exact inv_anti₀ h0 h1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hTf : ∑ p ∈ T, f p = ∑ p ∈ T, (p : ℚ)⁻¹ - (T.card : ℚ) / L := by
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hTu : ∑ p ∈ T, (p : ℚ)⁻¹ ≤ ∑ p ∈ T, (uD p : ℚ) / 10 ^ 12 := by
    apply Finset.sum_le_sum
    intro p hp
    rw [hT, List.mem_toFinset, hmemA] at hp
    have hp0 : 0 < p := by have := two_le_of_mem_pl1000 hp.1; omega
    have hpq : (0 : ℚ) < p := by exact_mod_cast hp0
    have hm : ((10 ^ 12 : ℕ) : ℚ) ≤ (uD p : ℚ) * p := by exact_mod_cast le_mul_uD hp0
    rw [inv_eq_one_div, div_le_div_iff₀ hpq (by norm_num)]
    push_cast at hm
    linarith
  have hS : ((A.map uD).sum : ℚ) = ∑ p ∈ T, (uD p : ℚ) := by
    rw [hT, List.sum_toFinset _ hAnd, Nat.cast_list_sum, List.map_map]; rfl
  have hcard : (B.card : ℚ) / L ≤ (T.card : ℚ) / L := by
    apply div_le_div_of_nonneg_right _ hLq.le
    exact_mod_cast (hTc ▸ hc)
  rw [hS, Finset.sum_div]
  linarith

/-- **The certificate.** If `chk N sn sd`, no set of at most `60` primes prime to `N` has
`σ(B) > 1/(sn/sd + 10⁻¹²)`. -/
theorem chk_contra {B : Finset ℕ} {N sn sd : ℕ} (hsd : 0 < sd) (hB : ∀ q ∈ B, q.Prime)
    (hN : ∀ q ∈ B, ¬ q ∣ N) (hc : B.card ≤ 60) (hchk : chk N sn sd = true)
    (hm : 1 / ((sn : ℚ) / sd + 1 / 10 ^ 12) < mass B) : False := by
  unfold chk chkL at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨h0, hL⟩, hlen⟩, hineq⟩ := hchk
  have hup := mass_le_tabA h0 hL hB hN (le_trans hc hlen)
  set S := ((tabA N (findL N pl1000 0)).map uD).sum with hSdef
  have hq : (S : ℚ) * ((sn : ℚ) * 10 ^ 12 + sd) < 10 ^ 24 * sd := by exact_mod_cast hineq
  have hsdq : (0 : ℚ) < sd := by exact_mod_cast hsd
  have hx : (sn : ℚ) / sd + 1 / 10 ^ 12 = ((sn : ℚ) * 10 ^ 12 + sd) / (sd * 10 ^ 12) := by
    field_simp
  have hpos : (0 : ℚ) < (sn : ℚ) * 10 ^ 12 + sd := by positivity
  rw [hx, one_div_div] at hm
  have key : (S : ℚ) / 10 ^ 12 < sd * 10 ^ 12 / ((sn : ℚ) * 10 ^ 12 + sd) := by
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

/-! ### The kernel runs -/

/-- `d' = pr + 2r + 2p` for `d = 2pr`. -/
def dpr (p r : ℕ) : ℕ := p * r + 2 * r + 2 * p

/-- All pairs `(p, r)`, `p < r ≤ 3000`, for one `p`. -/
def pairsOK (p : ℕ) : Bool :=
  (pl3000.filter (fun r => decide (p < r))).all (fun r => chk (2 * p * r * dpr p r) (dpr p r) (2 * p * r))

theorem pairs_3 : pairsOK 3 = true := by decide +kernel

theorem pairs_5 : pairsOK 5 = true := by decide +kernel

theorem pairs_7 : pairsOK 7 = true := by decide +kernel

theorem pairs_11 : pairsOK 11 = true := by decide +kernel

theorem pairs_13 : pairsOK 13 = true := by decide +kernel

theorem pairs_17 : pairsOK 17 = true := by decide +kernel

theorem pairs_19 : pairsOK 19 = true := by decide +kernel

theorem pairs_23 : pairsOK 23 = true := by decide +kernel

theorem pairs_29 : pairsOK 29 = true := by decide +kernel

theorem pairs_31 : pairsOK 31 = true := by decide +kernel

theorem pairs_37 : pairsOK 37 = true := by decide +kernel

theorem pairs_41 : pairsOK 41 = true := by decide +kernel

theorem pairs_43 : pairsOK 43 = true := by decide +kernel

theorem pairs_47 : pairsOK 47 = true := by decide +kernel

theorem pairs_53 : pairsOK 53 = true := by decide +kernel

theorem pairs_59 : pairsOK 59 = true := by decide +kernel

theorem pair_of {p : ℕ} (h : pairsOK p = true) {r : ℕ} (hr : r.Prime) (hpr : p < r)
    (hr3 : r ≤ 3000) : chk (2 * p * r * dpr p r) (dpr p r) (2 * p * r) = true := by
  unfold pairsOK at h
  rw [List.all_eq_true] at h
  exact h r (List.mem_filter.mpr ⟨mem_pl3000 hr hr3, by simpa using hpr⟩)

/-- **The `6,728` pairs.** -/
theorem pair_ok {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp60 : p ≤ 60) (hr : r.Prime)
    (hpr : p < r) (hr3 : r ≤ 3000) :
    chk (2 * p * r * dpr p r) (dpr p r) (2 * p * r) = true := by
  have hc : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
      p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 := by
    interval_cases p <;> first | omega | (exfalso; norm_num at hp)
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  exacts [pair_of pairs_3 hr hpr hr3, pair_of pairs_5 hr hpr hr3, pair_of pairs_7 hr hpr hr3,
    pair_of pairs_11 hr hpr hr3, pair_of pairs_13 hr hpr hr3, pair_of pairs_17 hr hpr hr3,
    pair_of pairs_19 hr hpr hr3, pair_of pairs_23 hr hpr hr3, pair_of pairs_29 hr hpr hr3,
    pair_of pairs_31 hr hpr hr3, pair_of pairs_37 hr hpr hr3, pair_of pairs_41 hr hpr hr3,
    pair_of pairs_43 hr hpr hr3, pair_of pairs_47 hr hpr hr3, pair_of pairs_53 hr hpr hr3,
    pair_of pairs_59 hr hpr hr3]

/-- The tails `r > 3000`: `N = 2p`, `s = 1/2 + 1/p + 1/3001 = (3003p + 6002)/(6002p)`. -/
def tailOK (p : ℕ) : Bool := chk (2 * p) (3003 * p + 6002) (6002 * p)

theorem tails_all : [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].all tailOK = true := by
  decide +kernel

theorem tail_ok {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp60 : p ≤ 60) : tailOK p = true := by
  have h := tails_all
  rw [List.all_eq_true] at h
  apply h
  interval_cases p <;> first | (norm_num at hp; done) | simp

/-- `p > 60`: `N = 2`, `s = 1/2 + 2/61 = 65/122`. -/
theorem big_ok : chk 2 65 122 = true := by decide +kernel

end Erdos307
