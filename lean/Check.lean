import Erdos307.Barrier
import Erdos307.Sixtyone
import Erdos307.SplitExact
import Erdos307.PairClosed
import Erdos307.PairForm
import Erdos307.Sectors
import Erdos307.Lvl60Factor
import Erdos307.Level61Bound
import Erdos307.Level60Sectors
import Erdos307.PairNecessary
import Erdos307.JacobiAlg
import Erdos307.KillSearch
import Erdos307.QSieveLemmas
import Erdos307.SameSide
import Erdos307.Deficit
import Erdos307.Breeder
import Erdos307.Bridge
import Erdos307.Campaign
import Erdos307.Capstone
import Erdos307.CharSum
import Erdos307.Closed
import Erdos307.Congruential
import Erdos307.Coprime
import Erdos307.RootCount
import Erdos307.CompleteSums
import Erdos307.NoGainWitness
import Erdos307.PairLocalCount
import Erdos307.NonSquare
import Erdos307.LevelFinite
import Erdos307.Port
import Erdos307.Divisibility
import Erdos307.Coprime60
import Erdos307.Witness
import Erdos307.Dictionary
import Erdos307.Distinctness
import Erdos307.DivisorSum
import Erdos307.Extremal
import Erdos307.Frame
import Erdos307.FunctionField
import Erdos307.HalfLyap
import Erdos307.InfZero
import Erdos307.Injective
import Erdos307.Ladder
import Erdos307.KovicProp18
import Erdos307.LevelBarrier
import Erdos307.LiveSlot
import Erdos307.LocalComplete
import Erdos307.LyapFalse
import Erdos307.Mod8
import Erdos307.NoGain
import Erdos307.NoInvariant
import Erdos307.NoPlace
import Erdos307.NoPoly
import Erdos307.NormalForm
import Erdos307.Numeral
import Erdos307.PairAvg
import Erdos307.PairLocal
import Erdos307.PlusThin
import Erdos307.Pythagorean
import Erdos307.RhoBarrier
import Erdos307.Rigidity
import Erdos307.Sixty
import Erdos307.SquareSieve
import Erdos307.Squarefree
import Erdos307.StratumGeneral
import Erdos307.StratumM30
import Erdos307.CharCancel
import Erdos307.CondRate
import Erdos307.Exclusions
import Erdos307.OddSector
import Erdos307.Certificate
import Erdos307.PairSector
import Erdos307.SieveBalance
import Erdos307.SWDirect
import Erdos307.TailQuadratic
import Erdos307.Sector42
import Erdos307.SectorGeneral
import Erdos307.TailBound
import Erdos307.SplitSieve
import Erdos307.Pratt
import Erdos307.PrattN10
import Erdos307.PPNInherit
import Erdos307.L61Nec
import Erdos307.L61Assembly
import Erdos307.OneModFour
import Erdos307.L61Root
import Erdos307.L61Cores
import Erdos307.ThreePrimes
import Erdos307.L61Sides
import Erdos307.GiantTable
import Erdos307.Giant
import Erdos307.FourTable
import Erdos307.Four
import Erdos307.SubsetForm
import Erdos307.ParityFloor
import Erdos307.L61RootBounds
import Erdos307.L61EightSearch
import Erdos307.L61Eight
import Erdos307.Transport
import Erdos307.DivisorTrick
import Erdos307.Delta
import Erdos307.CompositeA
import Erdos307.Family
import Erdos307.MassBound
import Erdos307.Gap
import Erdos307.CoLadder
import Erdos307.L61SideLemmas
import Erdos307.L61CF
import Erdos307.Count59Run
import Erdos307.Count59
import Erdos307.L61PrimesRun
import Erdos307.L61ZMax
import Erdos307.L61SideCases
import Erdos307.L61FiveRun
import Erdos307.L61Five
import Erdos307.BarrierSharp
import Erdos307.KDetermined
import Erdos307.EmptyTestSharp
import Erdos307.MassLevels
import Erdos307.SolutionCorollaries
import Erdos307.InfZeroPrimes
import Erdos307.StructureRho
import Erdos307.SymbolLive
import Erdos307.WindowCost
import Erdos307.LyapCycles
import Erdos307.Coprime60Full
import Erdos307.Lvl60FactorFull
import Erdos307.TailBoundFull
import Erdos307.BarThreshold
import Erdos307.BarThresholdTable
import Erdos307.ThreeThirteen
import Erdos307.CoLadderCompare
import Erdos307.SectorBarrier
import Erdos307.SecondBarrier
import Erdos307.KCycle
import Erdos307.SplitRung
import Erdos307.SplitBalance
import Erdos307.SplitExactFull
import Erdos307.CoprimeSieve

/-! # Axiom audit for the whole development

Regenerated mechanically from `Erdos307/*.lean`, so it cannot drift behind the source. Run from
`lean/`:

    lake env lean Check.lean

Expected: everything on `{propext, Classical.choice, Quot.sound}` or fewer. (Earlier versions listed `dfs_run` and
`erdos307_sixty` as the one `native_decide` exception; the search is now kernel-checked. Re-run this file to confirm.)

`#print axioms` reports nothing about whether a theorem's hypotheses are satisfiable. A vacuous
theorem passes this file cleanly; one did. `Vacuity.lean` is the companion check.
-/

open Erdos307

#print axioms reciprocal_sum_gt_two
#print axioms P58
#print axioms N58
#print axioms P59
#print axioms N59
#print axioms recipSum58_lt_two
#print axioms recipSum59_gt_two
#print axioms barrier_numeric
#print axioms barrier_algebraic
#print axioms barrier
#print axioms two_cycle_iff_double_fixed
#print axioms ad_dprod
#print axioms dprod_ne_dprod
#print axioms bridge_forward
#print axioms disjoint_primeFactors_of_cycle
#print axioms bridge_backward
#print axioms mass_eq
#print axioms bridge
#print axioms jacobiSym_add_four_mul
#print axioms jacobiSym_A_eq_B
#print axioms dprod_pos
#print axioms recipSum_eq
#print axioms solution_disjoint
#print axioms erdos307_barrier
#print axioms quadratic_inv
#print axioms twist_inv_involutive
#print axioms sum_char_twist_inv
#print axioms hmono_all
#print axioms recip_sum_ge_two
#print axioms card_ge_59
#print axioms erdos307_barrier_closed
#print axioms const_increment_iterate
#print axioms two_nsmul_eq_zero_of_period_two
#print axioms no_period_two_of_two_nsmul_ne_zero
#print axioms period_two_of_const_increment_of_ne
#print axioms zmod_two_mul_eq_zero_of_period_two
#print axioms coprime_loss
#print axioms loss_antitone
#print axioms loss_at_277
#print axioms half_add_half
#print axioms multiset_solution
#print axioms distinctness_carries_the_barrier
#print axioms transfer_dissolves
#print axioms divisorsAntidiagonal_subset_square
#print axioms divisorsAntidiagonal_pairwiseDisjoint
#print axioms tau_div_eq_antidiagonal_sum
#print axioms sum_tau_div_le_harmonic_sq
#print axioms sum_tau_le_mul_harmonic_sq
#print axioms harmonic_eq_sum_one_div
#print axioms sum_tau_div_le_log_sq
#print axioms count_in_residue_classes
#print axioms two_pow_omega_le_tau
#print axioms nth_prime_le_orderEmb
#print axioms orderEmb_prod
#print axioms orderEmb_sum
#print axioms prod_first_primes_le
#print axioms recipSum_le_first_primes
#print axioms hRatio_of_extremal
#print axioms csum_insert_prime
#print axioms dprod_insert_prime
#print axioms frame_cycle
#print axioms frame_solve
#print axioms anatomy_on_support
#print axioms csum_eq_mul_recipSum
#print axioms anatomy_iff
#print axioms deg_drop_of_terms
#print axioms no_two_cycle_of_drop
#print axioms no_fixed_point_of_drop
#print axioms ff_no_cycle
#print axioms log_lt_half_sub
#print axioms delta_decreasing
#print axioms two_le_add_of_mul_eq_one
#print axioms exists_block_sum_near
#print axioms infimum_zero
#print axioms den_eq_of_coprime_cross
#print axioms dprod_eq_of_mass_eq
#print axioms csum_eq_of_mass_eq
#print axioms dprod_primeFactors
#print axioms eq_of_cross
#print axioms k_nonpos
#print axioms rung_cross
#print axioms rung_mass_indep
#print axioms rung_minus_one
#print axioms rung_parity_mixed
#print axioms rung_parity_odd
#print axioms k_determined
#print axioms admissible_extends
#print axioms admissible_of_card_add
#print axioms level_enumeration_terminates
#print axioms live_slot_threshold
#print axioms recipSum9_lt_three_halves
#print axioms three_halves_le_recipSum10
#print axioms threshold_bracket
#print axioms regime_one_collapse
#print axioms regime_one_same_argument
#print axioms regime_two_constant
#print axioms regime_two_constant'
#print axioms regime_three_count
#print axioms no_single_class
#print axioms criterion_fails_of_pos
#print axioms criterion_fails_of_nonpos
#print axioms no_lambda_works
#print axioms one_lt_sigmaN0
#print axioms sigmaN0_lt
#print axioms lyapunov_criterion_false
#print axioms odd_sq_mod8
#print axioms cofactor_odd
#print axioms mod8_law
#print axioms prime_sums_congruent
#print axioms prime_sum_eq_product
#print axioms parity_law
#print axioms omega_even_of_even_derivative
#print axioms not_both_even
#print axioms dprod_odd
#print axioms derivative_mod8
#print axioms plus_quantity_mod8
#print axioms sq_values_mod8
#print axioms plus_hit_residue
#print axioms even_sq_mod8
#print axioms plus_hit_residue_split
#print axioms odd_sq_sub_one_dvd
#print axioms mod8_law_int
#print axioms mixed_member_mod16
#print axioms even_member_mod16
#print axioms mixed_prime_sum_mod8
#print axioms cycle_product
#print axioms le_max_of_both
#print axioms cycle_bound
#print axioms cycle_bound_max
#print axioms gain_lt_one_order
#print axioms nogain
#print axioms half_works
#print axioms no_f_above_two
#print axioms mass_sum_threshold
#print axioms lambda_eq_half
#print axioms exists_f_of_injective
#print axioms increment_iff
#print axioms no_two_cycle_of_decreasing
#print axioms Descends
#print axioms not_descends_of_le
#print axioms der_thirty
#print axioms not_descent_of_strictMono
#print axioms padic_lowers_on_support
#print axioms raises_two
#print axioms raises_three
#print axioms raises_five
#print axioms not_descent_padic
#print axioms no_place_descent
#print axioms const_prod_eq_one_of_tendsto
#print axioms eps_eq_zero_of_identity
#print axioms nonconstant_empty
#print axioms nopoly
#print axioms Erdos307.Dictionary.cost_of_ratio
#print axioms Erdos307.Dictionary.mass_window
#print axioms Erdos307.Dictionary.uniform_from_multiplicity
#print axioms Erdos307.Dictionary.band_bound
#print axioms Erdos307.Dictionary.band_bound_general
#print axioms Erdos307.Dictionary.forced_prime
#print axioms Erdos307.Dictionary.threshold_pushes
#print axioms Erdos307.Dictionary.rung_floor
#print axioms Erdos307.Dictionary.ladder_step
#print axioms Erdos307.Dictionary.ladder_quadratic
#print axioms no_family_of_any_shape
#print axioms dvd_sum_erase_iff
#print axioms Q_determined
#print axioms oneprime_forced
#print axioms oneprime_cycle
#print axioms oneprime_converse
#print axioms oneprime_mass_identity
#print axioms oneprime_mass_bound
#print axioms slot_layers
#print axioms slot_recovery
#print axioms cofactor_survival
#print axioms qr_filter
#print axioms symbolfact
#print axioms np0
#print axioms np1
#print axioms np2
#print axioms np3
#print axioms np4
#print axioms np5
#print axioms np6
#print axioms np7
#print axioms np8
#print axioms np9
#print axioms np10
#print axioms np11
#print axioms np12
#print axioms np13
#print axioms np14
#print axioms np15
#print axioms np16
#print axioms np17
#print axioms np18
#print axioms np19
#print axioms np20
#print axioms np21
#print axioms np22
#print axioms np23
#print axioms np24
#print axioms np25
#print axioms np26
#print axioms np27
#print axioms np28
#print axioms np29
#print axioms np30
#print axioms np31
#print axioms np32
#print axioms np33
#print axioms np34
#print axioms np35
#print axioms np36
#print axioms np37
#print axioms np38
#print axioms np39
#print axioms np40
#print axioms np41
#print axioms np42
#print axioms np43
#print axioms np44
#print axioms np45
#print axioms np46
#print axioms np47
#print axioms np48
#print axioms np49
#print axioms np50
#print axioms np51
#print axioms np52
#print axioms np53
#print axioms np54
#print axioms np55
#print axioms np56
#print axioms np57
#print axioms np58
#print axioms np59
#print axioms prod_first59_nat
#print axioms prod_first59
#print axioms sum_first59
#print axioms sum_first58
#print axioms base_case
#print axioms card_filter_dvd_le
#print axioms sum_filter_comm
#print axioms pairavg_bound
#print axioms no_pinning
#print axioms no_pinning_isUnit
#print axioms A_sub_B
#print axioms collapse_identity
#print axioms regime_one_first
#print axioms regime_one_second
#print axioms square_lifts_to_prime_powers
#print axioms regime_one_first_mod
#print axioms four_two_eq_zero
#print axioms targets_agree_mod_eight
#print axioms plus_semiprime_identity
#print axioms plus_range
#print axioms plus_injective_aux
#print axioms plus_recover
#print axioms count_le_divisor_sum
#print axioms two_roots
#print axioms two_roots_quadratic
#print axioms card_large_le_card_small
#print axioms tau_le_two_small
#print axioms pyth_sum_of_squares
#print axioms pyth_discriminant
#print axioms split_identity
#print axioms split_product
#print axioms mass_ge_two_of_pythagorean
#print axioms mass_ge_two_of_pyth_support
#print axioms card_ge_59_of_pythagorean
#print axioms emptytest
#print axioms sum_ge_card_of_prod_eq_one
#print axioms two_le_sum_of_mul_eq_one
#print axioms card_ge_59_of_recipSum_ge_two
#print axioms card_union_ge_59_of_masses
#print axioms dprod
#print axioms csum
#print axioms dprod_div
#print axioms rigidity_coprime
#print axioms solution_structure
#print axioms forced39
#print axioms pool99
#print axioms rsum
#print axioms thr
#print axioms plusVal
#print axioms nsqB
#print axioms nsqB_false_of_isSquare
#print axioms rsum_nil
#print axioms rsum_cons
#print axioms rsum_append
#print axioms rsum_perm
#print axioms plusVal_perm
#print axioms inv_cast_le
#print axioms rsum_take_shift
#print axioms rsum_sublist_le
#print axioms sublist_of_pairwise_lt
#print axioms dfs
#print axioms dfs_sound
#print axioms list_prod_toList
#print axioms list_sum_toList
#print axioms prod_sort
#print axioms rsum_sort
#print axioms plusVal_sort
#print axioms csum_union_eq
#print axioms plus_square
#print axioms forced_mem
#print axioms elt_le_795
#print axioms forced39_facts
#print axioms pool99_complete
#print axioms forced39_complete
#print axioms forced39_card
#print axioms forced39_nodup
#print axioms forced39_sum
#print axioms forced39_coe
#print axioms pool99_pairwise
#print axioms pool99_pos
#print axioms dfs_run
#print axioms erdos307_sixty
#print axioms sieve_core
#print axioms sum_sq_expand
#print axioms square_sieve
#print axioms primeSquareSum_certificate
#print axioms good_density_pos
#print axioms squarefree_positive_density_of_bound
#print axioms deriv_thirty_mul_prime
#print axioms stratum_linear
#print axioms stratum_linear_conv
#print axioms stratum_sigma_lt
#print axioms stratum_sigma_defect
#print axioms stratum_M30
#print axioms Erdos307.KovicProp18.kovic_valid
#print axioms Erdos307.KovicProp18.kovic_step_invalid
#print axioms Erdos307.KovicProp18.kovic_step_invalid'
#print axioms Erdos307.StratumGeneral.stratum_sigma_lt_general
#print axioms Erdos307.StratumGeneral.stratum_sigma_mul
#print axioms Erdos307.StratumGeneral.stratum_sigma_defect_general
#print axioms Erdos307.StratumGeneral.stratum_sigma_lt_thirty
#print axioms tail_factor
#print axioms tail_quadratic
#print axioms tail_discriminant
#print axioms tail_bound
#print axioms tail_m_even
#print axioms tail_bound_sharp
#print axioms tail_discriminant_alpha
#print axioms Erdos307.Breeder.breeder_bilinear_iff
#print axioms Erdos307.Breeder.breeder_key
#print axioms Erdos307.Breeder.breeder_q_integral
#print axioms Erdos307.Breeder.breeder_integral
#print axioms tail_finite
#print axioms tail_value_sub_sq
#print axioms tail_value_mod_dvd
#print axioms hensel_lift_identity
#print axioms hensel_all_powers
#print axioms tail_no_local_obstruction
#print axioms Erdos307.Witness.rsum_Ps
#print axioms Erdos307.Witness.effapprox_witness
#print axioms Erdos307.Coprime.sum_inv_ne_one
#print axioms Erdos307.Coprime.coprime_numerator
#print axioms Erdos307.Coprime.merge_loses
#print axioms Erdos307.Coprime.two_element_identity
#print axioms Erdos307.Coprime.ppn_case
#print axioms Erdos307.Coprime.two_free_case
#print axioms Erdos307.rootSet_card_mul_le
#print axioms Erdos307.rootSet_card_prime_pow_le_two
#print axioms Erdos307.rootSet_card_le_two_pow_omega
#print axioms Erdos307.rootSet_card_le_tau
#print axioms Erdos307.sum_quadraticChar_affine
#print axioms Erdos307.sum_quadraticChar_quadratic
#print axioms Erdos307.sum_quadraticChar_shift
#print axioms Erdos307.NoGainWitness.nogain_witness
#print axioms Erdos307.NoGainWitness.rsum_Sw
#print axioms Erdos307.pairlocal_inner_sum
#print axioms Erdos307.pairlocal_count_pos
#print axioms Erdos307.dfsA_run
#print axioms Erdos307.dfs_of_dfsA
#print axioms Erdos307.not_isSquare_of_nsqCert
#print axioms Erdos307.sols_finite
#print axioms Erdos307.erdos307_level_finite
#print axioms Erdos307.max_le_of_mass_deficit
#print axioms Erdos307.max_le_of_mass_deficit'
#print axioms Erdos307.mass_ladder_step
#print axioms Erdos307.mass_ladder_step'
#print axioms Erdos307.port_fixed_value
#print axioms Erdos307.port_period_two
#print axioms Erdos307.split_outside_window
#print axioms Erdos307.mass_prod_ge_one_of_le
#print axioms Erdos307.mass_from_divisibility

-- Deficit.lean: the algebraic core of `lem:deficit`
#print axioms Erdos307.sigmaP_one
#print axioms Erdos307.sigmaP_add_of_coprime
#print axioms Erdos307.detector_mul_of_coprime
#print axioms Erdos307.detector
#print axioms Erdos307.ramanujan
#print axioms Erdos307.principal_coeff
#print axioms Erdos307.gaussSum_modulus
#print axioms Erdos307.coeff_factor
#print axioms Erdos307.sum_nonprincipal_le
#print axioms Erdos307.terminal_prime
#print axioms Erdos307.terminal_prime'
#print axioms Erdos307.terminal_denom_pos
#print axioms Erdos307.case_split
#print axioms Erdos307.parity_step
#print axioms Erdos307.sector42_conclusion
#print axioms Erdos307.pair_dichotomy
#print axioms Erdos307.mass_ne_two
#print axioms Erdos307.pair_tail_bounded
#print axioms Erdos307.pair_elt_bound
#print axioms Erdos307.pair_sector_finite
#print axioms Erdos307.certificate_sound
#print axioms Erdos307.certificate_sound_pow
#print axioms Erdos307.jacobi_neg_one_of_legendre
#print axioms Erdos307.no_witness_of_jacobi_one
#print axioms Erdos307.diagonalisation_iff
#print axioms Erdos307.diagonalisation_sufficient
#print axioms Erdos307.diagonalisation_step
#print axioms Erdos307.diagonalisation_limit
#print axioms Erdos307.ratio_antitone
#print axioms Erdos307.ratio_lt_one
#print axioms Erdos307.ratio_seven
#print axioms Erdos307.ratio_three_five
#print axioms Erdos307.ratio_five_gt
#print axioms Erdos307.ratio_three_gt
#print axioms Erdos307.sieve_terms_equal_iff
#print axioms Erdos307.sieve_balance
#print axioms Erdos307.sieve_optimal
#print axioms Erdos307.tail_root_antitone
#print axioms Erdos307.tail_max_at_one
#print axioms Erdos307.deriv_ne_two_mul
#print axioms Erdos307.legendre_eq_one_of_sq
#print axioms Erdos307.detector_sum_lower
#print axioms Erdos307.lyap_increments_sum
#print axioms Erdos307.lyap_not_both_neg
#print axioms Erdos307.ppn_gap
#print axioms Erdos307.ppn_gap_lt
#print axioms Erdos307.sum_odd_parity
#print axioms Erdos307.deriv_parity_of_odd
#print axioms Erdos307.two_dvd_deriv_of_even_omega
#print axioms Erdos307.terminal_prime_general
#print axioms Erdos307.terminal_prime_general'
#print axioms Erdos307.terminal_denom_pos_general
#print axioms Erdos307.terminal_prime_fortytwo
#print axioms Erdos307.split_criterion_gen
#print axioms Erdos307.split_snd_gen
#print axioms Erdos307.split_snd_of_criterion
#print axioms Erdos307.csum_odd_card
#print axioms Erdos307.pair_tail_deficit
#print axioms Erdos307.pratt
#print axioms Erdos307.prime_c9
#print axioms Erdos307.prime_c10
#print axioms Erdos307.N10_no_one_prime
#print axioms Erdos307.N10_no_two_prime
#print axioms Erdos307.pair_squares
#print axioms Erdos307.pair_tail_bound
#print axioms Erdos307.pair_char_square
#print axioms Erdos307.pair_legendre
#print axioms Erdos307.split_cycle_of_identity
#print axioms Erdos307.split_card_odd
#print axioms Erdos307.erdos307_sixtyone_of_level60

#print axioms Erdos307.pair_form_iff
#print axioms Erdos307.pair_iff_two_squares
#print axioms Erdos307.pair_of_two_squares
#print axioms Erdos307.card_ge_59_of_minus_square
#print axioms Erdos307.sectors
#print axioms Erdos307.sector_single_strict
#print axioms Erdos307.lvl60_factor
#print axioms Erdos307.level61_bound
#print axioms Erdos307.level60_empty_of_sectors
#print axioms Erdos307.erdos307_sixtyone_of_sectors
#print axioms Erdos307.lvl60_factor_ab
#print axioms Erdos307.pair_necessary
#print axioms Erdos307.jacF_sound
#print axioms Erdos307.kill_of_divisor
#print axioms Erdos307.enumA_complete
#print axioms Erdos307.window_pool
#print axioms Erdos307.tail_of_survivors
#print axioms Erdos307.two_adic_class
#print axioms Erdos307.tail_legendre
#print axioms Erdos307.same_side_delta_pos
#print axioms Erdos307.l61nec_M
#print axioms Erdos307.l61nec_Q
#print axioms Erdos307.l61nec_L
#print axioms Erdos307.l61nec_P
#print axioms Erdos307.small_omission_height
#print axioms Erdos307.cor_l61n167_of
#print axioms Erdos307.l61n167_of
#print axioms Erdos307.one_mod_four
#print axioms Erdos307.one_mod_four_solution
#print axioms Erdos307.two_tail_mod4
#print axioms Erdos307.l61root_squares
#print axioms Erdos307.l61root_odd
#print axioms Erdos307.l61root_coprime
#print axioms Erdos307.l61root_y_lt
#print axioms Erdos307.no_tail_of_roots
#print axioms Erdos307.l61cf_a
#print axioms Erdos307.l61cf_b
#print axioms Erdos307.l61cf_b_pos
#print axioms Erdos307.coreid_coprime
#print axioms Erdos307.coreid_sigma
#print axioms Erdos307.coreid_lt
#print axioms Erdos307.coreid_card
#print axioms Erdos307.coreforced
#print axioms Erdos307.coremass
#print axioms Erdos307.corelarge
#print axioms Erdos307.coreforcedr
#print axioms Erdos307.coreforcedr_window
#print axioms Erdos307.mass_le_tbl
#print axioms Erdos307.three_primes_209
#print axioms Erdos307.l61_small_side
#print axioms Erdos307.l61_no_side_six
#print axioms Erdos307.l61_no_side_six'
#print axioms Erdos307.l61_two_not_mem_even
#print axioms Erdos307.local_law_eq
#print axioms Erdos307.local_law_dvd
#print axioms Erdos307.local_law_split
#print axioms Erdos307.local_law_kill
#print axioms Erdos307.local_law_kill_Q0
#print axioms Erdos307.candB_of_prime
#print axioms Erdos307.acc_values
#print axioms Erdos307.mass_le_acc
#print axioms Erdos307.giant_a2
#print axioms Erdos307.giant_a3
#print axioms Erdos307.giant_b
#print axioms Erdos307.mass_le_tabA
#print axioms Erdos307.chk_contra
#print axioms Erdos307.pair_ok
#print axioms Erdos307.tail_ok
#print axioms Erdos307.big_ok
#print axioms Erdos307.four_primes_66
#print axioms Erdos307.subset_form_identity
#print axioms Erdos307.subset_form
#print axioms Erdos307.twoside_iff
#print axioms Erdos307.twoside_iff_D
#print axioms Erdos307.umass
#print axioms Erdos307.parityfloor_even
#print axioms Erdos307.l61root_s_bound
#print axioms Erdos307.l61root_t_bound
#print axioms Erdos307.l61cf_squares
#print axioms Erdos307.l61cf_a_of_sol
#print axioms Erdos307.dfs8_sound
#print axioms Erdos307.dfs8_run
#print axioms Erdos307.search8
#print axioms Erdos307.factorial_card_le_prod
#print axioms Erdos307.l61_eight_z_big
#print axioms Erdos307.l61_eight_mass_A
#print axioms Erdos307.le47_of_mass
#print axioms Erdos307.eight_window
#print axioms Erdos307.kill8_ok
#print axioms Erdos307.listA8_split
#print axioms Erdos307.l61_no_side_eight_of
#print axioms Erdos307.transport_eq
#print axioms Erdos307.transport_a
#print axioms Erdos307.transport_thirty
#print axioms Erdos307.transport_b
#print axioms Erdos307.transport_b_chain
#print axioms Erdos307.chain_42
#print axioms Erdos307.mod72
#print axioms Erdos307.mod72_giuga
#print axioms Erdos307.mod72_ppn
#print axioms Erdos307.divisor_a
#print axioms Erdos307.divisor_b
#print axioms Erdos307.divisor_c_imp
#print axioms Erdos307.divisor_c_conv
#print axioms Erdos307.divisor_c_coprime_iff
#print axioms Erdos307.divisor_d_complete
#print axioms Erdos307.divisor_d_recover
#print axioms Erdos307.divisor_d_class
#print axioms Erdos307.floor_contra
#print axioms Erdos307.floor_odd
#print axioms Erdos307.floor_3
#print axioms Erdos307.floor_5
#print axioms Erdos307.floor_35
#print axioms Erdos307.floor_357
#print axioms Erdos307.parityfloor_ten
#print axioms Erdos307.parityfloor_28
#print axioms Erdos307.prime_minus_line
#print axioms Erdos307.umass_of_twoside
#print axioms Erdos307.umass_lt
#print axioms Erdos307.umass_symm
#print axioms Erdos307.umass_strictMono
#print axioms Erdos307.umass_ge_two
#print axioms Erdos307.delta_rec
#print axioms Erdos307.delta_child
#print axioms Erdos307.delta_genealogy
#print axioms Erdos307.genealogy_products
#print axioms Erdos307.no_shared_parent
#print axioms Erdos307.sibling_gap
#print axioms Erdos307.delta_30p
#print axioms Erdos307.delta_giuga_p
#print axioms Erdos307.plus_gaps_infinite
#print axioms Erdos307.census_tail
#print axioms Erdos307.even_delta_odd
#print axioms Erdos307.oddthr_floor
#print axioms Erdos307.oddthr_attained
#print axioms Erdos307.oddthr
#print axioms Erdos307.compositea_deriv
#print axioms Erdos307.compositea_iff
#print axioms Erdos307.compositea
#print axioms Erdos307.family_not_mem
#print axioms Erdos307.family_pyth
#print axioms Erdos307.family_form
#print axioms Erdos307.family_rung
#print axioms Erdos307.family_not_rung_zero
#print axioms Erdos307.family_omega_odd
#print axioms Erdos307.massbound_core
#print axioms Erdos307.massbound
#print axioms Erdos307.massbound_auto
#print axioms Erdos307.card_le_58_of_lt_P59
#print axioms Erdos307.massbound_auto_primorial
#print axioms Erdos307.massbound_two_reading
#print axioms Erdos307.sol_of_csum
#print axioms Erdos307.dprod_coprime
#print axioms Erdos307.gap_coprime
#print axioms Erdos307.gap_lines
#print axioms Erdos307.gap_converse
#print axioms Erdos307.gap_iff
#print axioms Erdos307.gap_parity_mixed
#print axioms Erdos307.gap_parity_odd
#print axioms Erdos307.gap_one_odd_member
#print axioms Erdos307.gap_cross
#print axioms Erdos307.mult_identity
#print axioms Erdos307.mult_identity_sets
#print axioms Erdos307.mult_pyth_iff
#print axioms Erdos307.mult_k
#print axioms Erdos307.mult_norm
#print axioms Erdos307.mult_gcd
#print axioms Erdos307.mult_unit_iff
#print axioms Erdos307.mult_isometry_iff
#print axioms Erdos307.coladder_RW
#print axioms Erdos307.coladder_WL
#print axioms Erdos307.coladder_inv
#print axioms Erdos307.coladder_k_nonneg
#print axioms Erdos307.coladder_mass
#print axioms Erdos307.recip_union
#print axioms Erdos307.primes_union
#print axioms Erdos307.coladder_card
#print axioms Erdos307.P59_gt
#print axioms Erdos307.P59_le_of_card
#print axioms Erdos307.coladder_k_pos
#print axioms Erdos307.coladder_cycle
#print axioms Erdos307.coladder_forms
#print axioms Erdos307.halfplane_mass
#print axioms Erdos307.halfplane_card
#print axioms Erdos307.chain_iff
#print axioms Erdos307.chain_of_ppn
#print axioms Erdos307.halfplane_chain_6
#print axioms Erdos307.halfplane_chain_42
#print axioms Erdos307.halfplane_chain_47058
#print axioms Erdos307.halfplane_chain_15590
#print axioms Erdos307.l61_two_mem_odd
#print axioms Erdos307.l61_side_size
#print axioms Erdos307.l61_side_size_odd
#print axioms Erdos307.z_ge_of
#print axioms Erdos307.l61_Z5
#print axioms Erdos307.l61_Z7
#print axioms Erdos307.l61_Z9
#print axioms Erdos307.l61_Z11
#print axioms Erdos307.l61_Z8
#print axioms Erdos307.l61_Z10
#print axioms Erdos307.l61_Z12
#print axioms Erdos307.T58_three
#print axioms Erdos307.l61_two_large
#print axioms Erdos307.crt_unique
#print axioms Erdos307.l61_residue_dvd
#print axioms Erdos307.l61_residue_test
#print axioms Erdos307.l61cf_c_core
#print axioms Erdos307.l61cf_c_u_le
#print axioms Erdos307.l61cf_c_legendre
#print axioms Erdos307.mass_eq_div
#print axioms Erdos307.side_mass_le
#print axioms Erdos307.l61cf_c_dichotomy
#print axioms Erdos307.l61cf_c_of
#print axioms Erdos307.thrM_eq_C59
#print axioms Erdos307.wt_eq_C59
#print axioms Erdos307.wsum_eq_C59
#print axioms Erdos307.countA_eq_C59
#print axioms Erdos307.pool99_eq_C59
#print axioms Erdos307.countA_run
#print axioms Erdos307.wsum_cons'
#print axioms Erdos307.countA_eq
#print axioms Erdos307.pool99_range
#print axioms Erdos307.pool99_prime
#print axioms Erdos307.pool99_facts
#print axioms Erdos307.pool99_nodup
#print axioms Erdos307.thrM_iff
#print axioms Erdos307.pool_set
#print axioms Erdos307.level59_ne_two
#print axioms Erdos307.window_pool_sub
#print axioms Erdos307.level59_iff
#print axioms Erdos307.pool_set_inj
#print axioms Erdos307.count59
#print axioms Erdos307.C59.countA_run
#print axioms Erdos307.P3000.plistCheck_true
#print axioms Erdos307.P3000.smallCheck_true
#print axioms Erdos307.P3000.t21Check_true
#print axioms Erdos307.P3000.t20Check_true
#print axioms Erdos307.prime_mem_plist3000
#print axioms Erdos307.S167_card
#print axioms Erdos307.T21s_card
#print axioms Erdos307.T20s_card
#print axioms Erdos307.S167l_sub
#print axioms Erdos307.T21l_sub
#print axioms Erdos307.T20l_sub
#print axioms Erdos307.plist_small
#print axioms Erdos307.plist_T21
#print axioms Erdos307.plist_T20
#print axioms Erdos307.mem_S167
#print axioms Erdos307.S167_le
#print axioms Erdos307.T21s_le
#print axioms Erdos307.T20s_le
#print axioms Erdos307.S167_prime
#print axioms Erdos307.T21s_prime
#print axioms Erdos307.T20s_sub
#print axioms Erdos307.S167_T21s_disj
#print axioms Erdos307.S167_T20s_disj
#print axioms Erdos307.mass_S167_T21s
#print axioms Erdos307.mass_S167_T20s
#print axioms Erdos307.h_dec
#print axioms Erdos307.h_inc
#print axioms Erdos307.sum_le_of_swap
#print axioms Erdos307.h3000_le
#print axioms Erdos307.dprod_le_swap
#print axioms Erdos307.l61_caseI_core
#print axioms Erdos307.exp6_lt
#print axioms Erdos307.exp3_lt
#print axioms Erdos307.l61_zmax_noU
#print axioms Erdos307.l61_zmax_uQ
#print axioms Erdos307.side_cases
#print axioms Erdos307.two_large_rest
#print axioms Erdos307.caseI_split
#print axioms Erdos307.l61_mass_A_gt
#print axioms Erdos307.l61_no_side_of
#print axioms Erdos307.l61_no_side_seven_of
#print axioms Erdos307.l61_no_side_nine_of
#print axioms Erdos307.l61_no_side_ten_of
#print axioms Erdos307.l61_no_side_twelve_of
#print axioms Erdos307.eleven_cases
#print axioms Erdos307.l61_no_side_eleven_of
#print axioms Erdos307.F5.check5_true
#print axioms Erdos307.lprod_eq
#print axioms Erdos307.foldr_add_eq_sum
#print axioms Erdos307.dprod_toFinset
#print axioms Erdos307.csum_toFinset
#print axioms Erdos307.S167l_nodup
#print axioms Erdos307.S167_sub_l
#print axioms Erdos307.q0_nodup
#print axioms Erdos307.DT21_eq
#print axioms Erdos307.DT20_eq
#print axioms Erdos307.plist_eq
#print axioms Erdos307.inv_le_of_le
#print axioms Erdos307.prune5
#print axioms Erdos307.sidePartI_five
#print axioms Erdos307.l61_no_side_five_of
#print axioms Erdos307.hmono_gen
#print axioms Erdos307.min_side_sq_gen
#print axioms Erdos307.dprod_ge_first
#print axioms Erdos307.hmono59s
#print axioms Erdos307.erdos307_barrier_sharp
#print axioms Erdos307.sum_first60
#print axioms Erdos307.prod_first60
#print axioms Erdos307.hmono60s
#print axioms Erdos307.erdos307_close59_sharp
#print axioms Erdos307.k_confined
#print axioms Erdos307.odd_of_prime_ne_two_set
#print axioms Erdos307.kdetermined_full
#print axioms Erdos307.P59_gt79
#print axioms Erdos307.dprod_ge_P59_of_mass
#print axioms Erdos307.emptytest_mass
#print axioms Erdos307.emptytest_sharp
#print axioms Erdos307.emptytest_support
#print axioms Erdos307.emptytest_no_small
#print axioms Erdos307.splitdisc_forward
#print axioms Erdos307.splitdisc_backward
#print axioms Erdos307.splitdisc_minus_obstruction
#print axioms Erdos307.splitdisc_minus_no_small
#print axioms Erdos307.splitdisc_char_two
#print axioms Erdos307.divrelax_sharp
#print axioms Erdos307.band_general
#print axioms Erdos307.band_mass_strict
#print axioms Erdos307.band_small
#print axioms Erdos307.T58_lt
#print axioms Erdos307.band59_num
#print axioms Erdos307.band59
#print axioms Erdos307.band_large
#print axioms Erdos307.band_unbounded
#print axioms Erdos307.massladder
#print axioms Erdos307.massladder59
#print axioms Erdos307.massladder_hyp
#print axioms Erdos307.recipR_le_TR
#print axioms Erdos307.levelstructure
#print axioms Erdos307.levelstructure_strict
#print axioms Erdos307.TR0
#print axioms Erdos307.TR1
#print axioms Erdos307.TR2
#print axioms Erdos307.levelstructure_counter_forced
#print axioms Erdos307.levelstructure_counter_max
#print axioms Erdos307.Sol.swap
#print axioms Erdos307.ad_deriv
#print axioms Erdos307.ua_refuted_by_solution
#print axioms Erdos307.ua_no_solution
#print axioms Erdos307.qr_solution
#print axioms Erdos307.maxbound_identity
#print axioms Erdos307.maxbound_real
#print axioms Erdos307.maxbound
#print axioms Erdos307.recip_family
#print axioms Erdos307.twoside_family
#print axioms Erdos307.ladder_finite
#print axioms Erdos307.pr_pos
#print axioms Erdos307.pr_anti
#print axioms Erdos307.not_summable_pr
#print axioms Erdos307.not_summable_even
#print axioms Erdos307.not_summable_odd
#print axioms Erdos307.blocks_unbounded
#print axioms Erdos307.pr_small
#print axioms Erdos307.infzero_primes
#print axioms Erdos307.infzero_inf
#print axioms Erdos307.infzero_attained_iff
#print axioms Erdos307.structure_full
#print axioms Erdos307.rhobarrier_sharp
#print axioms Erdos307.rho_lt_one_of_small
#print axioms Erdos307.csum_eq_mul_recip_mod
#print axioms Erdos307.symbolfact_full
#print axioms Erdos307.sum_first9
#print axioms Erdos307.prod_first10
#print axioms Erdos307.liveslot_full

-- lean_work8 (2026-12-12)
#print axioms Erdos307.recipR_cast
#print axioms Erdos307.window_full
#print axioms Erdos307.hmono_cost
#print axioms Erdos307.cost_full
#print axioms Erdos307.cost_counter
#print axioms Erdos307.sig
#print axioms Erdos307.halfDelta
#print axioms Erdos307.deriv_eq_ad
#print axioms Erdos307.disjoint_ad
#print axioms Erdos307.sig_mul_ad
#print axioms Erdos307.ad_eq_mul_sig
#print axioms Erdos307.halflyap_full
#print axioms Erdos307.lyapbarrier_cycles
#print axioms Erdos307.lyapbarrier_two
#print axioms Erdos307.minFac_injOn
#print axioms Erdos307.csum_eq_general
#print axioms Erdos307.prime_gt_277
#print axioms Erdos307.T59_slack
#print axioms Erdos307.T58_slack
#print axioms Erdos307.coprime60_side
#print axioms Erdos307.coprime60_full
#print axioms Erdos307.sqrtSet
#print axioms Erdos307.mem_sqrtSet
#print axioms Erdos307.sqrtSet_card_mul_le
#print axioms Erdos307.sqrt_eq_or_eq_neg
#print axioms Erdos307.sqrtSet_card_prime_pow_le_two
#print axioms Erdos307.sqrtSet_card_le
#print axioms Erdos307.lvl60factor_full
#print axioms Erdos307.tail_root_strictAnti
#print axioms Erdos307.tail_tD
#print axioms Erdos307.tailbound_full
#print axioms Erdos307.tail59
#print axioms Erdos307.count293
#print axioms Erdos307.np62
#print axioms Erdos307.np63
#print axioms Erdos307.TR_cast
#print axioms Erdos307.TR_mono
#print axioms Erdos307.add_inv_strictMono
#print axioms Erdos307.root_exists
#print axioms Erdos307.root_bracket
#print axioms Erdos307.barthreshold_full
#print axioms Erdos307.TR59v
#print axioms Erdos307.TR60v
#print axioms Erdos307.TR61v
#print axioms Erdos307.TR62v
#print axioms Erdos307.TR63v
#print axioms Erdos307.TR64v
#print axioms Erdos307.barthreshold_table
#print axioms Erdos307.RelaxOne
#print axioms Erdos307.relax_iff
#print axioms Erdos307.relax_coprime
#print axioms Erdos307.threethirteen_primes
#print axioms Erdos307.threethirteen_counter
#print axioms Erdos307.relax_step
#print axioms Erdos307.relax_one_infinite
#print axioms Erdos307.coladder_ab
#print axioms Erdos307.coladder_compare
#print axioms Erdos307.np_step
#print axioms Erdos307.np64
#print axioms Erdos307.np65
#print axioms Erdos307.np66
#print axioms Erdos307.np67
#print axioms Erdos307.np68
#print axioms Erdos307.sum_first68
#print axioms Erdos307.prod_first69
#print axioms Erdos307.sectorbarrier_two
#print axioms Erdos307.sectorbarrier_witnesses
#print axioms Erdos307.second_barrier
#print axioms Erdos307.KCycle.succ_mod_eq
#print axioms Erdos307.KCycle.cycle_indep_card
#print axioms Erdos307.KCycle.path_indep_card
#print axioms Erdos307.KCycle.mass_eq
#print axioms Erdos307.KCycle.coprime_deriv
#print axioms Erdos307.KCycle.not_mem_both
#print axioms Erdos307.KCycle.prod_ratio
#print axioms Erdos307.KCycle.cycSupp_prime
#print axioms Erdos307.KCycle.sum_sig_le
#print axioms Erdos307.KCycle.SqfCycle.add_k
#print axioms Erdos307.KCycle.SqfCycle.mod
#print axioms Erdos307.KCycle.SqfCycle.sqf_all
#print axioms Erdos307.KCycle.kuniform_mass
#print axioms Erdos307.KCycle.TR_mono
#print axioms Erdos307.KCycle.ck_ge_two
#print axioms Erdos307.KCycle.kuniform_full
#print axioms Erdos307.KCycle.sweepperiod
#print axioms Erdos307.KCycle.infinite_primes_ge
#print axioms Erdos307.KCycle.nth_le_orderEmb'
#print axioms Erdos307.KCycle.prod_first_le'
#print axioms Erdos307.KCycle.recip_first_le'
#print axioms Erdos307.KCycle.twoparam
#print axioms Erdos307.KCycle.growth_full
#print axioms Erdos307.KCycle.two_pow_card_le
#print axioms Erdos307.KCycle.growthscale_gen
#print axioms Erdos307.KCycle.growthscale_even
#print axioms Erdos307.SplitRung.candB_prime
#print axioms Erdos307.SplitRung.mass_lt_five_halves
#print axioms Erdos307.SplitRung.card_ge_1413
#print axioms Erdos307.SplitRung.acc_11790
#print axioms Erdos307.SplitRung.C1413_prime
#print axioms Erdos307.SplitRung.acc_fst
#print axioms Erdos307.SplitRung.acc_snd
#print axioms Erdos307.SplitRung.C1413_acc
#print axioms Erdos307.SplitRung.inv_ge_uD
#print axioms Erdos307.SplitRung.mass_C1413
#print axioms Erdos307.SplitRung.TR1412_lt
#print axioms Erdos307.SplitRung.TR1413_gt
#print axioms Erdos307.SplitRung.TR_mono
#print axioms Erdos307.SplitRung.one_side
#print axioms Erdos307.SplitRung.Sol.nonempty_left
#print axioms Erdos307.SplitRung.split_full
#print axioms Erdos307.SplitRung.add_inv_lt
#print axioms Erdos307.SplitRung.add_inv_le
#print axioms Erdos307.SplitRung.tn_gt_iff
#print axioms Erdos307.SplitRung.third_rung
#print axioms Erdos307.SplitRung.csum_le_card_mul
#print axioms Erdos307.SplitRung.card_le_dprod
#print axioms Erdos307.SplitRung.pyth_left_nonempty
#print axioms Erdos307.SplitRung.rungcount_full
#print axioms Erdos307.SplitBalance.recip_nonneg
#print axioms Erdos307.SplitBalance.recip_lt_of_ssubset
#print axioms Erdos307.SplitBalance.sol_pos
#print axioms Erdos307.SplitBalance.splitbalance_product
#print axioms Erdos307.SplitBalance.outside_window
#print axioms Erdos307.SplitBalance.splitbalance_full
#print axioms Erdos307.SplitBalance.splitbalance_midpoint
#print axioms Erdos307.SplitExactFull.prime_not_dvd_dprod
#print axioms Erdos307.SplitExactFull.dprod_pos'
#print axioms Erdos307.SplitExactFull.splitexact_iff
#print axioms Erdos307.SplitExactFull.dvd_N_of_T
#print axioms Erdos307.SplitExactFull.dvd_N_of_compl
#print axioms Erdos307.SplitExactFull.splitexact_local
#print axioms Erdos307.SplitExactFull.splitexact_div
#print axioms Erdos307.SplitExactFull.splitexact_parity
#print axioms Erdos307.CoprimeSieve.numer_coprime
#print axioms Erdos307.CoprimeSieve.prod_pos'
#print axioms Erdos307.CoprimeSieve.recip_eq
#print axioms Erdos307.CoprimeSieve.prod_eq_of_mul_one
#print axioms Erdos307.CoprimeSieve.factorization_eq
#print axioms Erdos307.CoprimeSieve.sum_le_ymax
#print axioms Erdos307.CoprimeSieve.coprimesieve_full
#print axioms Erdos307.CoprimeSieve.beta_mod
#print axioms Erdos307.CoprimeSieve.coprimesieve_counter
