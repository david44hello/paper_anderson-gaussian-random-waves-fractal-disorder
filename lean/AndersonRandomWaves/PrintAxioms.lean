-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import AndersonRandomWaves

open AndersonRandomWaves AndersonRandomWaves.Paper

-- Defs & Witnesses
#print axioms uniformStd_fractalDisorderLaw
#print axioms uniformStd_hasFrostmanBound
#print axioms ae_bdd_of_fractalDisorderLaw_inf
#print axioms infHamiltonian_isSelfAdjoint
#print axioms infHamiltonian_sub_z_isUnit

-- Section 1: Frostman & Variance-Level Disintegration (Lemma 1.2)
#print axioms noAtoms_of_hasFrostmanBound
#print axioms hasFrostmanBound_map_mul
#print axioms frostman_of_fractalDisorderLaw
#print axioms finite_mixture_variance
#print axioms barycenter_variance_split
#print axioms variance_level_increment_moments
#print axioms exists_nested_cell_tree
#print axioms cell_condLaw_variance_bounds
#print axioms refine_cell_mixture_to_target
#print axioms exists_unit_variance_disintegration_full
#print axioms lemma_1_2_variance_levels
#print axioms lemma_1_2_variance_levels_full
#print axioms hasFrostmanBound_map_add
#print axioms hasFrostmanBound_map_add_right

-- Section 1: Almost-Sure Simplicity of Finite-Volume Anderson Spectra
#print axioms ae_eval_mvPolynomial_ne_zero_of_noAtoms
#print axioms eigenspace_dim_one_of_charpoly_separable
#print axioms ae_simple_spectrum_torusHamiltonian

-- Section 2: Weighted Determinant Elimination (Lemma 2.3)
#print axioms schur_pivot_inverse_and_shift
#print axioms weighted_minor_pivot_le
#print axioms fractional_linear_superlevel_cover
#print axioms frostman_fractional_linear_pmoment
#print axioms rounding_mesh_cover
#print axioms row_replace_pivot_inverse
#print axioms diag_perturb_coord_fractional_linear
#print axioms weighted_elim_single_var_pmoment
#print axioms lemma_2_3_weighted_elimination

-- Section 6: Sign CLT & Translation Transfer
#print axioms rademacher_second_moment
#print axioms rademacher_fourth_moment_diag
#print axioms rademacher_fourth_moment_offdiag
#print axioms rademacher_charFun_eq_prod_cos
#print axioms prod_cos_sub_exp_sq_le
#print axioms torus_translation_invariance_expect
#print axioms torus_translation_invariance_transfer

-- Section 7: Rank-One Resolvent Derivatives, Taylor, & Outer-Product Recovery
#print axioms sherman_morrison_diag
#print axioms rank_one_resolvent_stability
#print axioms resolvent_rank_one_derivs_1_2_3
#print axioms taylor_third_order_bound
#print axioms outerSelf_eq_iff_eq_or_neg
#print axioms trace_outerSelf_eq_sum_sq
#print axioms outerSelf_symm_psd
#print axioms poissonKernel_pos_and_integral

-- Sections 2–5: Deterministic Cores
#print axioms prop_2_1_complex_kernel_contraction
#print axioms prop_2_1_matrix_kernel_contraction
#print axioms prop_2_2_exponent_slacks
#print axioms rect_schur_lift_identity
#print axioms physical_comparison_trace_identity
#print axioms fourth_order_tensor_expansion
#print axioms free_convolution_uhp_unique
#print axioms hellinger_affinity_gaussian_1d

-- Extensions & Spectral Measures / Poisson
#print axioms delocalization_from_resolvent_imag
#print axioms section_6_2_cov_l2_algebra
#print axioms schur_eigenvector_component_bound
#print axioms lindeberg_telescope_and_exponent
#print axioms outerSelf_fair_sign_factors
#print axioms height_reduction_ratio_le
#print axioms resolvent_eigenbasis_formula
#print axioms resolvent_height_reduction_bounds
#print axioms smoothed_resolvent_eq_poisson_sum
#print axioms prop_2_4_logdet_drop_monotone_1d
#print axioms section_6_1_flat_vector_split

-- Paper Statements
#print axioms theorem_1_1_delocalization_of_resolvent_bound
#print axioms theorem_1_1_part_i_of_bridges
