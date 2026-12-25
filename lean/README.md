<!-- LIVE-LINKS-START -->
**Verified by Lean 4 (`v4.35.0`) — partial formalization.**
Proves 67 foundational and supporting theorems from the paper (including complete unconditional proofs of Lemma 1.2, Section 1 almost-sure simple spectrum, and Lemma 2.3) from Lean's three standard axioms with zero custom axioms and zero open proofs; Theorem 1.1 remains open (`0 of 1` main theorem unconditional so far; `theorem_1_1_part_i_of_bridges` is an explicitly conditional assembly on genuine IID product measures).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every theorem in `AndersonRandomWaves` compiles and `#print axioms` confirms only the three standard axioms | Pass (`v4.35.0`, 67 theorems) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_anderson-gaussian-random-waves-fractal-disorder/
<!-- LIVE-LINKS-END -->

# AndersonRandomWaves — Lean 4 Formalization

Lean 4 source: https://github.com/david44hello/paper_anderson-gaussian-random-waves-fractal-disorder/tree/main/lean

Theorem numbers as in version 1 of the paper.
(*Gaussian Random Waves and Random-Matrix Energy Levels Survive Fractal Disorder in 3D+ Anderson Models*.)

## Scope & Honest Status

This is a **partial formalization** covering the concrete mathematical model, non-vacuity witnesses, complete unconditional machine-checked proofs of the paper's singular-disorder foundations (**Lemma 1.2**, **Section 1 almost-sure simple spectrum**, and **Lemma 2.3**), and deterministic/analytic cores of Sections 2–7, together with an explicitly conditional assembly of Theorem 1.1(i) on genuine IID product measures.

- **Main theorem (`Theorem 1.1`):** `0 of 1` unconditional so far. The stochastic multi-scale stopped exploration (`Proposition 2.1`), primed continuation (`Proposition 2.2`), BKR polylogarithmic-box residual bound (`Proposition 2.4`), matrix local law (`Proposition 3.1`), relative fourth-order covariance (`Proposition 4.1`), fresh Brownian transport (`Lemma 5.1`), and local eigenvalue GOE bulk convergence (`Lemma 5.2`) remain open.
- **Proved & axiom-audited theorems:** 67 theorems verified by `AndersonRandomWaves/PrintAxioms.lean` using strictly Lean's three standard axioms, with zero custom axioms and no open proofs anywhere in the library.

## Module Structure

All definitions act on concrete mathematical objects (the torus `Λ_L = (Fin d → ZMod L)`, the lattice `ℤᵈ`, bounded self-adjoint operators on `ℓ²(ℤᵈ)`, IID product probability measures `Measure.pi`, and real Borel probability measures on `ℝ`):

| Module | Paper Reference | Proved Declarations |
| --- | --- | --- |
| `Defs/Model.lean` | §1, §6, §7 | `Torus`, `torusHopping`, `torusHamiltonian`, `FractalDisorderLaw`, `HasFrostmanBound`, `VarianceLevelDisintegration`, `RademacherSign`, `poissonKernel`, `outerSelf`, `fourthOrderTensorSite` |
| `Defs/Witness.lean` | §1 (non-vacuity) | `uniformStd_fractalDisorderLaw`, `uniformStd_hasFrostmanBound` (`Uniform[-√3, √3]`, `C_F = 1, α_F = 1/2`) |
| `Defs/InfiniteModel.lean` | §1 (`H^∞`, IID laws) | `infHamiltonian`, `infResolvent`, `infDisorderMeasure`, `torusDisorderMeasure`, `ae_bdd_of_fractalDisorderLaw_inf`, `infHamiltonian_isSelfAdjoint`, `infHamiltonian_sub_z_isUnit`, `HasContinuousMatrixSpectralDensity`, `HasPurelyACMatrixSpectralDensity`, `WithOverwhelmingProb` |
| `Proofs/FrostmanAndDisintegration.lean` | Lemma 1.2 (Frostman & splitting) | `noAtoms_of_hasFrostmanBound`, `hasFrostmanBound_map_mul`, `frostman_of_fractalDisorderLaw`, `finite_mixture_variance`, `barycenter_variance_split`, `variance_level_increment_moments`, `scale_varianceLevelDisintegration` |
| `Proofs/UnitVarianceDisintegration.lean` | **Lemma 1.2 (complete)** | `exists_nested_cell_tree`, `cell_condLaw_variance_bounds`, `refine_cell_mixture_to_target`, `exists_unit_variance_disintegration_full`, `lemma_1_2_variance_levels`, `lemma_1_2_variance_levels_full`, `hasFrostmanBound_map_add`, `hasFrostmanBound_map_add_right` |
| `Proofs/SimpleSpectrum.lean` | **§1 (a.s. simple spectrum)** | `ae_eval_mvPolynomial_ne_zero_of_noAtoms`, `eigenspace_dim_one_of_charpoly_separable`, `ae_simple_spectrum_torusHamiltonian` |
| `Proofs/WeightedElimination.lean` | Lemma 2.3 (deterministic & 1D cores) | `schur_pivot_inverse_and_shift`, `weighted_minor_pivot_le`, `fractional_linear_superlevel_cover`, `frostman_fractional_linear_pmoment`, `rounding_mesh_cover` |
| `Proofs/WeightedEliminationFull.lean` | **Lemma 2.3 (complete)** | `row_replace_pivot_inverse`, `diag_perturb_coord_fractional_linear`, `weighted_elim_single_var_pmoment`, `lemma_2_3_weighted_elimination` |
| `Proofs/SignCLTAndTransfer.lean` | Section 6 | `rademacher_second_moment`, `rademacher_fourth_moment_diag`, `rademacher_fourth_moment_offdiag`, `rademacher_charFun_eq_prod_cos`, `prod_cos_sub_exp_sq_le`, `torus_translation_invariance_expect`, `torus_translation_invariance_transfer` |
| `Proofs/LindebergAndRecovery.lean` | Section 7 | `sherman_morrison_diag`, `rank_one_resolvent_stability`, `resolvent_rank_one_derivs_1_2_3`, `taylor_third_order_bound`, `outerSelf_eq_iff_eq_or_neg`, `trace_outerSelf_eq_sum_sq`, `outerSelf_symm_psd` |
| `Proofs/Sections2to5Cores.lean` | Sections 2–5 | `prop_2_1_complex_kernel_contraction`, `prop_2_1_matrix_kernel_contraction`, `prop_2_2_exponent_slacks`, `rect_schur_lift_identity`, `physical_comparison_trace_identity`, `fourth_order_tensor_expansion`, `free_convolution_uhp_unique`, `hellinger_affinity_gaussian_1d` |
| `Proofs/Sec6And7Extensions.lean` | Sections 3, 6, 7 | `delocalization_from_resolvent_imag`, `section_6_1_flat_vector_split`, `section_6_2_cov_l2_algebra`, `schur_eigenvector_component_bound`, `lindeberg_telescope_and_exponent`, `outerSelf_fair_sign_factors` |
| `Proofs/SpectralMeasuresAndPoisson.lean` | Sections 2, 3, 7 | `poissonKernel_pos_and_integral`, `height_reduction_ratio_le`, `resolvent_eigenbasis_formula`, `resolvent_height_reduction_bounds`, `smoothed_resolvent_eq_poisson_sum`, `prop_2_4_logdet_drop_monotone_1d` |
| `Paper/Statements.lean` | Theorem 1.1(i) | `theorem_1_1_delocalization_of_resolvent_bound` (deterministic), `theorem_1_1_part_i_of_bridges` (explicitly conditional on stochastic bridges for Proposition 3.1) |

See `CLAIM_MAP.tsv` for the full claim-by-claim map and `WHAT_TO_READ.md` for a reading guide.

## Building & Checking

```bash
lake build AndersonRandomWaves
lake build AndersonRandomWaves.PrintAxioms
```

All modules compile with Lean `v4.35.0` and `mathlib` `v4.35.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`).
