# What to Read First

This guide lists the files in `AndersonRandomWaves/` in recommended reading order.
Note that comments in the Lean library explain the mathematical organization and are not checked by the Lean kernel.

1. **Concrete Definitions & Non-Vacuity Witness:**
   - `AndersonRandomWaves/Defs/Model.lean` — torus `Λ_L`, `torusHamiltonian`, `FractalDisorderLaw`,
     `HasFrostmanBound`, `VarianceLevelDisintegration`.
   - `AndersonRandomWaves/Defs/Witness.lean` — explicit `Uniform[-√3, √3]` witness proving
     `FractalDisorderLaw` and `HasFrostmanBound` are non-vacuous.
   - `AndersonRandomWaves/Defs/InfiniteModel.lean` — infinite-volume `infHamiltonian` on `ℓ²(ℤᵈ)`,
     IID product measures (`infDisorderMeasure`, `torusDisorderMeasure`), self-adjointness, and
     resolvent invertibility off `ℝ`.

2. **Complete Unconditional Theorems:**
   - **Lemma 1.2 (`lem:variancelevels`):** `AndersonRandomWaves/Proofs/FrostmanAndDisintegration.lean`
     and `AndersonRandomWaves/Proofs/UnitVarianceDisintegration.lean` (`lemma_1_2_variance_levels`,
     `lemma_1_2_variance_levels_full`, `hasFrostmanBound_map_add`, `hasFrostmanBound_map_add_right`).
   - **Section 1 (Almost-Sure Simple Spectrum):** `AndersonRandomWaves/Proofs/SimpleSpectrum.lean`
     (`ae_simple_spectrum_torusHamiltonian`).
   - **Lemma 2.3 (`lem:boxelim`):** `AndersonRandomWaves/Proofs/WeightedElimination.lean` and
     `AndersonRandomWaves/Proofs/WeightedEliminationFull.lean` (`lemma_2_3_weighted_elimination`).
   - **Sections 2–7 Deterministic & Analytic Cores:** `Sections2to5Cores.lean`,
     `SignCLTAndTransfer.lean`, `LindebergAndRecovery.lean`, `Sec6And7Extensions.lean`,
     `SpectralMeasuresAndPoisson.lean`.

3. **Paper Assembly & Axiom Audit:**
   - `AndersonRandomWaves/Paper/Statements.lean` — deterministic delocalization and the explicitly
     conditional assembly `theorem_1_1_part_i_of_bridges` (zero external steps added as axioms).
   - `AndersonRandomWaves/PrintAxioms.lean` — `#print axioms` audit for all 67 proved theorems
     (standard axioms only).
   - `CLAIM_MAP.tsv` — claim-by-claim mapping from the paper to Lean declarations.
