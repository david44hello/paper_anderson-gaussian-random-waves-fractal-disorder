-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import AndersonRandomWaves.Defs.InfiniteModel
public import AndersonRandomWaves.Defs.Witness
public import AndersonRandomWaves.Proofs.FrostmanAndDisintegration
public import AndersonRandomWaves.Proofs.WeightedElimination
public import AndersonRandomWaves.Proofs.SignCLTAndTransfer
public import AndersonRandomWaves.Proofs.LindebergAndRecovery
public import AndersonRandomWaves.Proofs.Sections2to5Cores
public import AndersonRandomWaves.Proofs.Sec6And7Extensions
public import AndersonRandomWaves.Proofs.SpectralMeasuresAndPoisson

/-!
# Paper Statements and Assembly

Maps the formal declarations of `AndersonRandomWaves` to the numbered results of the paper
(*Gaussian Random Waves and Random-Matrix Energy Levels Survive Fractal Disorder in 3D+
Anderson Models*, v1).

- **Unconditional proved results (standard axioms only, no open proofs):**
  - Non-vacuity witnesses (`uniformStd_fractalDisorderLaw`, `uniformStd_hasFrostmanBound`)
  - Infinite-volume operator properties (`ae_bdd_of_fractalDisorderLaw_inf`,
    `infHamiltonian_isSelfAdjoint`, `infHamiltonian_sub_z_isUnit`)
  - Lemma 1.2 (`lem:variancelevels`): Frostman bound, non-atomicity, law of total variance,
    barycenter variance splitting, increment moments, and scaling of variance-level disintegrations
    (unit-scale existence completion tracked in `UnitVarianceDisintegration.lean`)
  - Lemma 2.3 (`lem:boxelim`): deterministic Schur pivoting, weighted minor pivot bound,
    fractional-linear superlevel cover, 1D Frostman `p`-moment bound, and rounding mesh
    (full multi-variable elimination induction tracked in `WeightedEliminationFull.lean`)
  - Deterministic resolvent-to-delocalization deduction (`theorem_1_1_delocalization_of_resolvent_bound`)
  - Sections 2–7 deterministic & elementary probabilistic cores (`SignCLTAndTransfer`,
    `LindebergAndRecovery`, `Sections2to5Cores`, `Sec6And7Extensions`,
    `SpectralMeasuresAndPoisson`)

- **Remaining stochastic bridge (`Theorem1_1_PartI_Bridges`):**
  Explicitly typed hypotheses on the genuine IID product measures `infDisorderMeasure d μ` and
  `torusDisorderMeasure L d μ` with the full model hypotheses (`d ≥ 3`, `FractalDisorderLaw μ S`,
  compact `I ⊆ (-2d, 2d)`), weak-disorder quantifier (`∃ lam₀ > 0, ∀ lam ∈ (0, lam₀)`),
  almost-sure boundedness witness, and purely AC matrix spectral density. No `axiom` is declared.
-/

@[expose] public section

namespace AndersonRandomWaves.Paper

open MeasureTheory Filter Topology BigOperators Matrix
open scoped ENNReal

/-- **Theorem 1.1(i) — Finite-volume complete delocalization from uniform local resolvent bound
(Proposition 3.1 → Theorem 1.1(i) delocalization clause):**
On any periodic torus `Λ_L = (ℤ/Lℤ)^d` (`L ≥ 1`, `N = L^d`), if for a fixed `ε > 0` and
`y = N^{-1 + ε}` (so `y > 0`) the diagonal resolvent satisfies `(R(E_j + i y)_{xx}).im ≤ N^{ε}`
uniformly for all `E_j ∈ I` and `x ∈ Λ_L`, then every normalized eigenvector `ψ` of
`torusHamiltonian L d lam ω` with eigenvalue `E_j ∈ I` satisfies
`|ψ x| ≤ N^{-1/2 + ε}` for all `x ∈ Λ_L`.
Proved unconditionally from `delocalization_from_resolvent_imag`. -/
theorem theorem_1_1_delocalization_of_resolvent_bound {L d : ℕ} [NeZero L]
    (lam : ℝ) (ω : Torus L d → ℝ) (I : Set ℝ) (ε : ℝ)
    (hres : ∀ E_j ∈ I, ∀ x : Torus L d,
      let N : ℝ := ((L ^ d : ℕ) : ℝ)
      let y : ℝ := N ^ (-(1 : ℝ) + ε)
      (torusResolvent L d lam ω ((E_j : ℂ) + (y : ℂ) * Complex.I) x x).im ≤ N ^ ε) :
    ω ∈ DelocalizationEvent L d lam I ε := by
  intro E_j ψ hE heig hnorm x
  let N : ℝ := ((L ^ d : ℕ) : ℝ)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN_pos : (0 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast pow_pos hL_pos d
  let y : ℝ := N ^ (-(1 : ℝ) + ε)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hN_pos _
  have hdeloc := delocalization_from_resolvent_imag
    (torusHamiltonian L d lam ω) (torusHamiltonian_isSymm L d lam ω)
    E_j ψ heig hnorm y hy_pos x
  have him_le : (torusResolvent L d lam ω ((E_j : ℂ) + (y : ℂ) * Complex.I) x x).im ≤ N ^ ε :=
    hres E_j hE x
  have hsq_le : (ψ x) ^ 2 ≤ (N ^ (-(1 / 2 : ℝ) + ε)) ^ 2 := by
    calc (ψ x) ^ 2
        ≤ y * (torusResolvent L d lam ω ((E_j : ℂ) + (y : ℂ) * Complex.I) x x).im := hdeloc
      _ ≤ y * N ^ ε := mul_le_mul_of_nonneg_left him_le hy_pos.le
      _ = N ^ (-(1 : ℝ) + ε + ε) := by
            dsimp [y]
            rw [← Real.rpow_add hN_pos]
      _ = (N ^ (-(1 / 2 : ℝ) + ε)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
            congr 1
            ring
  have hrhs_nonneg : 0 ≤ N ^ (-(1 / 2 : ℝ) + ε) := Real.rpow_nonneg hN_pos.le _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nonneg]
  exact Real.sqrt_le_sqrt hsq_le

/-- Explicit stochastic bridge hypotheses for **Theorem 1.1(i)** on the actual IID
disorder product laws `infDisorderMeasure d μ` and `torusDisorderMeasure L d μ`:
quantifies the small-coupling threshold `lam₀ > 0` depending on `(d, μ, S, I)`, provides an
existential almost-sure uniform potential bound `M ≥ 0` (closing any vacuity loophole),
and asserts purely AC matrix spectral density on `I` together with the uniform finite-volume
local resolvent law at height `y = N^{-1+ε}`. -/
structure Theorem1_1_PartI_Bridges (d : ℕ) (μ : Measure ℝ) (S I : Set ℝ)
    (hd : 3 ≤ d) (hμ : FractalDisorderLaw μ S)
    (hI_compact : IsCompact I)
    (hI_bulk : I ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) : Type where
  /-- Small-coupling threshold `lam₀ > 0` (depending on `d, μ, S, I`). -/
  lam0 : ℝ
  lam0_pos : 0 < lam0
  /-- Almost sure purely AC matrix spectral density `D_{xy}(E)` on `I` for `H^∞` at every
  `0 < lam < lam₀`, with continuous strictly positive density of states `ρ_λ(E) = 𝔼 D_{00}(E)`. -/
  ae_purely_ac_density :
    ∀ {lam : ℝ}, 0 < lam → lam < lam0 →
      ∃ (M : ℝ) (hM : 0 ≤ M) (D : (Site d → ℝ) → Site d → Site d → ℝ → ℝ),
        (∀ᵐ ω ∂(infDisorderMeasure d μ),
          ∃ hω : ∀ x : Site d, |lam * ω x| ≤ M,
            HasPurelyACMatrixSpectralDensity (infHamiltonian d lam ω M hM hω) I (D ω)) ∧
        (ContinuousOn (fun E => ∫ ω, D ω 0 0 E ∂(infDisorderMeasure d μ)) I ∧
          ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
            ∀ E ∈ I,
              c_lo ≤ (∫ ω, D ω 0 0 E ∂(infDisorderMeasure d μ)) ∧
              (∫ ω, D ω 0 0 E ∂(infDisorderMeasure d μ)) ≤ c_hi)
  /-- Overwhelming-probability uniform diagonal resolvent bound at height `y = N^{-1+ε}`
  under the actual finite-volume IID product law `torusDisorderMeasure L d μ`. -/
  local_resolvent_bound :
    ∀ {lam : ℝ}, 0 < lam → lam < lam0 →
      ∀ ε : ℝ, 0 < ε →
        ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 1 ≤ L →
          (torusDisorderMeasure L d μ) {ω | ∀ E_j ∈ I, ∀ x : Torus L d,
            let N : ℝ := ((L ^ d : ℕ) : ℝ)
            let y : ℝ := N ^ (-(1 : ℝ) + ε)
            (torusResolvent L d lam ω ((E_j : ℂ) + (y : ℂ) * Complex.I) x x).im ≤ N ^ ε}ᶜ ≤
            ENNReal.ofReal (C * ((L ^ d : ℕ) : ℝ) ^ (-D))

/-- **Theorem 1.1(i)** (conditional assembly from `Theorem1_1_PartI_Bridges` on the genuine
IID disorder product laws `infDisorderMeasure d μ` and `torusDisorderMeasure L d μ`):
for `d ≥ 3`, any `FractalDisorderLaw μ S`, and any compact bulk interval `I ⊆ (-2d, 2d)`,
there exists `lam₀ > 0` such that for every `lam ∈ (0, lam₀)`:
1. Almost surely `H^∞` is uniformly bounded and has purely AC spectrum on `I` with continuous
   matrix spectral density `D_{xy}(E)` and continuous strictly positive density of states
   `ρ_λ(E) = 𝔼 D_{00}(E)`.
2. For every `ε > 0`, finite-volume complete delocalization `DelocalizationEvent L d lam I ε`
   holds with overwhelming probability `O_D((L^d)^{-D})` under `torusDisorderMeasure L d μ`. -/
theorem theorem_1_1_part_i_of_bridges {d : ℕ} {μ : Measure ℝ} {S I : Set ℝ}
    (hd : 3 ≤ d) (hμ : FractalDisorderLaw μ S)
    (hI_compact : IsCompact I)
    (hI_bulk : I ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hB : Theorem1_1_PartI_Bridges d μ S I hd hμ hI_compact hI_bulk) :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ {lam : ℝ}, 0 < lam → lam < lam0 →
        (∃ (M : ℝ) (hM : 0 ≤ M) (D : (Site d → ℝ) → Site d → Site d → ℝ → ℝ),
          (∀ᵐ ω ∂(infDisorderMeasure d μ),
            ∃ hω : ∀ x : Site d, |lam * ω x| ≤ M,
              HasPurelyACMatrixSpectralDensity (infHamiltonian d lam ω M hM hω) I (D ω)) ∧
          ContinuousOn (fun E => ∫ ω, D ω 0 0 E ∂(infDisorderMeasure d μ)) I ∧
          ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
            ∀ E ∈ I,
              c_lo ≤ (∫ ω, D ω 0 0 E ∂(infDisorderMeasure d μ)) ∧
              (∫ ω, D ω 0 0 E ∂(infDisorderMeasure d μ)) ≤ c_hi) ∧
        (∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 1 ≤ L →
          (torusDisorderMeasure L d μ) (DelocalizationEvent L d lam I ε)ᶜ ≤
            ENNReal.ofReal (C * ((L ^ d : ℕ) : ℝ) ^ (-D))) := by
  refine ⟨hB.lam0, hB.lam0_pos, fun {lam} hlam0 hlam1 => ?_⟩
  refine ⟨hB.ae_purely_ac_density hlam0 hlam1, ?_⟩
  intro ε hε D hD
  obtain ⟨C, hC, hbound⟩ := hB.local_resolvent_bound hlam0 hlam1 ε hε D hD
  refine ⟨C, hC, fun L _ hL => ?_⟩
  have hsub : (DelocalizationEvent L d lam I ε)ᶜ ⊆
      {ω : Torus L d → ℝ | ∀ E_j ∈ I, ∀ x : Torus L d,
        let N : ℝ := ((L ^ d : ℕ) : ℝ)
        let y : ℝ := N ^ (-(1 : ℝ) + ε)
        (torusResolvent L d lam ω ((E_j : ℂ) + (y : ℂ) * Complex.I) x x).im ≤ N ^ ε}ᶜ := by
    intro ω hω hgood
    exact hω (theorem_1_1_delocalization_of_resolvent_bound lam ω I ε hgood)
  exact le_trans (measure_mono hsub) (hbound L hL)

end AndersonRandomWaves.Paper
