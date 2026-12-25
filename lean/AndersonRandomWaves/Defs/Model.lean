-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concrete Definitions for Anderson Random Waves with Fractal Disorder

All core definitions on the paper's actual mathematical objects:
- Periodic torus `Λ_L = (ℤ/Lℤ)^d` and infinite lattice `ℤ^d` with nearest-neighbor hopping
- Finite-volume real symmetric Anderson Hamiltonian `H_L(ω)` and complex resolvent
- Doubling probability measures on compact uniformly perfect supports (`FractalDisorderLaw`)
- Frostman interval-mass power bounds (`HasFrostmanBound`)
- Finite-branching variance-level disintegration filtrations (`VarianceLevelDisintegration`)
- Rademacher coordinate signs, rank-one outer products, Poisson kernel, and fourth-order tensor
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Matrix

/-- Infinite integer lattice `ℤᵈ`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Periodic discrete torus `Λ_L = (ℤ/Lℤ)ᵈ`. -/
abbrev Torus (L d : ℕ) := Fin d → ZMod L

/-- The Hilbert space `ℓ²(ℤᵈ)`. -/
noncomputable abbrev State (d : ℕ) := lp (fun _ : Site d => ℂ) 2

/-- Bounded linear operators on `ℓ²(ℤᵈ)`. -/
noncomputable abbrev Op (d : ℕ) := State d →L[ℂ] State d

/-- Standard basis vector `δ_x` at site `x ∈ ℤᵈ`. -/
noncomputable def delta {d : ℕ} (x : Site d) : State d := lp.single 2 x (1 : ℂ)

/-- Nearest-neighbor hopping matrix `(-Δ f)(x) = -∑_{y ~ x} f(y)` on `Λ_L = (ℤ/Lℤ)ᵈ`. -/
def torusHopping (L d : ℕ) : Matrix (Torus L d) (Torus L d) ℝ :=
  Matrix.of fun x y =>
    -(∑ k : Fin d,
      ((if x = Function.update y k (y k + 1) then (1 : ℝ) else 0) +
       (if x = Function.update y k (y k - 1) then (1 : ℝ) else 0)))

/-- Finite-volume Anderson Hamiltonian `H = -Δ + λ diag(ω)` on `Λ_L = (ℤ/Lℤ)ᵈ`. -/
def torusHamiltonian (L d : ℕ) (lam : ℝ) (ω : Torus L d → ℝ) :
    Matrix (Torus L d) (Torus L d) ℝ :=
  torusHopping L d + Matrix.diagonal (fun x => lam * ω x)

/-- Complex-valued finite-volume Anderson Hamiltonian on `Λ_L`. -/
noncomputable def torusHamiltonianC (L d : ℕ) (lam : ℝ) (ω : Torus L d → ℝ) :
    Matrix (Torus L d) (Torus L d) ℂ :=
  (torusHamiltonian L d lam ω).map (algebraMap ℝ ℂ)

/-- Complex resolvent `R(z) = (H - z I)⁻¹` on `Λ_L`. -/
noncomputable def torusResolvent (L d : ℕ) [NeZero L] (lam : ℝ) (ω : Torus L d → ℝ) (z : ℂ) :
    Matrix (Torus L d) (Torus L d) ℂ :=
  (torusHamiltonianC L d lam ω - z • (1 : Matrix (Torus L d) (Torus L d) ℂ))⁻¹

/-- Translation action `x ↦ x + a` on the periodic torus `Λ_L`. -/
def torusShift {L d : ℕ} (a : Torus L d) (x : Torus L d) : Torus L d := x + a

lemma eq_update_add_one_iff {L d : ℕ} (x y : Torus L d) (k : Fin d) :
    x = Function.update y k (y k + 1) ↔ y = Function.update x k (x k - 1) := by
  constructor
  · intro h
    funext j
    by_cases hj : j = k
    · subst hj
      have hjk := congrFun h j
      simp only [Function.update_self] at hjk
      rw [Function.update_self, hjk]
      ring
    · have hjk := congrFun h j
      simp only [Function.update_of_ne hj] at hjk
      rw [Function.update_of_ne hj, hjk]
  · intro h
    funext j
    by_cases hj : j = k
    · subst hj
      have hjk := congrFun h j
      simp only [Function.update_self] at hjk
      rw [Function.update_self, hjk]
      ring
    · have hjk := congrFun h j
      simp only [Function.update_of_ne hj] at hjk
      rw [Function.update_of_ne hj, hjk]

lemma torusHopping_isSymm (L d : ℕ) : (torusHopping L d).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, torusHopping, Matrix.of_apply, neg_inj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := eq_update_add_one_iff y x k
  have h2 := eq_update_add_one_iff x y k
  rw [add_comm]
  congr 1
  · exact if_congr h2.symm rfl rfl
  · exact if_congr h1 rfl rfl

lemma torusHamiltonian_isSymm (L d : ℕ) (lam : ℝ) (ω : Torus L d → ℝ) :
    (torusHamiltonian L d lam ω).IsSymm := by
  unfold torusHamiltonian
  exact (torusHopping_isSymm L d).add (Matrix.isSymm_diagonal _)

/-- Doubling condition for a measure `μ` on a set `S ⊆ ℝ`:
`μ(B(x, 2r)) ≤ C μ(B(x, r))` for all `x ∈ S` and `r > 0`. -/
def IsDoublingOn (μ : Measure ℝ) (S : Set ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r →
    μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * μ (Metric.ball x r)

/-- Uniform perfection of a set `S ⊆ ℝ`: there exists `ε ∈ (0, 1)` such that
`B(x, r) \ B(x, ε r)` meets `S` whenever `x ∈ S` and `0 < r < diam S`. -/
def IsUniformlyPerfect (S : Set ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < Metric.diam S →
    ((Metric.ball x r \ Metric.ball x (ε * r)) ∩ S).Nonempty

/-- A standardized site disorder law `μ` with compact uniformly perfect support `S`
of positive diameter, doubling on `S`, mean zero, and variance one (Section 1 of the paper). -/
structure FractalDisorderLaw (μ : Measure ℝ) (S : Set ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  compact_supp : IsCompact S
  diam_pos : 0 < Metric.diam S
  ae_mem : μ Sᶜ = 0
  pos_on_supp : ∀ x ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r)
  doubling : ∃ C : ℝ, IsDoublingOn μ S C
  uniformly_perfect : ∃ ε : ℝ, IsUniformlyPerfect S ε
  mean_zero : (∫ x : ℝ, x ∂μ) = 0
  var_one : (∫ x : ℝ, x ^ 2 ∂μ) = 1

/-- Uniform Frostman interval-mass power bound: `μ(closedBall a u) ≤ ENNReal.ofReal (C_F * u^{α_F})`
for all `a ∈ ℝ` and `u > 0`, with `0 < α_F ≤ 1` (Lemma 1.2 & eq. (2.3)). Formulated directly in
`ℝ≥0∞` so an infinite-mass measure cannot vacuously pass via `(⊤ : ℝ≥0∞).toReal = 0`. -/
def HasFrostmanBound (μ : Measure ℝ) (C_F α_F : ℝ) : Prop :=
  0 < C_F ∧ 0 < α_F ∧ α_F ≤ 1 ∧ ∀ a : ℝ, ∀ u : ℝ, 0 < u →
    μ (Metric.closedBall a u) ≤ ENNReal.ofReal (C_F * u ^ α_F)

/-- Finite-branching variance-level disintegration of a probability measure `μV` on `ℝ`
at deterministic variance targets `σ_k = lam^2 * 4^{-k}` (Lemma 1.2). -/
structure VarianceLevelDisintegration (μV : Measure ℝ) (lam C : ℝ) where
  /-- Number of finite histories at level `k` (with `m 0 = 1`). -/
  m : ℕ → ℕ
  m_zero : m 0 = 1
  /-- Parent history map from level `k + 1` to level `k`. -/
  parent : ∀ k : ℕ, Fin (m (k + 1)) → Fin (m k)
  /-- Probability weight of each history at level `k`. -/
  weight : ∀ k : ℕ, Fin (m k) → ℝ
  weight_nonneg : ∀ k i, 0 ≤ weight k i
  weight_sum_one : ∀ k, (∑ i : Fin (m k), weight k i) = 1
  weight_refine : ∀ k (p : Fin (m k)),
    (∑ c ∈ Finset.univ.filter (fun c => parent k c = p), weight (k + 1) c) = weight k p
  /-- Conditional probability law of `V` given history `i` at level `k`. -/
  condLaw : ∀ k : ℕ, Fin (m k) → Measure ℝ
  condLaw_prob : ∀ k i, IsProbabilityMeasure (condLaw k i)
  /-- Exact disintegration at level `0` and every refinement step. -/
  disint_zero : ∀ i : Fin (m 0), condLaw 0 i = μV
  disint_refine : ∀ k (p : Fin (m k)),
    (∑ c ∈ Finset.univ.filter (fun c => parent k c = p),
      ENNReal.ofReal (weight (k + 1) c) • condLaw (k + 1) c) =
      ENNReal.ofReal (weight k p) • condLaw k p
  /-- Conditional mean `U_k(i) = E[V | F_k = i]`. -/
  condMean : ∀ k : ℕ, Fin (m k) → ℝ := fun k i => ∫ x : ℝ, x ∂(condLaw k i)
  condMean_eq : ∀ k i, condMean k i = ∫ x : ℝ, x ∂(condLaw k i)
  /-- Exact conditional variance `Var(V | F_k = i) = lam^2 * 4^{-k}` on positive-weight branches. -/
  condVar_eq : ∀ k i, 0 < weight k i →
    (∫ x : ℝ, (x - condMean k i) ^ 2 ∂(condLaw k i)) = lam ^ 2 * ((4 : ℝ)⁻¹) ^ k
  /-- Uniform a.s. residual bound `|V - U_k| ≤ C * √(lam^2 * 4^{-k})` on positive-weight branches. -/
  residual_bound : ∀ k i, 0 < weight k i →
    ∀ᵐ x ∂(condLaw k i), |x - condMean k i| ≤ C * Real.sqrt (lam ^ 2 * ((4 : ℝ)⁻¹) ^ k)

/-- Rademacher sign configuration `ε ∈ {±1}^n` represented by `Fin n → Bool`. -/
abbrev RademacherSign (n : ℕ) := Fin n → Bool

/-- Sign value `±1 : ℝ` of a Boolean coordinate. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform average over all `2^n` Rademacher sign configurations. -/
noncomputable def rademacherExpect {n : ℕ} (f : RademacherSign n → ℝ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ n * ∑ ε : RademacherSign n, f ε

/-- Complex-valued uniform average over all `2^n` Rademacher sign configurations. -/
noncomputable def rademacherExpectC {n : ℕ} (f : RademacherSign n → ℂ) : ℂ :=
  (((2 : ℝ)⁻¹) ^ n : ℂ) * ∑ ε : RademacherSign n, f ε

/-- Poisson kernel `p_b(s) = b / (π (s^2 + b^2))` for `b > 0` (Section 7). -/
noncomputable def poissonKernel (b s : ℝ) : ℝ :=
  b / (Real.pi * (s ^ 2 + b ^ 2))

/-- Symmetric rank-one outer product `v vᵀ` for a real vector `v : F → ℝ` (Section 7). -/
def outerSelf {F : Type*} (v : F → ℝ) : Matrix F F ℝ :=
  Matrix.of fun i j => v i * v j

/-- Fourth-order relative covariance contraction `V(V)` in the site basis (Section 4.3):
`N^2 ∑_{i,j} V_{ij}^4 - 6 c_N N ∑_i (V^2)_{ii}^2 + 3 c_N^2 (Tr V^2)^2 + 6 c_N^2 Tr V^4`. -/
def fourthOrderTensorSite {ι : Type*} [Fintype ι] (N : ℝ) (cN : ℝ) (V : Matrix ι ι ℝ) : ℝ :=
  N ^ 2 * (∑ i : ι, ∑ j : ι, (V i j) ^ 4)
    - 6 * cN * N * (∑ i : ι, ((V * V) i i) ^ 2)
    + 3 * cN ^ 2 * (Matrix.trace (V * V)) ^ 2
    + 6 * cN ^ 2 * Matrix.trace (V * V * V * V)

end AndersonRandomWaves
