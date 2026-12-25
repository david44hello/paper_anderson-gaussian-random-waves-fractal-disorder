-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

/-!
# Infinite-Volume Anderson Hamiltonian, Spectral Measures, and Marked Process Objects

Concrete definitions on the infinite lattice `ℤᵈ` and finite periodic tori `Λ_L = (ℤ/Lℤ)ᵈ`
matching Section 1 and Theorem 1.1 of the paper:
- Bounded self-adjoint nearest-neighbor hopping `freeHoppingInf d : Op d` on `ℓ²(ℤᵈ)`
- Bounded diagonal potential operator `potentialOpInf` and infinite-volume Hamiltonian
  `infHamiltonian d lam ω hω : Op d`
- Infinite-volume resolvent `infResolvent` and continuous matrix spectral density `D_{xy}(E)`
- Finite-volume real eigenpairs, unfolded marked point measure `𝒳`, and positive matrix
  spectral measure `𝒴`
- Complete delocalization predicate (overwhelming probability `O_D(N^{-D})`)
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal InnerProductSpace Matrix

variable {d : ℕ}

lemma state_summable_sq (ψ : State d) : Summable fun x : Site d => ‖ψ x‖ ^ 2 := by
  have h2 := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp ψ)
  simpa using h2

lemma state_memℓp_of_le (e : Site d ≃ Site d) (ψ : State d) (g : Site d → ℂ)
    (C : ℝ) (h : ∀ x : Site d, ‖g x‖ ≤ C * ‖ψ (e x)‖) : Memℓp g 2 := by
  refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
  have hs : Summable fun x : Site d => C ^ 2 * ‖ψ (e x)‖ ^ 2 :=
    (e.summable_iff.2 (state_summable_sq ψ)).mul_left (C ^ 2)
  have h3 : Summable fun x : Site d => ‖g x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => by
        calc ‖g x‖ ^ 2 ≤ (C * ‖ψ (e x)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (h x) 2
          _ = C ^ 2 * ‖ψ (e x)‖ ^ 2 := by ring) hs
  simpa using h3

lemma state_norm_sq_eq_tsum (ψ : State d) : ‖ψ‖ ^ 2 = ∑' x : Site d, ‖ψ x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ

lemma state_norm_mk_le (e : Site d ≃ Site d) (ψ : State d) (g : Site d → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ x : Site d, ‖g x‖ ≤ C * ‖ψ (e x)‖) :
    ‖(⟨g, state_memℓp_of_le e ψ g C h⟩ : State d)‖ ≤ C * ‖ψ‖ := by
  have hs : Summable fun x : Site d => C ^ 2 * ‖ψ (e x)‖ ^ 2 :=
    (e.summable_iff.2 (state_summable_sq ψ)).mul_left (C ^ 2)
  have hg : Summable fun x : Site d => ‖g x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => by
        calc ‖g x‖ ^ 2 ≤ (C * ‖ψ (e x)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (h x) 2
          _ = C ^ 2 * ‖ψ (e x)‖ ^ 2 := by ring) hs
  have hsq : ‖(⟨g, state_memℓp_of_le e ψ g C h⟩ : State d)‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2 := by
    rw [state_norm_sq_eq_tsum, mul_pow, state_norm_sq_eq_tsum]
    calc ∑' x : Site d, ‖g x‖ ^ 2
        ≤ ∑' x : Site d, C ^ 2 * ‖ψ (e x)‖ ^ 2 :=
          Summable.tsum_le_tsum (fun x => by
            calc ‖g x‖ ^ 2 ≤ (C * ‖ψ (e x)‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (h x) 2
              _ = C ^ 2 * ‖ψ (e x)‖ ^ 2 := by ring) hg hs
      _ = C ^ 2 * ∑' x : Site d, ‖ψ (e x)‖ ^ 2 := tsum_mul_left
      _ = C ^ 2 * ∑' x : Site d, ‖ψ x‖ ^ 2 := by
            congr 1
            exact e.tsum_eq (fun x : Site d => ‖ψ x‖ ^ 2)
  have h0 : 0 ≤ C * ‖ψ‖ := mul_nonneg hC (norm_nonneg ψ)
  nlinarith [norm_nonneg (⟨g, state_memℓp_of_le e ψ g C h⟩ : State d), h0]

/-- Lattice translation bijection `x ↦ x + step • e_j` on `ℤᵈ`. -/
def siteShiftEquiv (j : Fin d) (step : ℤ) : Site d ≃ Site d where
  toFun x := Function.update x j (x j + step)
  invFun x := Function.update x j (x j - step)
  left_inv x := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  right_inv x := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]

/-- Unit lattice shift operator `(U_{j,s} ψ)(x) = ψ(x + s e_j)` on `ℓ²(ℤᵈ)`. -/
noncomputable def shiftOp (j : Fin d) (step : ℤ) : Op d :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        ⟨fun x => ψ (siteShiftEquiv j step x),
          state_memℓp_of_le (siteShiftEquiv j step) ψ _ 1 (fun x => by simp)⟩
      map_add' := fun ψ₁ ψ₂ => by ext x; rfl
      map_smul' := fun c ψ => by ext x; rfl }
    1
    (fun ψ => state_norm_mk_le (siteShiftEquiv j step) ψ _ 1 zero_le_one (fun x => by simp))

/-- Free nearest-neighbor hopping operator `(H₀ f)(x) = -∑_{y ~ x} f(y)` on `ℓ²(ℤᵈ)`. -/
noncomputable def freeHoppingInf (d : ℕ) : Op d :=
  -(∑ j : Fin d, (shiftOp j 1 + shiftOp j (-1)))

/-- Bounded diagonal potential multiplication operator `(V f)(x) = (lam * ω x) f(x)` on `ℓ²(ℤᵈ)`. -/
noncomputable def potentialOpInf (lam : ℝ) (ω : Site d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hω : ∀ x : Site d, |lam * ω x| ≤ M) : Op d :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        ⟨fun x => ((lam * ω x : ℝ) : ℂ) * ψ x,
          state_memℓp_of_le (Equiv.refl _) ψ _ M (fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hω x) (norm_nonneg _))⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext x
        change ((lam * ω x : ℝ) : ℂ) * (ψ₁ x + ψ₂ x) =
          ((lam * ω x : ℝ) : ℂ) * ψ₁ x + ((lam * ω x : ℝ) : ℂ) * ψ₂ x
        ring
      map_smul' := fun c ψ => by
        ext x
        change ((lam * ω x : ℝ) : ℂ) * (c * ψ x) = c * (((lam * ω x : ℝ) : ℂ) * ψ x)
        ring }
    M
    (fun ψ => state_norm_mk_le (Equiv.refl _) ψ _ M hM (fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hω x) (norm_nonneg _)))

/-- Infinite-volume nearest-neighbor Anderson Hamiltonian `H^∞ = -Δ + λ diag(ω)` on `ℓ²(ℤᵈ)`. -/
noncomputable def infHamiltonian (d : ℕ) (lam : ℝ) (ω : Site d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hω : ∀ x : Site d, |lam * ω x| ≤ M) : Op d :=
  freeHoppingInf d + potentialOpInf lam ω M hM hω

/-- Resolvent `(H - z I)⁻¹` in the Banach algebra `Op d` (via `Ring.inverse`). -/
noncomputable def infResolvent (H : Op d) (z : ℂ) : Op d :=
  Ring.inverse (H - z • (1 : Op d))

/-- Concrete IID infinite-volume disorder product measure `μ^{⊗ ℤᵈ}` on `Site d → ℝ`. -/
noncomputable def infDisorderMeasure (d : ℕ) (μ : Measure ℝ) : Measure (Site d → ℝ) :=
  Measure.infinitePi (fun _ : Site d => μ)

/-- Concrete IID finite-volume torus disorder product measure `μ^{⊗ Λ_L}` on `Torus L d → ℝ`. -/
noncomputable def torusDisorderMeasure (L d : ℕ) [NeZero L] (μ : Measure ℝ) :
    Measure (Torus L d → ℝ) :=
  Measure.pi (fun _ : Torus L d => μ)

/-- For any `FractalDisorderLaw μ S` and coupling `lam : ℝ`, the infinite-volume IID product
measure `infDisorderMeasure d μ` is almost surely uniformly bounded: there exists `M ≥ 0`
such that `∀ᵐ ω ∂(infDisorderMeasure d μ), ∀ x : Site d, |lam * ω x| ≤ M`. -/
theorem ae_bdd_of_fractalDisorderLaw_inf (d : ℕ) {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) (lam : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ ω ∂(infDisorderMeasure d μ), ∀ x : Site d, |lam * ω x| ≤ M := by
  haveI : IsProbabilityMeasure μ := h.prob
  obtain ⟨R, hR⟩ := h.compact_supp.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max R 0
  refine ⟨|lam| * R₀, by positivity, ?_⟩
  rw [ae_all_iff]
  intro x
  have hmp := measurePreserving_eval_infinitePi (fun _ : Site d => μ) x
  have hS_ae : ∀ᵐ y ∂μ, y ∈ S := by
    rw [ae_iff]
    exact h.ae_mem
  have hcoord : ∀ᵐ ω ∂(infDisorderMeasure d μ), ω x ∈ S := by
    have hmap : ((infDisorderMeasure d μ).map (Function.eval x)) Sᶜ = 0 := by
      unfold infDisorderMeasure
      rw [hmp.map_eq]
      exact h.ae_mem
    have hmeas : Measurable (Function.eval x : (Site d → ℝ) → ℝ) := measurable_pi_apply x
    rw [Measure.map_apply hmeas h.compact_supp.isClosed.measurableSet.compl] at hmap
    rw [ae_iff]
    exact hmap
  filter_upwards [hcoord] with ω hωx
  have hbx := hR hωx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hbx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (le_trans hbx (le_max_left R 0)) (abs_nonneg lam)

/-- Symmetry of the lattice shift pair `shiftOp j 1 + shiftOp j (-1)` on `ℓ²(ℤᵈ)`. -/
private lemma shiftPair_isSymmetric (j : Fin d) :
    ((shiftOp j 1 + shiftOp j (-1) : Op d) : State d →ₗ[ℂ] State d).IsSymmetric := by
  intro ψ φ
  have hpair : ∀ (s : ℤ) (a b : State d),
      inner ℂ (shiftOp j s a) b = inner ℂ a (shiftOp j (-s) b) := by
    intro s a b
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    change ∑' x : Site d, inner ℂ (a (siteShiftEquiv j s x)) (b x) =
      ∑' x : Site d, inner ℂ (a x) (b (siteShiftEquiv j (-s) x))
    have heq := (siteShiftEquiv j s).tsum_eq (fun x : Site d =>
      inner ℂ (a x) (b (siteShiftEquiv j (-s) x)))
    rw [← heq]
    refine tsum_congr fun x => ?_
    have hinv : siteShiftEquiv j (-s) (siteShiftEquiv j s x) = x := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [siteShiftEquiv]
      · simp [siteShiftEquiv, hk]
    rw [hinv]
  change inner ℂ (shiftOp j 1 ψ + shiftOp j (-1) ψ) φ =
    inner ℂ ψ (shiftOp j 1 φ + shiftOp j (-1) φ)
  rw [inner_add_left, inner_add_right, hpair 1 ψ φ, hpair (-1) ψ φ, neg_neg, add_comm]

/-- The infinite-volume Anderson Hamiltonian `infHamiltonian d lam ω M hM hω` is self-adjoint
in the C*-algebra `Op d = State d →L[ℂ] State d`. -/
theorem infHamiltonian_isSelfAdjoint (d : ℕ) (lam : ℝ) (ω : Site d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hω : ∀ x : Site d, |lam * ω x| ≤ M) :
    IsSelfAdjoint (infHamiltonian d lam ω M hM hω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change inner ℂ (freeHoppingInf d ψ + potentialOpInf lam ω M hM hω ψ) φ =
    inner ℂ ψ (freeHoppingInf d φ + potentialOpInf lam ω M hM hω φ)
  rw [inner_add_left, inner_add_right]
  congr 1
  · unfold freeHoppingInf
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
      inner_neg_left, inner_neg_right, sum_inner, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => shiftPair_isSymmetric j ψ φ
  · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x => ?_
    change inner ℂ (((lam * ω x : ℝ) : ℂ) * ψ x) (φ x) =
      inner ℂ (ψ x) (((lam * ω x : ℝ) : ℂ) * φ x)
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

/-- Invertibility of `H^∞ - z I` in `Op d` for every nonreal spectral parameter `z.im ≠ 0`. -/
theorem infHamiltonian_sub_z_isUnit (d : ℕ) (lam : ℝ) (ω : Site d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hω : ∀ x : Site d, |lam * ω x| ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (infHamiltonian d lam ω M hM hω - z • (1 : Op d)) := by
  have hsa := infHamiltonian_isSelfAdjoint d lam ω M hM hω
  have hnotmem : z ∉ spectrum ℂ (infHamiltonian d lam ω M hM hω) := fun hmem =>
    hz (hsa.im_eq_zero_of_mem_spectrum hmem)
  have hres : IsUnit (algebraMap ℂ (Op d) z - infHamiltonian d lam ω M hM hω) :=
    (spectrum.notMem_iff.mp hnotmem)
  have hneg : infHamiltonian d lam ω M hM hω - z • (1 : Op d) =
      -(algebraMap ℂ (Op d) z - infHamiltonian d lam ω M hM hω) := by
    rw [Algebra.algebraMap_eq_smul_one]
    abel
  rw [hneg]
  exact hres.neg

/-- Boundary-value matrix spectral density `D_{xy}(E) = π⁻¹ lim_{η ↓ 0} Im (H^∞ - E - i η)⁻¹_{xy}`
on an interval `I ⊆ ℝ` (Theorem 1.1(i)). -/
def HasContinuousMatrixSpectralDensity (H : Op d) (I : Set ℝ)
    (D : Site d → Site d → ℝ → ℝ) : Prop :=
  (∀ x y : Site d, ContinuousOn (D x y) I) ∧
  (∀ x y : Site d, ∀ E ∈ I,
    Tendsto
      (fun η : ℝ =>
        Real.pi⁻¹ * (inner ℂ (delta x) (infResolvent H ((E : ℂ) + (η : ℂ) * Complex.I) (delta y))).im)
      (𝓝[>] 0) (nhds (D x y E)))

/-- Purely absolutely continuous spectrum on `I` with continuous matrix spectral density `D_{xy}(E)`:
extends `HasContinuousMatrixSpectralDensity` with Jordan-decomposed finite Borel spectral measures
`ν_pos x y, ν_neg x y : Measure ℝ` (so `ν_{xy} = ν_pos x y - ν_neg x y`) uniquely identified by
the resolvent/Stieltjes transform identity
`⟨δ_x, (H - z)⁻¹ δ_y⟩ = ∫ (E - z)⁻¹ dν_pos_{xy}(E) - ∫ (E - z)⁻¹ dν_neg_{xy}(E)` for all `z.im ≠ 0`,
with Radon–Nikodym density `D_{xy}(E)` on every Borel subset `B ⊆ I`, and zero spectral mass
on every Lebesgue-null Borel subset `B ⊆ I` (purely AC spectrum on `I`). -/
def HasPurelyACMatrixSpectralDensity (H : Op d) (I : Set ℝ)
    (D : Site d → Site d → ℝ → ℝ) : Prop :=
  HasContinuousMatrixSpectralDensity H I D ∧
  ∃ ν_pos ν_neg : Site d → Site d → Measure ℝ,
    (∀ x y : Site d, IsFiniteMeasure (ν_pos x y) ∧ IsFiniteMeasure (ν_neg x y)) ∧
    (∀ x y : Site d, ∀ z : ℂ, z.im ≠ 0 →
      inner ℂ (delta x) (infResolvent H z (delta y)) =
        (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂(ν_pos x y)) -
        (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂(ν_neg x y))) ∧
    (∀ x y : Site d, ∀ B ⊆ I, MeasurableSet B →
      (ν_pos x y B).toReal - (ν_neg x y B).toReal = ∫ E in B, D x y E) ∧
    (∀ x y : Site d, ∀ B ⊆ I, MeasurableSet B → volume B = 0 →
      ν_pos x y B = 0 ∧ ν_neg x y B = 0)

/-- Overwhelming probability for a sequence of events `A_L` on volume `N = L^d`:
for every fixed `D > 0`, there exists `C > 0` such that `P_L (A_Lᶜ) ≤ ENNReal.ofReal (C * (L^d)^{-D})`
for all `L ≥ 1`. Formulated directly in `ℝ≥0∞` to prevent infinite-mass `.toReal = 0` vacuity. -/
def WithOverwhelmingProb {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    (P : ∀ L, Measure (Ω L)) (d : ℕ) (A : ∀ L, Set (Ω L)) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    (P L) (A L)ᶜ ≤ ENNReal.ofReal (C * ((L ^ d : ℕ) : ℝ) ^ (-D))

/-- Finite-volume complete delocalization event on `Λ_L` for an interval `I` and exponent `ε > 0`:
every normalized eigenvector `ψ` of `H_L(ω)` with eigenvalue `E_j ∈ I` satisfies
`max_x |ψ(x)| ≤ (L^d)^{-1/2 + ε}` (Theorem 1.1(i)). -/
def DelocalizationEvent (L d : ℕ) [NeZero L] (lam : ℝ) (I : Set ℝ) (ε : ℝ) :
    Set (Torus L d → ℝ) :=
  {ω | ∀ (E_j : ℝ) (ψ : Torus L d → ℝ),
    E_j ∈ I →
    torusHamiltonian L d lam ω *ᵥ ψ = E_j • ψ →
    (∑ x : Torus L d, (ψ x) ^ 2) = 1 →
    ∀ x : Torus L d, |ψ x| ≤ ((L ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε)}

/-- Unfolded scalar counting functional `∫ f(u) d𝒳(u) = ∑_j f(N ρ (E_j - E))` for a finite-volume
spectrum `eigs : Fin N → ℝ` (Section 7). -/
def unfoldedScalarTest {N : ℕ} (eigs : Fin N → ℝ) (ρ E : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, f ((N : ℝ) * ρ * (eigs j - E))

/-- Unfolded positive matrix-valued spectral weight test
`∫ f(u) d𝒴_{x,k}(u) = N ∑_j ψ_j(x) ψ_j(k) f(N ρ (E_j - E))` (Section 7). -/
def unfoldedMatrixTest {N : ℕ} {F : Type*} (eigs : Fin N → ℝ) (vecs : Fin N → F → ℝ)
    (ρ E : ℝ) (f : ℝ → ℝ) (x k : F) : ℝ :=
  (N : ℝ) * ∑ j : Fin N, vecs j x * vecs j k * f ((N : ℝ) * ρ * (eigs j - E))

end AndersonRandomWaves
