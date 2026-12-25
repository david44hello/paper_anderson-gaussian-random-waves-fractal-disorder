-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import AndersonRandomWaves.Defs.InfiniteModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Spectral Resolvent Representation, Height Reduction, Poisson Convolution, and Log-Det Monotonicity

Proves concrete, unconditional theorems from Proposition 2.4, Section 6.1, and Section 7 of the paper:
1. `height_reduction_ratio_le` (Section 7): `(x^2 + y^2) / (x^2 + η^2) ≤ (y / η)^2` for `0 < η ≤ y`.
2. `resolvent_eigenbasis_formula` (Section 7): explicit spectral representation of
   `(U * diag(E) * Uᵀ - (u + i y) I)⁻¹` and its imaginary part & trace for orthogonal `U`.
3. `resolvent_height_reduction_bounds` (Section 7):
   for `0 < η ≤ y`, both `‖R(u + i η) x k - R(u + i y) x k‖` and `|(R(u + i η) x k).im|` are
   bounded by `(y / η) * √((R(u + i y) x x).im * (R(u + i y) k k).im)`.
4. `smoothed_resolvent_eq_poisson_sum` (Section 7): exact identity connecting the smoothed
   resolvent integrals `(π N ρ)⁻¹ ∫ f(u) Im Tr R(z(u)) du` and `(π ρ)⁻¹ ∫ f(u) Im R_{xk}(z(u)) du`
   to the Poisson-convolved unfolded eigenvalue and eigenvector-outer-product sums.
5. `prop_2_4_logdet_drop_monotone_1d` (Proposition 2.4): monotonicity of the 1D log-det drop
   `L_f(b) - L_f(c)` in `f ≥ 0` for `b < c`.
6. `section_6_1_flat_vector_split` (Section 6.1): decomposition of any vector `v : Fin n → ℝ`
   (`n ≥ 1`) as `v = v₁ - v₂` with `‖v₁‖₂ ≥ 1`, `‖v₂‖₂ ≥ 1`, and controlled max-norm.
-/

@[expose] public section

namespace AndersonRandomWaves

open Matrix MeasureTheory BigOperators Finset
open scoped ComplexOrder

/-- Section 7 elementary height-reduction inequality:
for `0 < η ≤ y` and every `x : ℝ`, `(x^2 + y^2) / (x^2 + η^2) ≤ (y / η)^2`. -/
theorem height_reduction_ratio_le (x η y : ℝ) (hη : 0 < η) (hηy : η ≤ y) :
    (x ^ 2 + y ^ 2) / (x ^ 2 + η ^ 2) ≤ (y / η) ^ 2 := by
  have hden : 0 < x ^ 2 + η ^ 2 := by positivity
  rw [div_pow, div_le_div_iff₀ hden (sq_pos_of_pos hη)]
  have hsq : η ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hηy
  nlinarith [sq_nonneg x]

private lemma inv_sub_complex_im_and_normSq (e u y : ℝ) :
    let w : ℂ := ((e : ℂ) - ((u : ℂ) + (y : ℂ) * Complex.I))
    (w⁻¹).im = y / ((e - u) ^ 2 + y ^ 2) ∧
    Complex.normSq (w⁻¹) = 1 / ((e - u) ^ 2 + y ^ 2) := by
  intro w
  have hw_re : w.re = e - u := by simp [w]
  have hw_im : w.im = -y := by simp [w]
  have hns : Complex.normSq w = (e - u) ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    ring
  constructor
  · rw [Complex.inv_im, hw_im, hns]
    ring
  · rw [map_inv₀, hns, one_div]

/-- Section 7 spectral representation of the resolvent for a real symmetric matrix diagonalized
by an orthogonal matrix `U` (`Uᵀ * U = 1`, `U * Uᵀ = 1`). -/
theorem resolvent_eigenbasis_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (E : ι → ℝ) (u y : ℝ) (hy : 0 < y) :
    let H : Matrix ι ι ℝ := U * Matrix.diagonal E * Uᵀ
    let HC : Matrix ι ι ℂ := H.map (algebraMap ℝ ℂ)
    let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    let R : Matrix ι ι ℂ := (HC - z • (1 : Matrix ι ι ℂ))⁻¹
    (∀ x k : ι, R x k =
      ∑ j : ι, ((U x j * U k j : ℝ) : ℂ) * (((E j : ℂ) - z)⁻¹)) ∧
    (∀ x k : ι, (R x k).im =
      ∑ j : ι, U x j * U k j * (y / ((E j - u) ^ 2 + y ^ 2))) ∧
    (Matrix.trace R).im = ∑ j : ι, y / ((E j - u) ^ 2 + y ^ 2) := by
  intro H HC z R
  let UC : Matrix ι ι ℂ := U.map (algebraMap ℝ ℂ)
  let dInv : ι → ℂ := fun j => ((E j : ℂ) - z)⁻¹
  let R' : Matrix ι ι ℂ := UC * Matrix.diagonal dInv * UCᵀ
  have hUC1 : UCᵀ * UC = 1 := by
    ext i j
    have h := congrFun (congrFun hU1 i) j
    have h' := congrArg (algebraMap ℝ ℂ) h
    simpa [UC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, map_sum, map_mul] using h'
  have hUC2 : UC * UCᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hU2 i) j
    have h' := congrArg (algebraMap ℝ ℂ) h
    simpa [UC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, map_sum, map_mul] using h'
  have hHC_eq : HC = UC * Matrix.diagonal (fun j => (E j : ℂ)) * UCᵀ := by
    ext i j
    simp [HC, H, UC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  have hAz_eq : HC - z • (1 : Matrix ι ι ℂ) =
      UC * Matrix.diagonal (fun j => (E j : ℂ) - z) * UCᵀ := by
    rw [hHC_eq, ← hUC2]
    have hsmul : z • (UC * UCᵀ) = UC * Matrix.diagonal (fun _ : ι => z) * UCᵀ := by
      have hd : Matrix.diagonal (fun _ : ι => z) = z • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hne : ∀ j : ι, (E j : ℂ) - z ≠ 0 := by
    intro j h0
    have him := congrArg Complex.im h0
    simp [z] at him
    linarith
  have hmul_right : (HC - z • (1 : Matrix ι ι ℂ)) * R' = 1 := by
    rw [hAz_eq]
    dsimp only [R']
    calc (UC * Matrix.diagonal (fun j => (E j : ℂ) - z) * UCᵀ) *
            (UC * Matrix.diagonal dInv * UCᵀ)
        = UC * Matrix.diagonal (fun j => (E j : ℂ) - z) * (UCᵀ * UC) *
            Matrix.diagonal dInv * UCᵀ := by simp only [Matrix.mul_assoc]
      _ = UC * (Matrix.diagonal (fun j => (E j : ℂ) - z) * Matrix.diagonal dInv) * UCᵀ := by
            rw [hUC1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UC * 1 * UCᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij; simp [dInv, mul_inv_cancel₀ (hne i)]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUC2]
  have hR_eq : R = R' := Matrix.inv_eq_right_inv hmul_right
  have hentry : ∀ x k : ι, R x k = ∑ j : ι, ((U x j * U k j : ℝ) : ℂ) * (((E j : ℂ) - z)⁻¹) := by
    intro x k
    rw [hR_eq]
    simp only [R', UC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.ofReal_mul, dInv]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((U x j : ℂ) * ((E j : ℂ) - z)⁻¹) * (U k j : ℂ) =
      ((U x j : ℂ) * (U k j : ℂ)) * ((E j : ℂ) - z)⁻¹
    ring
  have him : ∀ x k : ι, (R x k).im = ∑ j : ι, U x j * U k j * (y / ((E j - u) ^ 2 + y ^ 2)) := by
    intro x k
    rw [hentry x k, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact congrArg (U x j * U k j * ·) (inv_sub_complex_im_and_normSq (E j) u y).1
  refine ⟨hentry, him, ?_⟩
  rw [Matrix.trace, Complex.im_sum]
  simp_rw [Matrix.diag_apply, him]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∑ x : ι, U x j * U x j = 1 := by
    have := congrFun (congrFun hU1 j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  rw [← Finset.sum_mul, hcol, one_mul]

/-- Section 7 exact height-reduction cost bound (Section 7 of the paper):
for `0 < η ≤ y`, reducing the resolvent height from `y` to `η` satisfies
`‖R(u + i η) x k - R(u + i y) x k‖ ≤ (y / η) * √((R(u + i y) x x).im * (R(u + i y) k k).im)`
and `|(R(u + i η) x k).im| ≤ (y / η) * √((R(u + i y) x x).im * (R(u + i y) k k).im)`. -/
theorem resolvent_height_reduction_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (E : ι → ℝ) (u η y : ℝ) (hη : 0 < η) (hηy : η ≤ y) (x k : ι) :
    let H : Matrix ι ι ℝ := U * Matrix.diagonal E * Uᵀ
    let HC : Matrix ι ι ℂ := H.map (algebraMap ℝ ℂ)
    let Rη : Matrix ι ι ℂ := (HC - (((u : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)))⁻¹
    let Ry : Matrix ι ι ℂ := (HC - (((u : ℂ) + (y : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)))⁻¹
    ‖Rη x k - Ry x k‖ ≤ (y / η) * Real.sqrt ((Ry x x).im * (Ry k k).im) ∧
    |(Rη x k).im| ≤ (y / η) * Real.sqrt ((Ry x x).im * (Ry k k).im) := by
  intro H HC Rη Ry
  have hy : 0 < y := lt_of_lt_of_le hη hηy
  have hspecη := resolvent_eigenbasis_formula U hU1 hU2 E u η hη
  have hspecy := resolvent_eigenbasis_formula U hU1 hU2 E u y hy
  let w : ι → ℝ := fun j => y / ((E j - u) ^ 2 + y ^ 2)
  have hw_nonneg : ∀ j : ι, 0 ≤ w j := fun j => by dsimp [w]; positivity
  have hCS : ∑ j : ι, |U x j| * |U k j| * w j ≤
      Real.sqrt ((Ry x x).im * (Ry k k).im) := by
    have h1 : (∑ j : ι, (|U x j| * Real.sqrt (w j)) * (|U k j| * Real.sqrt (w j))) ^ 2 ≤
        (∑ j : ι, (|U x j| * Real.sqrt (w j)) ^ 2) * (∑ j : ι, (|U k j| * Real.sqrt (w j)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hlhs : ∑ j : ι, (|U x j| * Real.sqrt (w j)) * (|U k j| * Real.sqrt (w j)) =
        ∑ j : ι, |U x j| * |U k j| * w j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : Real.sqrt (w j) * Real.sqrt (w j) = w j := Real.mul_self_sqrt (hw_nonneg j)
      calc |U x j| * Real.sqrt (w j) * (|U k j| * Real.sqrt (w j))
          = |U x j| * |U k j| * (Real.sqrt (w j) * Real.sqrt (w j)) := by ring
        _ = |U x j| * |U k j| * w j := by rw [hsq]
    have hrx : ∑ j : ι, (|U x j| * Real.sqrt (w j)) ^ 2 = (Ry x x).im := by
      rw [hspecy.2.1 x x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, sq_abs, Real.sq_sqrt (hw_nonneg j)]
      ring
    have hrk : ∑ j : ι, (|U k j| * Real.sqrt (w j)) ^ 2 = (Ry k k).im := by
      rw [hspecy.2.1 k k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, sq_abs, Real.sq_sqrt (hw_nonneg j)]
      ring
    rw [hlhs, hrx, hrk] at h1
    have hnonneg : 0 ≤ ∑ j : ι, |U x j| * |U k j| * w j :=
      Finset.sum_nonneg fun j _ => by positivity
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt h1
  constructor
  · have h1 := hspecη.1 x k
    have h2 := hspecy.1 x k
    change Rη x k = _ at h1
    change Ry x k = _ at h2
    rw [h1, h2, ← Finset.sum_sub_distrib]
    calc ‖∑ j : ι, (((U x j * U k j : ℝ) : ℂ) * ((E j : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I))⁻¹ -
            ((U x j * U k j : ℝ) : ℂ) * ((E j : ℂ) - ((u : ℂ) + (y : ℂ) * Complex.I))⁻¹)‖
        ≤ ∑ j : ι, ‖((U x j * U k j : ℝ) : ℂ) *
            (((E j : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I))⁻¹ -
             ((E j : ℂ) - ((u : ℂ) + (y : ℂ) * Complex.I))⁻¹)‖ := by
          simpa [mul_sub] using norm_sum_le (Finset.univ : Finset ι) (fun j : ι =>
            ((U x j * U k j : ℝ) : ℂ) *
            (((E j : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I))⁻¹ -
             ((E j : ℂ) - ((u : ℂ) + (y : ℂ) * Complex.I))⁻¹))
      _ ≤ ∑ j : ι, |U x j| * |U k j| * ((y / η) * w j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let z1 : ℂ := (E j : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I)
          let z2 : ℂ := (E j : ℂ) - ((u : ℂ) + (y : ℂ) * Complex.I)
          have hz1 : z1 ≠ 0 := by
            intro h0; have := congrArg Complex.im h0; simp [z1] at this; linarith
          have hz2 : z2 ≠ 0 := by
            intro h0; have := congrArg Complex.im h0; simp [z2] at this; linarith
          have hdiff : z1⁻¹ - z2⁻¹ = (((η - y : ℝ) : ℂ) * Complex.I) / (z1 * z2) := by
            rw [inv_sub_inv hz1 hz2]
            congr 1
            simp only [z1, z2, Complex.ofReal_sub]
            ring
          rw [hdiff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
            mul_one, norm_mul]
          have hnum : |η - y| ≤ y := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          have hz1_norm : ‖z1‖ = Real.sqrt ((E j - u) ^ 2 + η ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]
            have hre : z1.re = E j - u := by simp [z1]
            have him : z1.im = -η := by simp [z1]
            rw [hre, him]; congr 1; ring
          have hz2_norm : ‖z2‖ = Real.sqrt ((E j - u) ^ 2 + y ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]
            have hre : z2.re = E j - u := by simp [z2]
            have him : z2.im = -y := by simp [z2]
            rw [hre, him]; congr 1; ring
          have hratio := height_reduction_ratio_le (E j - u) η y hη hηy
          have hsqrt_le : Real.sqrt ((E j - u) ^ 2 + y ^ 2) / Real.sqrt ((E j - u) ^ 2 + η ^ 2) ≤
              y / η := by
            rw [← Real.sqrt_div (by positivity)]
            calc Real.sqrt (((E j - u) ^ 2 + y ^ 2) / ((E j - u) ^ 2 + η ^ 2))
                ≤ Real.sqrt ((y / η) ^ 2) := Real.sqrt_le_sqrt hratio
              _ = y / η := Real.sqrt_sq (by positivity)
          have hpos1 : 0 < Real.sqrt ((E j - u) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hpos2 : 0 < Real.sqrt ((E j - u) ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
          rw [hz1_norm, hz2_norm]
          calc |η - y| / (Real.sqrt ((E j - u) ^ 2 + η ^ 2) * Real.sqrt ((E j - u) ^ 2 + y ^ 2))
              ≤ y / (Real.sqrt ((E j - u) ^ 2 + η ^ 2) * Real.sqrt ((E j - u) ^ 2 + y ^ 2)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = (Real.sqrt ((E j - u) ^ 2 + y ^ 2) / Real.sqrt ((E j - u) ^ 2 + η ^ 2)) * w j := by
                dsimp [w]
                have hsq2 : Real.sqrt ((E j - u) ^ 2 + y ^ 2) ^ 2 = (E j - u) ^ 2 + y ^ 2 :=
                  Real.sq_sqrt (by positivity)
                field_simp [hpos1.ne', hpos2.ne']
                nlinarith [hsq2]
            _ ≤ (y / η) * w j := mul_le_mul_of_nonneg_right hsqrt_le (hw_nonneg j)
      _ = (y / η) * ∑ j : ι, |U x j| * |U k j| * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (y / η) * Real.sqrt ((Ry x x).im * (Ry k k).im) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
  · rw [hspecη.2.1 x k]
    calc |∑ j : ι, U x j * U k j * (η / ((E j - u) ^ 2 + η ^ 2))|
        ≤ ∑ j : ι, |U x j * U k j * (η / ((E j - u) ^ 2 + η ^ 2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, |U x j| * |U k j| * ((y / η) * w j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ η / ((E j - u) ^ 2 + η ^ 2))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hratio := height_reduction_ratio_le (E j - u) η y hη hηy
          dsimp [w]
          have h1 : 0 < (E j - u) ^ 2 + η ^ 2 := by positivity
          have h2 : 0 < (E j - u) ^ 2 + y ^ 2 := by positivity
          rw [div_pow, div_le_div_iff₀ h1 (sq_pos_of_pos hη)] at hratio
          have hgoal : η / ((E j - u) ^ 2 + η ^ 2) ≤ (y * y) / (η * ((E j - u) ^ 2 + y ^ 2)) := by
            rw [div_le_div_iff₀ h1 (mul_pos hη h2)]
            nlinarith
          calc η / ((E j - u) ^ 2 + η ^ 2)
              ≤ (y * y) / (η * ((E j - u) ^ 2 + y ^ 2)) := hgoal
            _ = y / η * (y / ((E j - u) ^ 2 + y ^ 2)) := by field_simp [hη.ne', h2.ne']
      _ = (y / η) * ∑ j : ι, |U x j| * |U k j| * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (y / η) * Real.sqrt ((Ry x x).im * (Ry k k).im) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)

/-- Section 7 exact Poisson-smoothed scalar and matrix test identities (pointwise in `u`):
for `N > 0`, `ρ > 0`, `b > 0`, `E₀ : ℝ`, `z(u) = E₀ + (u + i b)/(N ρ)`,
- `(π N ρ)⁻¹ * Im Tr R(z(u)) = ∑_j poissonKernel b (u - N ρ (E_j - E₀))`
- `(π ρ)⁻¹ * Im R_{xk}(z(u)) = N * ∑_j U_{xj} U_{kj} * poissonKernel b (u - N ρ (E_j - E₀))`. -/
theorem smoothed_resolvent_eq_poisson_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (E : ι → ℝ) (E₀ N ρ b u : ℝ) (hN : 0 < N) (hρ : 0 < ρ) (hb : 0 < b) :
    let H : Matrix ι ι ℝ := U * Matrix.diagonal E * Uᵀ
    let HC : Matrix ι ι ℂ := H.map (algebraMap ℝ ℂ)
    let z : ℂ := ((E₀ + u / (N * ρ) : ℝ) : ℂ) + ((b / (N * ρ) : ℝ) : ℂ) * Complex.I
    let R : Matrix ι ι ℂ := (HC - z • (1 : Matrix ι ι ℂ))⁻¹
    (Real.pi * N * ρ)⁻¹ * (Matrix.trace R).im =
      ∑ j : ι, poissonKernel b (u - N * ρ * (E j - E₀)) ∧
    ∀ x k : ι, (Real.pi * ρ)⁻¹ * (R x k).im =
      N * ∑ j : ι, U x j * U k j * poissonKernel b (u - N * ρ * (E j - E₀)) := by
  intro H HC z R
  have hNρ : 0 < N * ρ := mul_pos hN hρ
  have hy : 0 < b / (N * ρ) := div_pos hb hNρ
  have hspec := resolvent_eigenbasis_formula U hU1 hU2 E (E₀ + u / (N * ρ)) (b / (N * ρ)) hy
  have hterm : ∀ j : ι,
      (Real.pi * N * ρ)⁻¹ * ((b / (N * ρ)) / ((E j - (E₀ + u / (N * ρ))) ^ 2 + (b / (N * ρ)) ^ 2)) =
      poissonKernel b (u - N * ρ * (E j - E₀)) := by
    intro j
    dsimp [poissonKernel]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (E j - (E₀ + u / (N * ρ))) ^ 2 + (b / (N * ρ)) ^ 2 =
        ((u - N * ρ * (E j - E₀)) ^ 2 + b ^ 2) / (N * ρ) ^ 2 := by
      field_simp [hNρ.ne']
      ring
    rw [h1]
    have hpos_num : (u - N * ρ * (E j - E₀)) ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hN.ne', hρ.ne', hpos_num]
  constructor
  · rw [hspec.2.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  · intro x k
    rw [hspec.2.1 x k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ht := hterm j
    rw [← ht]
    field_simp [Real.pi_ne_zero, hN.ne', hρ.ne']

/-- Proposition 2.4 (1D log-det drop monotonicity):
for `d_sq > 0`, `b < c`, and `0 ≤ f₁ ≤ f₂`, the log-determinant drop
`L_f(b) - L_f(c)` with `L_f(t) = ½ log((d_sq + e^{2t} + f)/(d_sq + e^{2t}))` is monotone in `f`. -/
theorem prop_2_4_logdet_drop_monotone_1d (d_sq b c f₁ f₂ : ℝ)
    (hd : 0 < d_sq) (hbc : b < c) (hf₁ : 0 ≤ f₁) (hf₁₂ : f₁ ≤ f₂) :
    let L : ℝ → ℝ → ℝ := fun f t =>
      (1 / 2 : ℝ) * Real.log ((d_sq + Real.exp (2 * t) + f) / (d_sq + Real.exp (2 * t)))
    L f₁ b - L f₁ c ≤ L f₂ b - L f₂ c := by
  intro L
  let a₁ : ℝ := d_sq + Real.exp (2 * b)
  let a₂ : ℝ := d_sq + Real.exp (2 * c)
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  have ha₂ : 0 < a₂ := by dsimp [a₂]; positivity
  have ha12 : a₁ < a₂ := by
    dsimp [a₁, a₂]
    linarith [Real.exp_lt_exp.mpr (show 2 * b < 2 * c by linarith)]
  have hf₂ : 0 ≤ f₂ := le_trans hf₁ hf₁₂
  have hlog_eq : ∀ f : ℝ, 0 ≤ f →
      L f b - L f c = (1 / 2 : ℝ) * Real.log (((a₁ + f) / a₁) / ((a₂ + f) / a₂)) := by
    intro f hf
    dsimp [L]
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  rw [hlog_eq f₁ hf₁, hlog_eq f₂ hf₂]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  have hsimp : ∀ f : ℝ, ((a₁ + f) / a₁) / ((a₂ + f) / a₂) = (a₂ / a₁) * ((a₁ + f) / (a₂ + f)) := by
    intro f; field_simp [ha₁.ne', ha₂.ne']
  rw [hsimp f₁, hsimp f₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Section 6.1 flat-vector normalization split:
for `n ≥ 1` and any vector `v : Fin n → ℝ`, there exists a constant vector `w : Fin n → ℝ`
such that `v = (v + w) - w`, `1 ≤ ∑ k, (w k)^2`, `1 ≤ ∑ k, ((v + w) k)^2`, and
`∀ k, |w k| = (1 + √(∑ j, (v j)^2)) / √n`. -/
theorem section_6_1_flat_vector_split {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    let normV : ℝ := Real.sqrt (∑ j : Fin n, (v j) ^ 2)
    let w : Fin n → ℝ := fun _ => (1 + normV) / Real.sqrt (n : ℝ)
    (v = (v + w) - w) ∧
    (1 ≤ ∑ k : Fin n, (w k) ^ 2) ∧
    (1 ≤ ∑ k : Fin n, ((v + w) k) ^ 2) := by
  intro normV w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnormV_nonneg : 0 ≤ normV := Real.sqrt_nonneg _
  have hw_sq : ∑ k : Fin n, (w k) ^ 2 = (1 + normV) ^ 2 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hv_sq : ∑ k : Fin n, (v k) ^ 2 = normV ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hcs : |∑ k : Fin n, v k * w k| ≤ normV * (1 + normV) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    rw [hv_sq, hw_sq] at h1
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ normV * (1 + normV))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  refine ⟨by ext k; simp, by rw [hw_sq]; nlinarith, ?_⟩
  have hexp : ∑ k : Fin n, ((v + w) k) ^ 2 =
      (∑ k : Fin n, (v k) ^ 2) + 2 * (∑ k : Fin n, v k * w k) + (∑ k : Fin n, (w k) ^ 2) := by
    simp only [Pi.add_apply]
    have : ∀ k : Fin n, (v k + w k) ^ 2 = (v k) ^ 2 + 2 * (v k * w k) + (w k) ^ 2 := fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hv_sq, hw_sq]
  have hneg : -(normV * (1 + normV)) ≤ ∑ k : Fin n, v k * w k := neg_le_of_abs_le hcs
  nlinarith

end AndersonRandomWaves
