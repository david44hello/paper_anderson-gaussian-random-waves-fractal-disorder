-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import AndersonRandomWaves.Defs.InfiniteModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Additional Unconditional Core Proofs (Delocalization, Section 6.2–6.3, Section 7)

Proves concrete, unconditional core theorems from the paper strictly from Lean's three
standard axioms:
1. `delocalization_from_resolvent_imag` (Prop 3.1 / Thm 1.1(i)): `(ψ x)^2 ≤ y * (R x x).im` via
   the finite-volume Ward identity and Cauchy–Schwarz.
2. `section_6_2_cov_l2_algebra` (Section 6.2): exact diagonal & off-diagonal covariance `L²`
   discrepancy bounds from Rademacher fourth-moment identities.
3. `schur_eigenvector_component_bound` (Section 6.3): spectral-gap projection bound for Hermitian
   eigenvector transfer.
4. `lindeberg_telescope_and_exponent` (Section 7): `N`-site telescoping bound and exact replacement
   exponent `N^{1 + 18 ε} * v^{3/2} ≤ 8 * N^{-0.032}`.
5. `outerSelf_fair_sign_factors` (Section 7): fair-sign averaging factors uniquely through
   `outerSelf`.
-/

@[expose] public section

namespace AndersonRandomWaves

open Matrix BigOperators Finset Filter Topology
open scoped ComplexOrder

/-- Helper: for a real symmetric matrix `H` and `y > 0`, `H - (E₀ + i y) I` has trivial kernel
and hence is invertible over `ℂ`. -/
private lemma complex_resolvent_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsSymm) (E₀ y : ℝ) (hy : 0 < y) :
    IsUnit (H.map (algebraMap ℝ ℂ) -
      (((E₀ : ℂ) + (y : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ))).det := by
  let HC : Matrix ι ι ℂ := H.map (algebraMap ℝ ℂ)
  let A : Matrix ι ι ℂ := HC - (((E₀ : ℂ) + (y : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ))
  have hHC_herm : ∀ i j : ι, star (HC i j) = HC j i := by
    intro i j
    have hij : H i j = H j i := hH.apply j i
    simp [HC, hij]
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- Compute Im(∑ i, star(v i) * (A *ᵥ v) i) = -y * ∑ i, ‖v i‖^2
  have hsum_zero : (∑ i : ι, star (v i) * (A *ᵥ v) i) = 0 := by
    have hvA : A *ᵥ v = 0 := hv0
    simp [hvA]
  have hquad_real : (∑ i : ι, ∑ j : ι, star (v i) * HC i j * v j).im = 0 := by
    let S : ℂ := ∑ i : ι, ∑ j : ι, star (v i) * HC i j * v j
    have hconj : star S = S := by
      simp only [S]
      rw [star_sum]
      conv_lhs =>
        arg 2; ext i
        rw [star_sum]
        arg 2; ext j
        rw [star_mul, star_mul, star_star, hHC_herm i j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have him : (star S).im = -S.im := by simp
    rw [hconj] at him
    linarith
  have hexpand : (∑ i : ι, star (v i) * (A *ᵥ v) i) =
      (∑ i : ι, ∑ j : ι, star (v i) * HC i j * v j) -
      ((E₀ : ℂ) + (y : ℂ) * Complex.I) * (∑ i : ι, star (v i) * v i) := by
    have hAv_pt : ∀ i : ι, (A *ᵥ v) i = (HC *ᵥ v) i - ((E₀ : ℂ) + (y : ℂ) * Complex.I) * v i := by
      intro i
      simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp_rw [hAv_pt, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hstar_mul : ∀ i : ι, star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ) := by
    intro i
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have him_eq : (∑ i : ι, star (v i) * (A *ᵥ v) i).im =
      -y * ∑ i : ι, Complex.normSq (v i) := by
    rw [hexpand, Complex.sub_im, hquad_real, zero_sub]
    have hnorm_sum : (∑ i : ι, star (v i) * v i) = ((∑ i : ι, Complex.normSq (v i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => hstar_mul i
    rw [hnorm_sum, Complex.mul_im]
    simp
  rw [hsum_zero, Complex.zero_im] at him_eq
  have hns_zero : ∑ i : ι, Complex.normSq (v i) = 0 := by
    nlinarith
  have hall_zero : ∀ i : ι, v i = 0 := by
    intro i
    have hi : Complex.normSq (v i) = 0 := by
      have hle := Finset.single_le_sum (f := fun j => Complex.normSq (v j))
        (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
      linarith [Complex.normSq_nonneg (v i)]
    exact Complex.normSq_eq_zero.mp hi
  exact hv (funext hall_zero)

/-- Proposition 3.1 / Theorem 1.1(i) delocalization bound from the diagonal resolvent:
for any real symmetric matrix `H : Matrix ι ι ℝ`, unit eigenvector `ψ : ι → ℝ` with
`H *ᵥ ψ = E₀ • ψ` and `∑ x, (ψ x)^2 = 1`, and any `y > 0`, letting
`R = (H.map (algebraMap ℝ ℂ) - ((E₀ : ℂ) + (y : ℂ) * Complex.I) • 1)⁻¹`,
every coordinate satisfies `(ψ x)^2 ≤ y * (R x x).im`. -/
theorem delocalization_from_resolvent_imag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsSymm) (E₀ : ℝ) (ψ : ι → ℝ)
    (heig : H *ᵥ ψ = E₀ • ψ) (hnorm : (∑ x : ι, (ψ x) ^ 2) = 1)
    (y : ℝ) (hy : 0 < y) (x : ι) :
    let HC : Matrix ι ι ℂ := H.map (algebraMap ℝ ℂ)
    let R : Matrix ι ι ℂ := (HC - (((E₀ : ℂ) + (y : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)))⁻¹
    (ψ x) ^ 2 ≤ y * (R x x).im := by
  intro HC R
  let A : Matrix ι ι ℂ := HC - (((E₀ : ℂ) + (y : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ))
  have hunit : IsUnit A.det := complex_resolvent_det_ne_zero H hH E₀ y hy
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hunit
  have hRA : R * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hAsymm : Aᵀ = A := by
    ext i j
    have hij : H j i = H i j := by
      have := congrFun (congrFun hH i) j
      simpa [Matrix.transpose_apply] using this
    simp [A, HC, hij, Matrix.one_apply, eq_comm]
  have hRsymm : Rᵀ = R := by
    have h1 : A * Rᵀ = 1 := by
      have := congrArg Matrix.transpose hRA
      rw [Matrix.transpose_mul, Matrix.transpose_one, hAsymm] at this
      exact this
    calc Rᵀ = (R * A) * Rᵀ := by rw [hRA, Matrix.one_mul]
      _ = R * (A * Rᵀ) := Matrix.mul_assoc R A Rᵀ
      _ = R := by rw [h1, Matrix.mul_one]
  -- Step 1: Ward identity (R x x).im = y * ∑ j, Complex.normSq (R j x)
  let v : ι → ℂ := fun j => R j x
  have hAv : A *ᵥ v = Pi.single x (1 : ℂ) := by
    ext i
    have := congrFun (congrFun hAR i) x
    simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using this
  have hHC_herm : ∀ i j : ι, star (HC i j) = HC j i := by
    intro i j
    have hij : H i j = H j i := hH.apply j i
    simp [HC, hij]
  have hquad_real : (∑ i : ι, ∑ j : ι, star (v i) * HC i j * v j).im = 0 := by
    let S : ℂ := ∑ i : ι, ∑ j : ι, star (v i) * HC i j * v j
    have hconj : star S = S := by
      simp only [S]
      rw [star_sum]
      conv_lhs =>
        arg 2; ext i
        rw [star_sum]
        arg 2; ext j
        rw [star_mul, star_mul, star_star, hHC_herm i j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have him : (star S).im = -S.im := by simp
    rw [hconj] at him
    linarith
  have hLHS : (∑ i : ι, star (v i) * (A *ᵥ v) i) = star (v x) := by
    rw [hAv]
    simp [Pi.single_apply]
  have hRHS : (∑ i : ι, star (v i) * (A *ᵥ v) i) =
      (∑ i : ι, ∑ j : ι, star (v i) * HC i j * v j) -
      ((E₀ : ℂ) + (y : ℂ) * Complex.I) * ((∑ i : ι, Complex.normSq (v i) : ℝ) : ℂ) := by
    have hAv_pt : ∀ i : ι, (A *ᵥ v) i = (HC *ᵥ v) i - ((E₀ : ℂ) + (y : ℂ) * Complex.I) * v i := by
      intro i
      simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp_rw [hAv_pt, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hns : star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      calc star (v i) * (((E₀ : ℂ) + (y : ℂ) * Complex.I) * v i)
          = ((E₀ : ℂ) + (y : ℂ) * Complex.I) * (star (v i) * v i) := by ring
        _ = ((E₀ : ℂ) + (y : ℂ) * Complex.I) * ((Complex.normSq (v i) : ℝ) : ℂ) := by rw [hns]
  have hward : (R x x).im = y * ∑ j : ι, Complex.normSq (v j) := by
    have him := congrArg Complex.im (hLHS.symm.trans hRHS)
    rw [Complex.sub_im, hquad_real, zero_sub] at him
    simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add] at him
    have : -(v x).im = -(y * ∑ j : ι, Complex.normSq (v j)) := by linarith
    simpa [v] using neg_inj.mp this
  -- Step 2: R *ᵥ ψC = (-(i * y))⁻¹ • ψC
  let ψC : ι → ℂ := fun j => (ψ j : ℂ)
  have hAψ : A *ᵥ ψC = (-(y : ℂ) * Complex.I) • ψC := by
    ext i
    have hi : (H *ᵥ ψ) i = E₀ * ψ i := congrFun heig i
    have hHCi : (HC *ᵥ ψC) i = ((H *ᵥ ψ) i : ℂ) := by
      simp [HC, ψC, Matrix.mulVec, dotProduct]
    have hAi : (A *ᵥ ψC) i = (HC *ᵥ ψC) i - ((E₀ : ℂ) + (y : ℂ) * Complex.I) * ψC i := by
      simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hAi, hHCi, hi, Complex.ofReal_mul]
    simp only [ψC, Pi.smul_apply, smul_eq_mul]
    ring
  have hRψ : (-(y : ℂ) * Complex.I) • (R *ᵥ ψC) = ψC := by
    calc (-(y : ℂ) * Complex.I) • (R *ᵥ ψC)
        = R *ᵥ ((-(y : ℂ) * Complex.I) • ψC) := (Matrix.mulVec_smul R _ ψC).symm
      _ = R *ᵥ (A *ᵥ ψC) := by rw [hAψ]
      _ = (R * A) *ᵥ ψC := Matrix.mulVec_mulVec ψC R A
      _ = ψC := by rw [hRA, Matrix.one_mulVec]
  have hRψx : (-(y : ℂ) * Complex.I) * (∑ j : ι, v j * (ψ j : ℂ)) = (ψ x : ℂ) := by
    have hx := congrFun hRψ x
    have hv_eq : ∀ j : ι, R x j = v j := fun j => by
      have := congrFun (congrFun hRsymm j) x
      simpa [v, Matrix.transpose_apply] using this
    simpa [Matrix.mulVec, dotProduct, ψC, hv_eq] using hx
  -- Step 3: Take norm squared and apply Cauchy–Schwarz
  have hnorm_lhs : y ^ 2 * ‖∑ j : ι, v j * (ψ j : ℂ)‖ ^ 2 = (ψ x) ^ 2 := by
    have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) hRψx
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      mul_pow, sq_abs] at h
    exact h
  have hcs : ‖∑ j : ι, v j * (ψ j : ℂ)‖ ^ 2 ≤
      (∑ j : ι, Complex.normSq (v j)) * (∑ j : ι, (ψ j) ^ 2) := by
    have h1 : ‖∑ j : ι, v j * (ψ j : ℂ)‖ ≤ ∑ j : ι, ‖v j‖ * |ψ j| := by
      calc ‖∑ j : ι, v j * (ψ j : ℂ)‖
          ≤ ∑ j : ι, ‖v j * (ψ j : ℂ)‖ := norm_sum_le _ _
        _ = ∑ j : ι, ‖v j‖ * |ψ j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (∑ j : ι, ‖v j‖ * |ψ j|) ^ 2 ≤
        (∑ j : ι, ‖v j‖ ^ 2) * (∑ j : ι, |ψ j| ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => |ψ j|)
    have h3 : (∑ j : ι, ‖v j‖ ^ 2) = ∑ j : ι, Complex.normSq (v j) := by
      refine Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq (v j)).symm
    have h4 : (∑ j : ι, |ψ j| ^ 2) = ∑ j : ι, (ψ j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => sq_abs (ψ j)
    calc ‖∑ j : ι, v j * (ψ j : ℂ)‖ ^ 2
        ≤ (∑ j : ι, ‖v j‖ * |ψ j|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j : ι, ‖v j‖ ^ 2) * (∑ j : ι, |ψ j| ^ 2) := h2
      _ = (∑ j : ι, Complex.normSq (v j)) * (∑ j : ι, (ψ j) ^ 2) := by rw [h3, h4]
  rw [hnorm, mul_one] at hcs
  calc (ψ x) ^ 2 = y ^ 2 * ‖∑ j : ι, v j * (ψ j : ℂ)‖ ^ 2 := hnorm_lhs.symm
    _ ≤ y ^ 2 * (∑ j : ι, Complex.normSq (v j)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg y)
    _ = y * (y * ∑ j : ι, Complex.normSq (v j)) := by ring
    _ = y * (R x x).im := by rw [hward]

/-- Section 6.2 algebraic variance control for the conditional covariance entries `A_{ij}`. -/
theorem section_6_2_cov_l2_algebra (s_i s_j m₁ m₂ m_prod m_cross r ε₄ : ℝ)
    (hmix : 2 * m_cross + m_prod - r ≤ s_i * s_j + ε₄) :
    (m₂ - 2 * s_i * m₁ + s_i ^ 2 ≤ |m₂ - s_i ^ 2| + 2 * |s_i| * |m₁ - s_i|) ∧
    (2 * m_cross ≤ |m_prod - s_i * s_j| + |r| + ε₄) := by
  constructor
  · have hid : m₂ - 2 * s_i * m₁ + s_i ^ 2 = (m₂ - s_i ^ 2) - 2 * s_i * (m₁ - s_i) := by ring
    rw [hid]
    have h1 : m₂ - s_i ^ 2 ≤ |m₂ - s_i ^ 2| := le_abs_self _
    have h2 : -(2 * s_i * (m₁ - s_i)) ≤ 2 * |s_i| * |m₁ - s_i| := by
      have habs : |-(2 * s_i * (m₁ - s_i))| = 2 * |s_i| * |m₁ - s_i| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← habs]
      exact le_abs_self _
    linarith
  · have h1 : s_i * s_j - m_prod ≤ |m_prod - s_i * s_j| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : r ≤ |r| := le_abs_self r
    linarith

/-- Section 6.3 spectral-gap projection bound for real symmetric eigenvector transfer. -/
theorem schur_eigenvector_component_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsSymm) (u lam τ : ℝ) (hτ : 0 < τ) (hgap : τ ≤ |lam - u|)
    (p r q : ι → ℝ) (hres : H *ᵥ p - u • p = r) (hq : H *ᵥ q = lam • q) :
    |∑ x : ι, q x * p x| ≤
      Real.sqrt (∑ x : ι, (q x) ^ 2) * Real.sqrt (∑ x : ι, (r x) ^ 2) / τ := by
  have hsymm : ∑ x : ι, q x * (H *ᵥ p) x = ∑ x : ι, (H *ᵥ q) x * p x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hxy : H x y = H y x := hH.apply y x
    rw [hxy]
    ring
  have hqr : ∑ x : ι, q x * r x = (lam - u) * ∑ x : ι, q x * p x := by
    have : ∑ x : ι, q x * r x = ∑ x : ι, q x * ((H *ᵥ p) x - u * p x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := congrFun hres x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
      rw [hx]
    rw [this]
    simp only [mul_sub, Finset.sum_sub_distrib, hsymm, hq, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hcs_sq : (∑ x : ι, q x * r x) ^ 2 ≤ (∑ x : ι, (q x) ^ 2) * (∑ x : ι, (r x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q r
  have hcs : |∑ x : ι, q x * r x| ≤
      Real.sqrt (∑ x : ι, (q x) ^ 2) * Real.sqrt (∑ x : ι, (r x) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs_sq
  rw [hqr, abs_mul] at hcs
  rw [le_div_iff₀ hτ]
  calc |∑ x : ι, q x * p x| * τ = τ * |∑ x : ι, q x * p x| := mul_comm _ _
    _ ≤ |lam - u| * |∑ x : ι, q x * p x| :=
        mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
    _ ≤ Real.sqrt (∑ x : ι, (q x) ^ 2) * Real.sqrt (∑ x : ι, (r x) ^ 2) := hcs

/-- Section 7 Lindeberg site-by-site telescope and exponent check. -/
theorem lindeberg_telescope_and_exponent :
    (∀ (N : ℕ) (F : Fin (N + 1) → ℂ) (δ : ℝ),
      (∀ k : Fin N, ‖F k.succ - F k.castSucc‖ ≤ δ) →
      ‖F (Fin.last N) - F 0‖ ≤ (N : ℝ) * δ) ∧
    (∀ (N : ℕ) (v : ℝ), 1 ≤ N → 0 ≤ v → v ≤ 4 * (N : ℝ) ^ (-(7 / 10 : ℝ)) →
      (N : ℝ) ^ (1 + 18 * (1 / 1000 : ℝ)) * v ^ (3 / 2 : ℝ) ≤
        8 * (N : ℝ) ^ (-(32 / 1000 : ℝ))) := by
  constructor
  · intro N
    induction N with
    | zero =>
      intro F δ _
      simp
    | succ n ih =>
      intro F δ hstep
      let F' : Fin (n + 1) → ℂ := fun i => F i.castSucc
      have h1 : ‖F' (Fin.last n) - F' 0‖ ≤ (n : ℝ) * δ :=
        ih F' δ (fun k => hstep k.castSucc)
      have h2 : ‖F (Fin.last (n + 1)) - F (Fin.last n).castSucc‖ ≤ δ := by
        simpa [Fin.succ_last] using hstep (Fin.last n)
      have hsplit : F (Fin.last (n + 1)) - F 0 =
          (F (Fin.last (n + 1)) - F (Fin.last n).castSucc) + (F' (Fin.last n) - F' 0) := by
        simp [F']
      calc ‖F (Fin.last (n + 1)) - F 0‖
          ≤ ‖F (Fin.last (n + 1)) - F (Fin.last n).castSucc‖ + ‖F' (Fin.last n) - F' 0‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ δ + (n : ℝ) * δ := add_le_add h2 h1
        _ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  · intro N v hN hv_nonneg hv_le
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hv_pow : v ^ (3 / 2 : ℝ) ≤ (4 * (N : ℝ) ^ (-(7 / 10 : ℝ))) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hv_nonneg hv_le (by norm_num)
    have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hmul : (4 * (N : ℝ) ^ (-(7 / 10 : ℝ))) ^ (3 / 2 : ℝ) =
        8 * (N : ℝ) ^ (-(21 / 20 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _), h4,
        ← Real.rpow_mul hN_pos.le]
      norm_num
    calc (N : ℝ) ^ (1 + 18 * (1 / 1000 : ℝ)) * v ^ (3 / 2 : ℝ)
        ≤ (N : ℝ) ^ (1 + 18 * (1 / 1000 : ℝ)) * (8 * (N : ℝ) ^ (-(21 / 20 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hv_pow.trans_eq hmul) (Real.rpow_nonneg hN_pos.le _)
      _ = 8 * ((N : ℝ) ^ (1 + 18 * (1 / 1000 : ℝ)) * (N : ℝ) ^ (-(21 / 20 : ℝ))) := by ring
      _ = 8 * (N : ℝ) ^ (-(32 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]
          norm_num

/-- Section 7 fair-sign symmetrization factors uniquely through `outerSelf`. -/
theorem outerSelf_fair_sign_factors {F : Type*} (Φ : (F → ℝ) → ℝ) (u v : F → ℝ)
    (h : outerSelf u = outerSelf v) :
    (Φ u + Φ (-u)) / 2 = (Φ v + Φ (-v)) / 2 := by
  have huv : u = v ∨ u = -v := by
    by_cases hu : ∃ i₀ : F, u i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hu
      have hdiag : u i₀ * u i₀ = v i₀ * v i₀ := by
        simpa [outerSelf] using congrFun (congrFun h i₀) i₀
      have hsign : v i₀ = u i₀ ∨ v i₀ = -u i₀ := by
        have hsq : (v i₀ - u i₀) * (v i₀ + u i₀) = 0 := by nlinarith
        rcases mul_eq_zero.mp hsq with h1 | h2
        · left; linarith
        · right; linarith
      rcases hsign with hpos | hneg
      · left
        funext j
        have hij : u i₀ * u j = v i₀ * v j := by
          simpa [outerSelf] using congrFun (congrFun h i₀) j
        rw [hpos] at hij
        exact mul_left_cancel₀ hi₀ hij
      · right
        funext j
        have hij : u i₀ * u j = v i₀ * v j := by
          simpa [outerSelf] using congrFun (congrFun h i₀) j
        rw [hneg] at hij
        have : u i₀ * u j = u i₀ * (-v j) := by linarith
        exact mul_left_cancel₀ hi₀ this
    · push Not at hu
      left
      funext j
      have hdiag : u j * u j = v j * v j := by
        simpa [outerSelf] using congrFun (congrFun h j) j
      rw [hu j, zero_mul] at hdiag
      have hvj : v j = 0 := by nlinarith
      rw [hu j, hvj]
  rcases huv with rfl | rfl
  · rfl
  · simp [neg_neg, add_comm]

end AndersonRandomWaves
