-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rank-One Resolvent Derivatives, Lindeberg Replacement, and Outer-Product Recovery (Section 7)

Proves the core theorems of Section 7 of the paper:
1. `sherman_morrison_diag`: rank-one diagonal resolvent identity
   `(M₀ + w E_{ll})⁻¹ = R₀ - (w / (1 + w R₀ l l)) * (R₀ · l) (R₀ l ·)`.
2. `rank_one_resolvent_stability`: if `‖R₀ i j‖ ≤ B` for all `i, j` and `2 * |w| * B ≤ 1`,
   then `‖(M₀ + w E_{ll})⁻¹ i j‖ ≤ 2 * B` (Section 7 stability on `[-r_N, r_N]`).
3. `resolvent_rank_one_derivs_1_2_3`:
   exact 1st, 2nd, and 3rd derivatives of the rational resolvent expression `w ↦ R(w)_{xk}`:
   `d^j/dw^j R_{xk}(w) = (-1)^j * j! * R_{xl}(w) * R_{ll}(w)^{j-1} * R_{lk}(w)` for `j = 1, 2, 3`.
4. `taylor_third_order_bound`: deterministic third-order Taylor remainder bound
   `|F(w) - (F(0) + F'(0) w + (1/2) F''(0) w^2)| ≤ (M₃ / 6) * |w|^3` on `[-r, r]`.
   (The expectation-level Lindeberg replacement step and truncation tails remain to be formalized.)
5. `outerSelf_eq_iff_eq_or_neg`, `trace_outerSelf_eq_sum_sq`, `outerSelf_symm_psd`,
   `poissonKernel_pos_and_integral`:
   exact rank-one symmetric outer-product recovery up to sign (`v vᵀ = w wᵀ ↔ v = w ∨ v = -w`),
   trace-norm identity `Tr(v vᵀ) = ∑_x (v x)^2`, positive semidefiniteness, and Poisson kernel
   positivity and normalization (Section 7).
-/

@[expose] public section

namespace AndersonRandomWaves

open Matrix BigOperators Finset
open scoped ENNReal

/-- Rank-one diagonal perturbation `M₀ + w • Matrix.single l l 1`. -/
def diagPerturb {ι : Type*} [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (l : ι) (w : ℂ) :
    Matrix ι ι ℂ :=
  M₀ + w • Matrix.single l l (1 : ℂ)

/-- Sherman–Morrison rank-one diagonal resolvent identity (Section 7):
if `R₀` is a two-sided inverse of `M₀` and `1 + w * R₀ l l ≠ 0`, then
`R_w i j = R₀ i j - (w / (1 + w * R₀ l l)) * R₀ i l * R₀ l j` is the two-sided inverse of
`M₀ + w • E_{ll}`. -/
theorem sherman_morrison_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ R₀ : Matrix ι ι ℂ) (hMR : M₀ * R₀ = 1) (hRM : R₀ * M₀ = 1)
    (l : ι) (w : ℂ) (hden : 1 + w * R₀ l l ≠ 0) :
    let Rw : Matrix ι ι ℂ :=
      Matrix.of fun i j => R₀ i j - (w / (1 + w * R₀ l l)) * R₀ i l * R₀ l j
    diagPerturb M₀ l w * Rw = 1 ∧ Rw * diagPerturb M₀ l w = 1 := by
  intro Rw
  let E : Matrix ι ι ℂ := Matrix.single l l 1
  let c : ℂ := w / (1 + w * R₀ l l)
  have hc1 : w - c - w * c * R₀ l l = 0 := by
    have h1 : c * (1 + w * R₀ l l) = w := div_mul_cancel₀ w hden
    linear_combination -h1
  have hc2 : w - c - c * w * R₀ l l = 0 := by
    linear_combination hc1
  have hEl : ∀ (A : Matrix ι ι ℂ) (i j : ι), (E * A) i j = if i = l then A l j else 0 := by
    intro A i j
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · by_cases hi : i = l
      · subst hi; simp [E]
      · have hli : ¬(l = i) := fun h => hi h.symm
        simp [E, Matrix.single_apply, hi, hli]
    · intro m _ hm
      have hne : ¬(l = i ∧ l = m) := fun h => hm h.2.symm
      simp [E, Matrix.single_apply, hne]
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  have hEr : ∀ (A : Matrix ι ι ℂ) (i j : ι), (A * E) i j = if j = l then A i l else 0 := by
    intro A i j
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · by_cases hj : j = l
      · subst hj; simp [E]
      · have hlj : ¬(l = j) := fun h => hj h.symm
        simp [E, Matrix.single_apply, hj, hlj]
    · intro m _ hm
      have hne : ¬(l = m ∧ l = j) := fun h => hm h.1.symm
      simp [E, Matrix.single_apply, hne]
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  have hRw : Rw = R₀ - c • (R₀ * E * R₀) := by
    ext i j
    simp only [Rw, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (R₀ * E * R₀) i j = R₀ i l * R₀ l j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single l]
      · simp [hEr]
      · intro m _ hm
        simp [hEr, hm]
      · intro hl
        exact False.elim (hl (Finset.mem_univ l))
    rw [h1]
    dsimp only [c]
    ring
  have hERE : E * R₀ * E = R₀ l l • E := by
    ext i j
    rw [hEr, hEl, Matrix.smul_apply, smul_eq_mul]
    by_cases hi : i = l <;> by_cases hj : j = l
    · subst hi hj; simp [E]
    · have hlj : ¬(l = j) := fun h => hj h.symm
      simp [E, Matrix.single_apply, hj, hlj]
    · have hli : ¬(l = i) := fun h => hi h.symm
      simp [E, Matrix.single_apply, hi, hj, hli]
    · have hne : ¬(l = i ∧ l = j) := fun h => hi h.1.symm
      simp [E, Matrix.single_apply, hi, hj, hne]
  constructor
  · have hM1 : M₀ * (R₀ * E * R₀) = E * R₀ := by
      calc M₀ * (R₀ * E * R₀)
          = ((M₀ * R₀) * E) * R₀ := by simp only [mul_assoc]
        _ = E * R₀ := by rw [hMR, one_mul]
    have hE1 : E * (R₀ * E * R₀) = R₀ l l • (E * R₀) := by
      calc E * (R₀ * E * R₀)
          = (E * R₀ * E) * R₀ := by simp only [mul_assoc]
        _ = (R₀ l l • E) * R₀ := by rw [hERE]
        _ = R₀ l l • (E * R₀) := by rw [smul_mul_assoc]
    have hT2 : M₀ * (c • (R₀ * E * R₀)) = c • (E * R₀) := by
      rw [mul_smul_comm, hM1]
    have hT3 : (w • E) * R₀ = w • (E * R₀) := by
      rw [smul_mul_assoc]
    have hT4 : (w • E) * (c • (R₀ * E * R₀)) = (w * c * R₀ l l) • (E * R₀) := by
      rw [smul_mul_assoc, mul_smul_comm, hE1, smul_smul, smul_smul]
    calc diagPerturb M₀ l w * Rw
        = (M₀ + w • E) * (R₀ - c • (R₀ * E * R₀)) := by rw [diagPerturb, hRw]
      _ = (M₀ * R₀ - M₀ * (c • (R₀ * E * R₀))) +
            ((w • E) * R₀ - (w • E) * (c • (R₀ * E * R₀))) := by
          rw [add_mul, mul_sub, mul_sub]
      _ = (1 - c • (E * R₀)) + (w • (E * R₀) - (w * c * R₀ l l) • (E * R₀)) := by
          rw [hMR, hT2, hT3, hT4]
      _ = 1 + (w - c - w * c * R₀ l l) • (E * R₀) := by
          rw [sub_smul, sub_smul]
          abel
      _ = 1 := by rw [hc1, zero_smul, add_zero]
  · have hM2 : (R₀ * E * R₀) * M₀ = R₀ * E := by
      calc (R₀ * E * R₀) * M₀
          = (R₀ * E) * (R₀ * M₀) := by simp only [mul_assoc]
        _ = R₀ * E := by rw [hRM, mul_one]
    have hE2 : (R₀ * E * R₀) * E = R₀ l l • (R₀ * E) := by
      calc (R₀ * E * R₀) * E
          = R₀ * (E * R₀ * E) := by simp only [mul_assoc]
        _ = R₀ * (R₀ l l • E) := by rw [hERE]
        _ = R₀ l l • (R₀ * E) := by rw [mul_smul_comm]
    have hS2 : R₀ * (w • E) = w • (R₀ * E) := by
      rw [mul_smul_comm]
    have hS3 : (c • (R₀ * E * R₀)) * M₀ = c • (R₀ * E) := by
      rw [smul_mul_assoc, hM2]
    have hS4 : (c • (R₀ * E * R₀)) * (w • E) = (c * w * R₀ l l) • (R₀ * E) := by
      rw [smul_mul_assoc, mul_smul_comm, hE2, smul_smul, smul_smul]
    calc Rw * diagPerturb M₀ l w
        = (R₀ - c • (R₀ * E * R₀)) * (M₀ + w • E) := by rw [diagPerturb, hRw]
      _ = (R₀ * M₀ + R₀ * (w • E)) -
            ((c • (R₀ * E * R₀)) * M₀ + (c • (R₀ * E * R₀)) * (w • E)) := by
          rw [sub_mul, mul_add, mul_add]
      _ = (1 + w • (R₀ * E)) - (c • (R₀ * E) + (c * w * R₀ l l) • (R₀ * E)) := by
          rw [hRM, hS2, hS3, hS4]
      _ = 1 + (w - c - c * w * R₀ l l) • (R₀ * E) := by
          rw [sub_smul, sub_smul]
          abel
      _ = 1 := by rw [hc2, zero_smul, add_zero]

/-- Rank-one resolvent entry stability on `[-r_N, r_N]` (Section 7):
if `‖R₀ i j‖ ≤ B` for all `i, j` and `2 * ‖w‖ * B ≤ 1`, then `1 + w * R₀ l l ≠ 0` and
every entry of the perturbed resolvent satisfies `‖Rw i j‖ ≤ 2 * B`. -/
theorem rank_one_resolvent_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ : Matrix ι ι ℂ) (l : ι) (w : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hR₀ : ∀ i j : ι, ‖R₀ i j‖ ≤ B) (hw : 2 * ‖w‖ * B ≤ 1) :
    1 + w * R₀ l l ≠ 0 ∧
    ∀ i j : ι, ‖R₀ i j - (w / (1 + w * R₀ l l)) * R₀ i l * R₀ l j‖ ≤ 2 * B := by
  have hwR : ‖w * R₀ l l‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have h1 : ‖w‖ * ‖R₀ l l‖ ≤ ‖w‖ * B :=
      mul_le_mul_of_nonneg_left (hR₀ l l) (norm_nonneg w)
    linarith
  have htri : (1 : ℝ) ≤ ‖1 + w * R₀ l l‖ + ‖w * R₀ l l‖ := by
    have hsub : (1 : ℂ) = (1 + w * R₀ l l) - w * R₀ l l := by ring
    calc (1 : ℝ)
        = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(1 + w * R₀ l l) - w * R₀ l l‖ := by rw [← hsub]
      _ ≤ ‖1 + w * R₀ l l‖ + ‖w * R₀ l l‖ := norm_sub_le _ _
  have hden_norm : (1 / 2 : ℝ) ≤ ‖1 + w * R₀ l l‖ := by linarith
  have hden_pos : 0 < ‖1 + w * R₀ l l‖ := by linarith
  have hden_ne : 1 + w * R₀ l l ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden_pos
    linarith
  refine ⟨hden_ne, fun i j => ?_⟩
  have h2w_nonneg : 0 ≤ 2 * ‖w‖ := mul_nonneg (by norm_num) (norm_nonneg w)
  have hdiv : ‖w‖ / ‖1 + w * R₀ l l‖ ≤ 2 * ‖w‖ := by
    rw [div_le_iff₀ hden_pos]
    have hm : (2 * ‖w‖) * (1 / 2 : ℝ) ≤ (2 * ‖w‖) * ‖1 + w * R₀ l l‖ :=
      mul_le_mul_of_nonneg_left hden_norm h2w_nonneg
    linarith
  have hstep1 : (‖w‖ / ‖1 + w * R₀ l l‖) * ‖R₀ i l‖ ≤ (2 * ‖w‖) * B :=
    mul_le_mul hdiv (hR₀ i l) (norm_nonneg _) h2w_nonneg
  have hstep2 : (‖w‖ / ‖1 + w * R₀ l l‖) * ‖R₀ i l‖ * ‖R₀ l j‖ ≤ (2 * ‖w‖ * B) * B :=
    mul_le_mul hstep1 (hR₀ l j) (norm_nonneg _) (mul_nonneg h2w_nonneg hB)
  have hstep3 : (2 * ‖w‖ * B) * B ≤ 1 * B :=
    mul_le_mul_of_nonneg_right hw hB
  have hterm : ‖(w / (1 + w * R₀ l l)) * R₀ i l * R₀ l j‖ ≤ B := by
    rw [norm_mul, norm_mul, norm_div]
    linarith
  calc ‖R₀ i j - (w / (1 + w * R₀ l l)) * R₀ i l * R₀ l j‖
      ≤ ‖R₀ i j‖ + ‖(w / (1 + w * R₀ l l)) * R₀ i l * R₀ l j‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hR₀ i j) hterm
    _ = 2 * B := by ring

/-- Exact 1st, 2nd, and 3rd derivatives of `w ↦ R_{xk}(w)` under rank-one diagonal perturbation
(Section 7):
`d^j/dw^j R_{xk}(w) = (-1)^j * j! * R_{xl}(w) * R_{ll}(w)^{j-1} * R_{lk}(w)` for `j = 1, 2, 3`. -/
theorem resolvent_rank_one_derivs_1_2_3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ : Matrix ι ι ℂ) (l x k : ι) (w : ℂ) (hden : 1 + w * R₀ l l ≠ 0) :
    let R : ℂ → ι → ι → ℂ := fun t i j =>
      R₀ i j - (t / (1 + t * R₀ l l)) * R₀ i l * R₀ l j
    HasDerivAt (fun t => R t x k) (-(R w x l * R w l k)) w ∧
    HasDerivAt (fun t => -(R t x l * R t l k)) (2 * R w x l * R w l l * R w l k) w ∧
    HasDerivAt (fun t => 2 * R t x l * R t l l * R t l k)
      (-(6 * R w x l * (R w l l) ^ 2 * R w l k)) w := by
  intro R
  have hD : (1 + w * R₀ l l) * (1 + w * R₀ l l)⁻¹ = 1 := mul_inv_cancel₀ hden
  have hR_col : ∀ a : ι, R w a l = R₀ a l * (1 + w * R₀ l l)⁻¹ := by
    intro a
    dsimp only [R]
    rw [div_eq_mul_inv]
    linear_combination -(R₀ a l * hD)
  have hR_row : ∀ b : ι, R w l b = R₀ l b * (1 + w * R₀ l l)⁻¹ := by
    intro b
    dsimp only [R]
    rw [div_eq_mul_inv]
    linear_combination -(R₀ l b * hD)
  have hR : ∀ i j : ι, HasDerivAt (fun t => R t i j) (-(R w i l * R w l j)) w := by
    intro i j
    have hg : HasDerivAt (fun t : ℂ => 1 + t * R₀ l l) (1 * R₀ l l) w :=
      ((hasDerivAt_id' w).mul_const (R₀ l l)).const_add (1 : ℂ)
    have hq : HasDerivAt (fun t : ℂ => t / (1 + t * R₀ l l))
        ((1 * (1 + w * R₀ l l) - w * (1 * R₀ l l)) / (1 + w * R₀ l l) ^ 2) w :=
      (hasDerivAt_id' w).fun_div hg hden
    have hm : HasDerivAt
        (fun t : ℂ => R₀ i j - (t / (1 + t * R₀ l l)) * R₀ i l * R₀ l j)
        (-((((1 * (1 + w * R₀ l l) - w * (1 * R₀ l l)) / (1 + w * R₀ l l) ^ 2) *
          R₀ i l) * R₀ l j)) w :=
      ((hq.mul_const (R₀ i l)).mul_const (R₀ l j)).const_sub (R₀ i j)
    refine hm.congr_deriv ?_
    rw [hR_col i, hR_row j, div_eq_mul_inv, sq, mul_inv]
    ring
  refine ⟨hR x k, ?_, ?_⟩
  · refine ((hR x l).fun_mul (hR l k)).fun_neg.congr_deriv ?_
    ring
  · refine ((((hR x l).const_mul (2 : ℂ)).fun_mul (hR l l)).fun_mul (hR l k)).congr_deriv ?_
    ring

private lemma nonneg_on_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {r : ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 r, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Icc 0 r, 0 ≤ f' t) :
    ∀ t ∈ Set.Icc 0 r, 0 ≤ f t := by
  have hcont : ContinuousOn f (Set.Icc 0 r) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) hcont
      (fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hnonneg x (interior_subset hx))
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : f 0 ≤ f t := hmono h0 ht ht.1
  linarith

private lemma taylor_third_order_upper_nonneg (F F₁ F₂ F₃ : ℝ → ℝ) (r M₃ : ℝ)
    (h1 : ∀ t ∈ Set.Icc 0 r, HasDerivAt F (F₁ t) t)
    (h2 : ∀ t ∈ Set.Icc 0 r, HasDerivAt F₁ (F₂ t) t)
    (h3 : ∀ t ∈ Set.Icc 0 r, HasDerivAt F₂ (F₃ t) t)
    (hF₃ : ∀ t ∈ Set.Icc 0 r, F₃ t ≤ M₃) :
    ∀ t ∈ Set.Icc 0 r,
      F t - (F 0 + F₁ 0 * t + (1 / 2 : ℝ) * F₂ 0 * t ^ 2) ≤ (M₃ / 6) * t ^ 3 := by
  have hh2 : ∀ t ∈ Set.Icc 0 r, 0 ≤ M₃ * t - (F₂ t - F₂ 0) := by
    apply nonneg_on_Icc_of_hasDerivAt_nonneg (f' := fun t => M₃ - F₃ t)
    · ring
    · intro t ht
      have hd1 := (hasDerivAt_id' t).const_mul M₃
      have hd2 := (h3 t ht).sub_const (F₂ 0)
      exact (hd1.fun_sub hd2).congr_deriv (by ring)
    · intro t ht
      linarith [hF₃ t ht]
  have hh1 : ∀ t ∈ Set.Icc 0 r,
      0 ≤ (M₃ / 2) * t ^ 2 - (F₁ t - (F₁ 0 + F₂ 0 * t)) := by
    apply nonneg_on_Icc_of_hasDerivAt_nonneg (f' := fun t => M₃ * t - (F₂ t - F₂ 0))
    · ring
    · intro t ht
      have hd1 := ((hasDerivAt_id' t).fun_pow 2).const_mul (M₃ / 2)
      have hd2 := ((hasDerivAt_id' t).const_mul (F₂ 0)).const_add (F₁ 0)
      have hd3 := (h2 t ht).fun_sub hd2
      exact (hd1.fun_sub hd3).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    · exact hh2
  have hh0 : ∀ t ∈ Set.Icc 0 r,
      0 ≤ (M₃ / 6) * t ^ 3 - (F t - (F 0 + F₁ 0 * t + (1 / 2 : ℝ) * F₂ 0 * t ^ 2)) := by
    apply nonneg_on_Icc_of_hasDerivAt_nonneg
      (f' := fun t => (M₃ / 2) * t ^ 2 - (F₁ t - (F₁ 0 + F₂ 0 * t)))
    · ring
    · intro t ht
      have hd1 := ((hasDerivAt_id' t).fun_pow 3).const_mul (M₃ / 6)
      have hd_lin := ((hasDerivAt_id' t).const_mul (F₁ 0)).const_add (F 0)
      have hd_quad := ((hasDerivAt_id' t).fun_pow 2).const_mul ((1 / 2 : ℝ) * F₂ 0)
      have hd_poly := hd_lin.fun_add hd_quad
      have hd_rem := (h1 t ht).fun_sub hd_poly
      exact (hd1.fun_sub hd_rem).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    · exact hh1
  intro t ht
  linarith [hh0 t ht]

private lemma taylor_third_order_nonneg (F F₁ F₂ F₃ : ℝ → ℝ) (r M₃ : ℝ)
    (h1 : ∀ t ∈ Set.Icc 0 r, HasDerivAt F (F₁ t) t)
    (h2 : ∀ t ∈ Set.Icc 0 r, HasDerivAt F₁ (F₂ t) t)
    (h3 : ∀ t ∈ Set.Icc 0 r, HasDerivAt F₂ (F₃ t) t)
    (hF₃ : ∀ t ∈ Set.Icc 0 r, |F₃ t| ≤ M₃)
    (u : ℝ) (hu : u ∈ Set.Icc 0 r) :
    |F u - (F 0 + F₁ 0 * u + (1 / 2 : ℝ) * F₂ 0 * u ^ 2)| ≤ (M₃ / 6) * u ^ 3 := by
  have hup : F u - (F 0 + F₁ 0 * u + (1 / 2 : ℝ) * F₂ 0 * u ^ 2) ≤ (M₃ / 6) * u ^ 3 :=
    taylor_third_order_upper_nonneg F F₁ F₂ F₃ r M₃ h1 h2 h3
      (fun t ht => (abs_le.mp (hF₃ t ht)).2) u hu
  have hlow_aux :
      (-F u) - ((-F 0) + (-F₁ 0) * u + (1 / 2 : ℝ) * (-F₂ 0) * u ^ 2) ≤ (M₃ / 6) * u ^ 3 :=
    taylor_third_order_upper_nonneg (fun t => -F t) (fun t => -F₁ t)
      (fun t => -F₂ t) (fun t => -F₃ t) r M₃
      (fun t ht => (h1 t ht).fun_neg)
      (fun t ht => (h2 t ht).fun_neg)
      (fun t ht => (h3 t ht).fun_neg)
      (fun t ht => by linarith [(abs_le.mp (hF₃ t ht)).1]) u hu
  simp only [neg_mul, mul_neg] at hlow_aux
  rw [abs_le]
  constructor
  · linarith
  · exact hup

/-- Third-order real Taylor remainder bound on a closed interval `[-r, r]` (Section 7):
for `F : ℝ → ℝ` with continuous derivatives `F', F'', F'''` on `[-r, r]` and `|F'''(t)| ≤ M₃`,
`|F(w) - (F(0) + F'(0) w + ½ F''(0) w^2)| ≤ (M₃ / 6) * |w|^3` for all `|w| ≤ r`. -/
theorem taylor_third_order_bound (F F₁ F₂ F₃ : ℝ → ℝ) (r M₃ : ℝ)
    (hr : 0 ≤ r) (hM₃ : 0 ≤ M₃)
    (h1 : ∀ t ∈ Set.Icc (-r) r, HasDerivAt F (F₁ t) t)
    (h2 : ∀ t ∈ Set.Icc (-r) r, HasDerivAt F₁ (F₂ t) t)
    (h3 : ∀ t ∈ Set.Icc (-r) r, HasDerivAt F₂ (F₃ t) t)
    (hF₃ : ∀ t ∈ Set.Icc (-r) r, |F₃ t| ≤ M₃)
    (w : ℝ) (hw : |w| ≤ r) :
    |F w - (F 0 + F₁ 0 * w + (1 / 2 : ℝ) * F₂ 0 * w ^ 2)| ≤ (M₃ / 6) * |w| ^ 3 := by
  have hsub : Set.Icc 0 r ⊆ Set.Icc (-r) r := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  by_cases hw0 : 0 ≤ w
  · have hw_mem : w ∈ Set.Icc 0 r := ⟨hw0, (abs_le.mp hw).2⟩
    rw [abs_of_nonneg hw0]
    exact taylor_third_order_nonneg F F₁ F₂ F₃ r M₃
      (fun t ht => h1 t (hsub ht))
      (fun t ht => h2 t (hsub ht))
      (fun t ht => h3 t (hsub ht))
      (fun t ht => hF₃ t (hsub ht))
      w hw_mem
  · push_neg at hw0
    have hnw0 : 0 ≤ -w := by linarith
    have hnw_mem : -w ∈ Set.Icc 0 r := ⟨hnw0, by linarith [(abs_le.mp hw).1]⟩
    have hmem_neg : ∀ t ∈ Set.Icc 0 r, -t ∈ Set.Icc (-r) r :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : ∀ (g g' : ℝ → ℝ),
        (∀ s ∈ Set.Icc (-r) r, HasDerivAt g (g' s) s) →
        ∀ t ∈ Set.Icc 0 r, HasDerivAt (fun x => g (-x)) (-g' (-t)) t := by
      intro g g' hg t ht
      exact (HasDerivAt.comp t (hg (-t) (hmem_neg t ht))
        (hasDerivAt_id' t).fun_neg).congr_deriv (by ring)
    have hneg_bound := taylor_third_order_nonneg
      (fun x => F (-x)) (fun x => -F₁ (-x)) (fun x => F₂ (-x)) (fun x => -F₃ (-x)) r M₃
      (hcomp F F₁ h1)
      (fun t ht => ((hcomp F₁ F₂ h2 t ht).fun_neg).congr_deriv (neg_neg _))
      (hcomp F₂ F₃ h3)
      (fun t ht => by simpa only [abs_neg] using hF₃ (-t) (hmem_neg t ht))
      (-w) hnw_mem
    have hrew : F (- -w) - (F (-0) + -F₁ (-0) * -w + (1 / 2 : ℝ) * F₂ (-0) * (-w) ^ 2) =
        F w - (F 0 + F₁ 0 * w + (1 / 2 : ℝ) * F₂ 0 * w ^ 2) := by
      simp only [neg_zero, neg_neg]
      ring
    rw [hrew] at hneg_bound
    rwa [abs_of_neg hw0]

/-- Rank-one symmetric outer-product uniqueness up to sign (Section 7):
`outerSelf u = outerSelf v ↔ u = v ∨ u = -v` for any real vectors `u, v : F → ℝ`. -/
theorem outerSelf_eq_iff_eq_or_neg {F : Type*} (u v : F → ℝ) :
    outerSelf u = outerSelf v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hij : ∀ i j : F, u i * u j = v i * v j := fun i j => by
      simpa only [outerSelf, Matrix.of_apply] using congr_arg (fun M : Matrix F F ℝ => M i j) h
    by_cases hu : ∃ i₀ : F, u i₀ ≠ 0
    · rcases hu with ⟨i₀, hi₀⟩
      have hsq : (u i₀ - v i₀) * (u i₀ + v i₀) = 0 := by
        linear_combination hij i₀ i₀
      rcases mul_eq_zero.mp hsq with hsub | hadd
      · left
        have hv₀ : v i₀ = u i₀ := by linarith
        funext j
        have hmul : u i₀ * u j = u i₀ * v j := by
          rw [hij i₀ j, hv₀]
        exact mul_left_cancel₀ hi₀ hmul
      · right
        have hv₀ : v i₀ = -u i₀ := by linarith
        funext j
        simp only [Pi.neg_apply]
        have hmul : u i₀ * u j = u i₀ * (-v j) := by
          calc u i₀ * u j
              = v i₀ * v j := hij i₀ j
            _ = (-u i₀) * v j := by rw [hv₀]
            _ = u i₀ * (-v j) := by ring
        exact mul_left_cancel₀ hi₀ hmul
    · left
      have hu0 : ∀ i : F, u i = 0 := fun i =>
        Classical.not_not.mp fun hne => hu ⟨i, hne⟩
      funext j
      have hvj2 : v j * v j = 0 := by
        have hjj := hij j j
        rw [hu0 j, zero_mul] at hjj
        exact hjj.symm
      have hvj : v j = 0 := mul_self_eq_zero.mp hvj2
      rw [hu0 j, hvj]
  · rintro (rfl | rfl)
    · rfl
    · ext i j
      simp [outerSelf]

/-- Trace of `outerSelf u` equals the squared Euclidean norm `∑ x, (u x)^2` (Section 7). -/
theorem trace_outerSelf_eq_sum_sq {F : Type*} [Fintype F] (u : F → ℝ) :
    Matrix.trace (outerSelf u) = ∑ x : F, (u x) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, outerSelf, Matrix.of_apply, sq]

/-- Positive semidefiniteness and symmetry of `outerSelf u` (Section 7):
for every `u, w : F → ℝ`, `(outerSelf u).IsSymm` and `0 ≤ ∑ i, ∑ j, w i * outerSelf u i j * w j`. -/
theorem outerSelf_symm_psd {F : Type*} [Fintype F] (u : F → ℝ) :
    (outerSelf u).IsSymm ∧
    ∀ w : F → ℝ, 0 ≤ ∑ i : F, ∑ j : F, w i * outerSelf u i j * w j := by
  constructor
  · exact Matrix.IsSymm.ext fun i j => by
      simp only [outerSelf, Matrix.of_apply]
      ring
  · intro w
    have hsq : (∑ i : F, ∑ j : F, w i * outerSelf u i j * w j) = (∑ i : F, w i * u i) ^ 2 := by
      simp only [outerSelf, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsq]
    exact sq_nonneg _

/-- Poisson kernel positivity and integral over `ℝ` equals `1` (Section 7). -/
theorem poissonKernel_pos_and_integral (b : ℝ) (hb : 0 < b) :
    (∀ s : ℝ, 0 < poissonKernel b s) ∧
    (∫ s : ℝ, poissonKernel b s) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro s
    unfold poissonKernel
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hb2 : 0 < b ^ 2 := by
      rw [sq]
      exact mul_pos hb hb
    have hsum : 0 < s ^ 2 + b ^ 2 := by linarith
    exact div_pos hb (mul_pos hpi hsum)
  · have hfun : (fun s : ℝ => poissonKernel b s) =
        fun s : ℝ => (Real.pi * b)⁻¹ * (1 + (b⁻¹ * s) ^ 2)⁻¹ := by
      funext s
      unfold poissonKernel
      have h1 : (Real.pi * b) * (1 + (b⁻¹ * s) ^ 2) = (Real.pi * (s ^ 2 + b ^ 2)) / b := by
        rw [eq_div_iff hb.ne']
        calc (Real.pi * b) * (1 + (b⁻¹ * s) ^ 2) * b
            = Real.pi * b ^ 2 + Real.pi * (b⁻¹ * b) ^ 2 * s ^ 2 := by ring
          _ = Real.pi * b ^ 2 + Real.pi * 1 ^ 2 * s ^ 2 := by rw [inv_mul_cancel₀ hb.ne']
          _ = Real.pi * (s ^ 2 + b ^ 2) := by ring
      have h2 := congr_arg Inv.inv h1.symm
      rwa [inv_div, mul_inv] at h2
    rw [hfun, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq,
      abs_of_pos (inv_pos.mpr hb), div_inv_eq_mul,
      inv_mul_cancel₀ (mul_ne_zero hpi.ne' hb.ne')]

end AndersonRandomWaves
