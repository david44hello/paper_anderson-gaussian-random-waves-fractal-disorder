-- Copyright (C) the author 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import AndersonRandomWaves.Proofs.WeightedElimination
public import AndersonRandomWaves.Proofs.LindebergAndRecovery
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Full Weighted Elimination Moment Bound (Lemma 2.3)

Completes the full probabilistic statement of Lemma 2.3 (`lem:boxelim`, Section 2 of the paper)
on top of the already-proved deterministic/1D ingredients in `WeightedElimination.lean` and
`sherman_morrison_diag` in `LindebergAndRecovery.lean`.

Uses the row-replacement embedding on a fixed ambient index set `ι`:
dropping equation `j` and prescribing unknown `y_i = q * d_i` replaces row `j` of the matrix
by `e_iᵀ` and entry `j` of `z` by `q * d_i`. This preserves the exact same diagonal perturbation
structure `A₀ + diag(V|_{J'})` (unifying fixed and unfixed `y_j` in one Sherman–Morrison formula!).

Four-step decomposition:
1. `row_replace_pivot_inverse`: replacing row `j` of `M` by `e_iᵀ` and `z j` by `y_i'` produces
   an invertible matrix `M_new` whose inverse on `(ι \ {i}) × (ι \ {j})` equals the Schur pivot
   reduced inverse `T'`, and whose solution `M_new⁻¹ *ᵥ z_new` equals `y'`.
2. `diag_perturb_coord_fractional_linear`: varying a single diagonal entry `V_j` in `M₀ + V_j E_{jj}`
   makes `y_i(v) / d_i` fractional linear in `v` on the invertibility set with derivative modulus
   `|B_{ij}(v)| * |y_j(v) / d_j|`.
3. `weighted_elim_single_var_pmoment`: integrating `|B_{ij}(v)|^p` on `{T exists, |y_i/d_i| ≤ 3,
   |y_j/d_j| ≥ 1/4}` against a Frostman probability measure `μ_j` gives `≤ C₁(C_F, α_F)`.
4. `lemma_2_3_weighted_elimination`: full induction on `n = |J'|` over the product measure
   `Measure.pi μ`, proving `𝔼[1_𝒰 * max_{|I'|=k, I' ⊆ R} |det B_{I'J}|^p] ≤ (C * k^4)^k`
   for a constant `C > 0` depending only on `(C_F, α_F)`.
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Matrix BigOperators Finset
open scoped ENNReal

/-- Replace row `j` of matrix `M` by the standard basis vector `e_iᵀ`. -/
def replaceRowWithBasis {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℝ) (j i : ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun r c => if r = j then (if c = i then 1 else 0) else M r c

/-- Real rank-one diagonal perturbation `v • E_{jj}`. -/
def diagPerturbR {ι : Type*} [DecidableEq ι] (j : ι) (v : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun l => if l = j then v else 0)

/-- Clean nonnegative version of the maximum absolute weighted `|J'|`-minor of `T` on `R' × J'`:
returns `0` if `R'.card < J'.card`, and `1` if `J' = ∅`. -/
noncomputable def maxWeightedMinorNN {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (d : ι → ℝ) (R' J' : Finset ι) : ℝ :=
  let B : Matrix ι ι ℝ := Matrix.of fun l m => T l m * d m / d l
  (R'.powersetCard J'.card).fold max (0 : ℝ) (fun (I' : Finset ι) =>
    if hcard : I'.card = J'.card then
      let eI : Fin J'.card ≃ I' := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
      let eJ : Fin J'.card ≃ J' := (Fintype.equivFinOfCardEq (Fintype.card_coe J')).symm
      |(Matrix.of fun a b : Fin J'.card => B (eI a).1 (eJ b).1).det|
    else 0)

/-- Step 1: Replacing row `j` of invertible `M` by `e_iᵀ` (when `M⁻¹ i j ≠ 0`) yields an
invertible matrix `M_new` whose inverse agrees on `(ι \ {i}) × (ι \ {j})` with the Schur
pivot reduced inverse `T' l m = T l m - T l j * T i m / T i j`, and whose solution to
`M_new *ᵥ y' = Function.update z j y_i'` satisfies `y' l = y l + (T l j / T i j) * (y_i' - y i)`. -/
theorem row_replace_pivot_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (z : ι → ℝ) (i j : ι)
    (hpivot : M⁻¹ i j ≠ 0) (y_i' : ℝ) :
    let T := M⁻¹
    let M_new := replaceRowWithBasis M j i
    let z_new := Function.update z j y_i'
    IsUnit M_new.det ∧
    (∀ l m : ι, l ≠ i → m ≠ j →
      M_new⁻¹ l m = T l m - T l j * T i m / T i j) ∧
    (∀ l : ι, (M_new⁻¹ *ᵥ z_new) l = (T *ᵥ z) l + (T l j / T i j) * (y_i' - (T *ᵥ z) i)) := by
  intro T M_new z_new
  let T_new : Matrix ι ι ℝ :=
    Matrix.of fun l m =>
      if m = j then T l j / T i j else T l m - T l j * T i m / T i j
  have hMT : M * T = 1 := Matrix.mul_nonsing_inv M hM
  have hMT_entry : ∀ r m : ι, ∑ l : ι, M r l * T l m = if r = m then 1 else 0 := by
    intro r m
    have h := congr_fun (congr_fun hMT r) m
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  have hMT_new : M_new * T_new = 1 := by
    ext r m
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : r = j
    · rw [hr]
      have hrow : ∑ l : ι, M_new j l * T_new l m = T_new i m := by
        simp only [M_new, replaceRowWithBasis, Matrix.of_apply, ↓reduceIte,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      rw [hrow]
      have hTij : T i j ≠ 0 := hpivot
      by_cases hm : m = j
      · rw [hm]
        simp only [T_new, Matrix.of_apply, ↓reduceIte]
        exact div_self hTij
      · have hne : j ≠ m := fun h => hm h.symm
        simp only [T_new, Matrix.of_apply, if_neg hm, if_neg hne]
        rw [mul_div_cancel_left₀ (T i m) hTij, sub_self]
    · have hrow : ∀ l : ι, M_new r l = M r l := by
        intro l
        simp only [M_new, replaceRowWithBasis, Matrix.of_apply, if_neg hr]
      simp_rw [hrow]
      by_cases hm : m = j
      · rw [hm]
        simp only [T_new, Matrix.of_apply, ↓reduceIte, if_neg hr]
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hMT_entry r j, if_neg hr, zero_div]
      · simp only [T_new, Matrix.of_apply, if_neg hm]
        have hcalc : ∀ l : ι,
            M r l * (T l m - T l j * T i m / T i j) =
              M r l * T l m - (M r l * T l j) * (T i m / T i j) := by
          intro l
          ring
        simp_rw [hcalc]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hMT_entry r m, hMT_entry r j,
          if_neg hr, zero_mul, sub_zero]
  have hM_new_unit : IsUnit M_new.det := Matrix.isUnit_det_of_right_inverse hMT_new
  have hM_new_inv : M_new⁻¹ = T_new := Matrix.inv_eq_right_inv hMT_new
  refine ⟨hM_new_unit, ?_, ?_⟩
  · intro l m _ hm
    rw [hM_new_inv]
    simp only [T_new, Matrix.of_apply, if_neg hm]
  · intro l
    rw [hM_new_inv]
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [← Finset.add_sum_erase Finset.univ (fun m => T_new l m * z_new m) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun m => T l m * z m) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun m => T i m * z m) (Finset.mem_univ j)]
    have hzj : z_new j = y_i' := Function.update_self j y_i' z
    have hTj : T_new l j = T l j / T i j := by
      simp only [T_new, Matrix.of_apply, ↓reduceIte]
    have hsum : ∑ m ∈ Finset.univ.erase j, T_new l m * z_new m =
        (∑ m ∈ Finset.univ.erase j, T l m * z m) -
          (T l j / T i j) * (∑ m ∈ Finset.univ.erase j, T i m * z m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ne : m ≠ j := Finset.ne_of_mem_erase hm
      have hzm : z_new m = z m := Function.update_of_ne hm_ne y_i' z
      simp only [T_new, Matrix.of_apply, if_neg hm_ne, hzm]
      ring
    rw [hzj, hTj, hsum]
    have hcancel : (T l j / T i j) * (T i j * z j) = T l j * z j := by
      rw [← mul_assoc, div_mul_cancel₀ (T l j) hpivot]
    linarith [hcancel]

private lemma diagPerturbR_add {ι : Type*} [DecidableEq ι] (j : ι) (v₁ v₂ : ℝ) :
    diagPerturbR j v₁ + diagPerturbR j v₂ = diagPerturbR j (v₁ + v₂) := by
  ext r c
  simp only [diagPerturbR, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

private lemma diagPerturbR_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (t : ℝ) (B : Matrix ι ι ℝ) (r c : ι) :
    (diagPerturbR j t * B) r c = if r = j then t * B j c else 0 := by
  simp only [diagPerturbR, Matrix.diagonal_mul, ite_mul, zero_mul]
  split_ifs with hr
  · rw [hr]
  · rfl

private lemma sherman_morrison_diagR_den_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (hA₀ : IsUnit A₀.det) (j : ι) (t : ℝ)
    (hAt : IsUnit (A₀ + diagPerturbR j t).det) :
    1 + t * A₀⁻¹ j j ≠ 0 := by
  intro hden
  let T₀ := A₀⁻¹
  have hAT : A₀ * T₀ = 1 := Matrix.mul_nonsing_inv A₀ hA₀
  let P := (A₀ + diagPerturbR j t) * T₀
  have hP_col : ∀ r : ι, P r j = 0 := by
    intro r
    have h1 : P r j = (A₀ * T₀) r j + (diagPerturbR j t * T₀) r j := by
      simp only [P, Matrix.add_mul, Matrix.add_apply]
    rw [h1, hAT, Matrix.one_apply, diagPerturbR_mul_apply]
    by_cases hr : r = j
    · simp only [hr, ↓reduceIte]
      exact hden
    · simp only [if_neg hr, add_zero]
  have hT₀_eq : (A₀ + diagPerturbR j t)⁻¹ * P = T₀ := by
    simp only [P, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul]
  have h10 : (A₀ * T₀) j j = 0 := by
    rw [← hT₀_eq, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hP_col r, mul_zero]
  have h11 : (A₀ * T₀) j j = 1 := by
    rw [hAT, Matrix.one_apply, if_pos rfl]
  linarith

private lemma sherman_morrison_diagR_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (hA₀ : IsUnit A₀.det) (j : ι) (t : ℝ)
    (hden : 1 + t * A₀⁻¹ j j ≠ 0) :
    (A₀ + diagPerturbR j t)⁻¹ =
      Matrix.of fun r c => A₀⁻¹ r c - (t / (1 + t * A₀⁻¹ j j)) * A₀⁻¹ r j * A₀⁻¹ j c := by
  let T₀ := A₀⁻¹
  have hAT : A₀ * T₀ = 1 := Matrix.mul_nonsing_inv A₀ hA₀
  have hAT_entry : ∀ r c : ι, ∑ l : ι, A₀ r l * T₀ l c = if r = c then 1 else 0 := by
    intro r c
    have h := congr_fun (congr_fun hAT r) c
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  let T_t : Matrix ι ι ℝ :=
    Matrix.of fun r c => T₀ r c - (t / (1 + t * T₀ j j)) * T₀ r j * T₀ j c
  suffices hmul : (A₀ + diagPerturbR j t) * T_t = 1 from Matrix.inv_eq_right_inv hmul
  ext r c
  have hsplit : ((A₀ + diagPerturbR j t) * T_t) r c =
      (A₀ * T_t) r c + (diagPerturbR j t * T_t) r c := by
    simp only [Matrix.add_mul, Matrix.add_apply]
  rw [hsplit, Matrix.one_apply, diagPerturbR_mul_apply, Matrix.mul_apply]
  have hrow : ∑ l : ι, A₀ r l * T_t l c =
      (if r = c then 1 else 0) -
        (if r = j then 1 else 0) * ((t / (1 + t * T₀ j j)) * T₀ j c) := by
    have hcalc : ∀ l : ι, A₀ r l * T_t l c =
        A₀ r l * T₀ l c - (A₀ r l * T₀ l j) * ((t / (1 + t * T₀ j j)) * T₀ j c) := by
      intro l
      simp only [T_t, Matrix.of_apply]
      ring
    simp_rw [hcalc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hAT_entry r c, hAT_entry r j]
  rw [hrow]
  by_cases hr : r = j
  · rw [hr]
    simp only [↓reduceIte, T_t, Matrix.of_apply]
    have hden' : 1 + t * T₀ j j ≠ 0 := hden
    field_simp
    ring
  · simp only [if_neg hr, zero_mul, sub_zero, add_zero]

/-- Step 2: Single-variable diagonal perturbation fractional-linearity and derivative identity:
for any base matrix `M₀`, RHS `z`, positive weights `d i, d j`, and indices `i, j`, either
`M₀ + v E_{jj}` is never invertible for any `v : ℝ`, or there exist `a b c e : ℝ` such that
for EVERY `v : ℝ` where `IsUnit (M₀ + diagPerturb j v).det`:
- `c * v + e ≠ 0`,
- `((M₀ + diagPerturb j v)⁻¹ *ᵥ z) i / d i = (a * v + b) / (c * v + e)`, and
- `|(a * e - b * c) / (c * v + e) ^ 2| =
   |((M₀ + diagPerturb j v)⁻¹ i j * d j / d i)| * |((M₀ + diagPerturb j v)⁻¹ *ᵥ z) j / d j|`. -/
theorem diag_perturb_coord_fractional_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ : Matrix ι ι ℝ) (z : ι → ℝ) (i j : ι) (di dj : ℝ) (hdi : 0 < di) (hdj : 0 < dj) :
    (∀ v : ℝ, ¬ IsUnit (M₀ + diagPerturbR j v).det) ∨
    ∃ a b c e : ℝ, ∀ v : ℝ, IsUnit (M₀ + diagPerturbR j v).det →
      c * v + e ≠ 0 ∧
      ((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) i / di = (a * v + b) / (c * v + e) ∧
      |(a * e - b * c) / (c * v + e) ^ 2| =
        |((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| *
          |((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) j / dj| := by
  by_cases hex : ∃ v₀ : ℝ, IsUnit (M₀ + diagPerturbR j v₀).det
  · rcases hex with ⟨v₀, hv₀⟩
    refine Or.inr ?_
    let A₀ : Matrix ι ι ℝ := M₀ + diagPerturbR j v₀
    let T₀ : Matrix ι ι ℝ := A₀⁻¹
    let y₀ : ι → ℝ := T₀ *ᵥ z
    let c : ℝ := T₀ j j
    let e : ℝ := 1 - v₀ * T₀ j j
    let a : ℝ := (y₀ i * T₀ j j - T₀ i j * y₀ j) / di
    let b : ℝ := (y₀ i * (1 - v₀ * T₀ j j) + v₀ * T₀ i j * y₀ j) / di
    refine ⟨a, b, c, e, fun v hv => ?_⟩
    let t : ℝ := v - v₀
    have hMv : M₀ + diagPerturbR j v = A₀ + diagPerturbR j t := by
      simp only [A₀, t, add_assoc, diagPerturbR_add, add_sub_cancel]
    have hAt : IsUnit (A₀ + diagPerturbR j t).det := hMv ▸ hv
    have hden_t : 1 + t * T₀ j j ≠ 0 := sherman_morrison_diagR_den_ne_zero A₀ hv₀ j t hAt
    have hden_eq : c * v + e = 1 + t * T₀ j j := by
      dsimp only [c, e, t]
      ring
    have hden : c * v + e ≠ 0 := hden_eq ▸ hden_t
    have hden_t' : 1 + (v - v₀) * T₀ j j ≠ 0 := hden_t
    have hden' : T₀ j j * v + (1 - v₀ * T₀ j j) ≠ 0 := hden
    have hinv : (M₀ + diagPerturbR j v)⁻¹ =
        Matrix.of fun r m => T₀ r m - (t / (1 + t * T₀ j j)) * T₀ r j * T₀ j m := by
      rw [hMv]
      exact sherman_morrison_diagR_inv A₀ hv₀ j t hden_t
    have hy_entry : ∀ r : ι, ((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) r =
        y₀ r - (t / (1 + t * T₀ j j)) * T₀ r j * y₀ j := by
      intro r
      rw [hinv, Matrix.mulVec_apply_eq_sum]
      have hcalc : ∀ m : ι,
          (T₀ r m - (t / (1 + t * T₀ j j)) * T₀ r j * T₀ j m) * z m =
            T₀ r m * z m - ((t / (1 + t * T₀ j j)) * T₀ r j) * (T₀ j m * z m) := by
        intro m
        ring
      simp only [Matrix.of_apply]
      simp_rw [hcalc]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hyr : ∑ m : ι, T₀ r m * z m = y₀ r := rfl
      have hyj : ∑ m : ι, T₀ j m * z m = y₀ j := rfl
      rw [hyr, hyj]
    have hdi_ne : di ≠ 0 := hdi.ne'
    have hdj_ne : dj ≠ 0 := hdj.ne'
    refine ⟨hden, ?_, ?_⟩
    · rw [hy_entry i, hden_eq]
      dsimp only [a, b, t]
      field_simp
      ring
    · have hTij : (M₀ + diagPerturbR j v)⁻¹ i j = T₀ i j / (c * v + e) := by
        rw [hinv, hden_eq]
        simp only [Matrix.of_apply]
        field_simp
        ring
      have hyj_val : ((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) j = y₀ j / (c * v + e) := by
        rw [hy_entry j, hden_eq]
        field_simp
        ring
      rw [hTij, hyj_val, ← abs_mul]
      have halg : (a * e - b * c) / (c * v + e) ^ 2 =
          - ((T₀ i j / (c * v + e) * dj / di) * (y₀ j / (c * v + e) / dj)) := by
        dsimp only [a, b, c, e]
        field_simp
        ring
      rw [halg, abs_neg]
  · push_neg at hex
    exact Or.inl hex

/-- Step 3: Conditional single-variable Frostman `p`-moment bound for `|B_{ij}|`:
under `HasFrostmanBound μ C_F α_F` with `p = α_F / 2`, integrating `|B_{ij}(v)|^p` over the set
where `M₀ + diagPerturbR j v` is invertible, `|y_i(v) / d_i| ≤ 3`, and `|y_j(v) / d_j| ≥ 1 / 4`
is bounded by `1 + 4 * C_F * 12 ^ α_F` (independent of `M₀, z, i, j, d`). -/
theorem weighted_elim_single_var_pmoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {C_F α_F : ℝ}
    (hF : HasFrostmanBound μ C_F α_F)
    (M₀ : Matrix ι ι ℝ) (z : ι → ℝ) (i j : ι) (di dj : ℝ) (hdi : 0 < di) (hdj : 0 < dj) :
    let p : ℝ := α_F / 2
    let E : Set ℝ := {v | IsUnit (M₀ + diagPerturbR j v).det ∧
      |((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) i / di| ≤ 3 ∧
      (1 / 4 : ℝ) ≤ |((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) j / dj|}
    (∫⁻ v : ℝ, E.indicator
      (fun v => ENNReal.ofReal (|((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| ^ p)) v ∂μ) ≤
      ENNReal.ofReal (1 + 4 * C_F * (12 : ℝ) ^ α_F) := by
  intro p E
  have hα0 : 0 < α_F := hF.2.1
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    linarith
  rcases diag_perturb_coord_fractional_linear M₀ z i j di dj hdi hdj with hno | ⟨a, b, c, e, hfl⟩
  · have hzero : ∀ v : ℝ, E.indicator
        (fun v => ENNReal.ofReal (|((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| ^ p)) v = 0 := by
      intro v
      exact Set.indicator_of_notMem (fun hv => hno v hv.1) _
    simp_rw [hzero]
    rw [lintegral_zero]
    exact zero_le
  · let E_fl : Set ℝ := {v : ℝ | c * v + e ≠ 0 ∧ |(a * v + b) / (c * v + e)| ≤ 3}
    have hmono : ∀ v : ℝ,
        E.indicator
          (fun v => ENNReal.ofReal (|((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| ^ p)) v ≤
        E_fl.indicator
          (fun v => ENNReal.ofReal ((4 * |(a * e - b * c) / (c * v + e) ^ 2|) ^ p)) v := by
      intro v
      by_cases hv : v ∈ E
      · have hunit := hv.1
        have hyi := hv.2.1
        have hyj := hv.2.2
        obtain ⟨hden, hyi_eq, hderiv⟩ := hfl v hunit
        have hv_fl : v ∈ E_fl := ⟨hden, hyi_eq ▸ hyi⟩
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv_fl]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0)
        have hmul : |((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| * (1 / 4 : ℝ) ≤
            |((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| *
              |((M₀ + diagPerturbR j v)⁻¹ *ᵥ z) j / dj| :=
          mul_le_mul_of_nonneg_left hyj (abs_nonneg _)
        rw [← hderiv] at hmul
        linarith
      · rw [Set.indicator_of_notMem hv]
        exact zero_le
    calc (∫⁻ v : ℝ, E.indicator
            (fun v => ENNReal.ofReal (|((M₀ + diagPerturbR j v)⁻¹ i j * dj / di)| ^ p)) v ∂μ)
        ≤ ∫⁻ v : ℝ, E_fl.indicator
            (fun v => ENNReal.ofReal ((4 * |(a * e - b * c) / (c * v + e) ^ 2|) ^ p)) v ∂μ :=
          lintegral_mono hmono
      _ ≤ ∫⁻ v in E_fl,
            ENNReal.ofReal ((4 * |(a * e - b * c) / (c * v + e) ^ 2|) ^ p) ∂μ :=
          lintegral_indicator_le _ E_fl
      _ ≤ ENNReal.ofReal (1 + 2 * C_F * (12 : ℝ) ^ α_F * (1 / (1 - p / α_F))) :=
          frostman_fractional_linear_pmoment hF a b c e
      _ = ENNReal.ofReal (1 + 4 * C_F * (12 : ℝ) ^ α_F) := by
          congr 1
          have hα_ne : α_F ≠ 0 := hα0.ne'
          have hp_div : p / α_F = 1 / 2 := by
            dsimp only [p]
            field_simp
          rw [hp_div]
          ring

private lemma maxWeightedMinorNN_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (d : ι → ℝ) (R' J' : Finset ι) :
    0 ≤ maxWeightedMinorNN T d R' J' := by
  unfold maxWeightedMinorNN
  dsimp only
  exact (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

private lemma maxWeightedMinorNN_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (d : ι → ℝ) (R' : Finset ι) :
    maxWeightedMinorNN T d R' ∅ = 1 := by
  unfold maxWeightedMinorNN
  dsimp only
  apply le_antisymm
  · refine (Finset.fold_max_le 1).mpr ⟨by norm_num, fun I' _ => ?_⟩
    by_cases hcard : I'.card = (∅ : Finset ι).card
    · rw [dif_pos hcard]
      have hcard0 : Fintype.card (Fin (∅ : Finset ι).card) = 0 := by
        rw [Fintype.card_fin, Finset.card_empty]
      rw [Matrix.det_eq_one_of_card_eq_zero hcard0, abs_one]
    · rw [dif_neg hcard]
      norm_num
  · refine (Finset.le_fold_max 1).mpr (Or.inr ⟨∅, ?_, ?_⟩)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.empty_subset R', rfl⟩
    · rw [dif_pos rfl]
      have hcard0 : Fintype.card (Fin (∅ : Finset ι).card) = 0 := by
        rw [Fintype.card_fin, Finset.card_empty]
      rw [Matrix.det_eq_one_of_card_eq_zero hcard0, abs_one]

private lemma le_maxWeightedMinorNN_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (T : Matrix ι ι ℝ) (d : ι → ℝ) (R' J' I' : Finset ι)
    (hIR : I' ⊆ R') (hI : I'.card = J'.card)
    (eR : Fin m ≃ {r // r ∈ I'}) (eJ : Fin m ≃ {c // c ∈ J'}) :
    |(Matrix.of fun a b : Fin m => T (eR a).1 (eJ b).1 * d (eJ b).1 / d (eR a).1).det| ≤
      maxWeightedMinorNN T d R' J' := by
  have hmem : I' ∈ R'.powersetCard J'.card := Finset.mem_powersetCard.mpr ⟨hIR, hI⟩
  unfold maxWeightedMinorNN
  dsimp only
  refine (Finset.le_fold_max _).mpr (Or.inr ⟨I', hmem, ?_⟩)
  rw [dif_pos hI]
  let eI_std : Fin J'.card ≃ {r // r ∈ I'} :=
    (Fintype.equivFinOfCardEq (by simpa using hI)).symm
  let eJ_std : Fin J'.card ≃ {c // c ∈ J'} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe J')).symm
  let A_std : Matrix (Fin J'.card) (Fin J'.card) ℝ :=
    Matrix.of fun a b : Fin J'.card =>
      (Matrix.of fun l m => T l m * d m / d l) (eI_std a).1 (eJ_std b).1
  have hsub : (Matrix.of fun a b : Fin m => T (eR a).1 (eJ b).1 * d (eJ b).1 / d (eR a).1) =
      A_std.submatrix (eR.trans eI_std.symm) (eJ.trans eJ_std.symm) := by
    ext a b
    simp [A_std]
  exact le_of_eq (by rw [hsub, Matrix.abs_det_submatrix_equiv_equiv])

private lemma maxWeightedMinorNN_pivot_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (d : ι → ℝ)
    (R' J' : Finset ι) (hJ'card : J'.card = n + 1)
    (hdR : ∀ l ∈ R', 0 < d l) (hdJ : ∀ m ∈ J', 0 < d m)
    (hpos : 0 < maxWeightedMinorNN M⁻¹ d R' J') :
    ∃ i ∈ R', ∃ j ∈ J',
      M⁻¹ i j ≠ 0 ∧
      (∀ l ∈ R', ∀ m ∈ J', |M⁻¹ l m * d m / d l| ≤ |M⁻¹ i j * d j / d i|) ∧
      maxWeightedMinorNN M⁻¹ d R' J' ≤
        ((n + 1 : ℕ) : ℝ) * |M⁻¹ i j * d j / d i| *
          maxWeightedMinorNN (replaceRowWithBasis M j i)⁻¹ d (R'.erase i) (J'.erase j) := by
  let T := M⁻¹
  let B : Matrix ι ι ℝ := Matrix.of fun l m => T l m * d m / d l
  have hex_I₀ : ∃ I₀ ∈ R'.powersetCard J'.card,
      0 < (if hcard : I₀.card = J'.card then
        let eI : Fin J'.card ≃ I₀ := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
        let eJ : Fin J'.card ≃ J' := (Fintype.equivFinOfCardEq (Fintype.card_coe J')).symm
        |(Matrix.of fun a b : Fin J'.card => B (eI a).1 (eJ b).1).det|
      else 0) := by
    have hpos' := hpos
    unfold maxWeightedMinorNN at hpos'
    dsimp only at hpos'
    rcases (Finset.lt_fold_max 0).mp hpos' with hlt | hex
    · exact absurd hlt (lt_irrefl 0)
    · exact hex
  rcases hex_I₀ with ⟨I₀, hI₀_mem, hI₀_pos⟩
  obtain ⟨hI₀_sub, hI₀_card⟩ := Finset.mem_powersetCard.mp hI₀_mem
  have hI₀_ne : I₀.Nonempty := Finset.card_pos.mp (by omega)
  have hR'_ne : R'.Nonempty := Finset.Nonempty.mono hI₀_sub hI₀_ne
  have hJ'_ne : J'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨i, j⟩, hij_mem, hmax_prod⟩ :=
    Finset.exists_max_image (R' ×ˢ J') (fun p : ι × ι => |B p.1 p.2|) (hR'_ne.product hJ'_ne)
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij_mem
  have hmax : ∀ l ∈ R', ∀ m ∈ J', |B l m| ≤ |B i j| :=
    fun l hl m hm => hmax_prod (l, m) (Finset.mem_product.mpr ⟨hl, hm⟩)
  have hBij_pos : 0 < |B i j| := by
    by_contra hnot
    push_neg at hnot
    have hB_zero : ∀ l ∈ R', ∀ m ∈ J', B l m = 0 := by
      intro l hl m hm
      exact abs_nonpos_iff.mp (le_trans (hmax l hl m hm) hnot)
    let eI₀ : Fin J'.card ≃ I₀ := (Fintype.equivFinOfCardEq (by simpa using hI₀_card)).symm
    let eJ₀ : Fin J'.card ≃ J' := (Fintype.equivFinOfCardEq (Fintype.card_coe J')).symm
    have hI₀_pos' : 0 < |(Matrix.of fun a b : Fin J'.card => B (eI₀ a).1 (eJ₀ b).1).det| := by
      rw [dif_pos hI₀_card] at hI₀_pos
      exact hI₀_pos
    let a₀ : Fin J'.card := ⟨0, by omega⟩
    have hrow0 : ∀ b : Fin J'.card,
        (Matrix.of fun a b : Fin J'.card => B (eI₀ a).1 (eJ₀ b).1) a₀ b = 0 :=
      fun b => hB_zero (eI₀ a₀).1 (hI₀_sub (eI₀ a₀).2) (eJ₀ b).1 (eJ₀ b).2
    have hdet0 : (Matrix.of fun a b : Fin J'.card => B (eI₀ a).1 (eJ₀ b).1).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero a₀ hrow0
    rw [hdet0, abs_zero] at hI₀_pos'
    exact lt_irrefl 0 hI₀_pos'
  have hBij_ne : B i j ≠ 0 := abs_pos.mp hBij_pos
  have hTij_ne : T i j ≠ 0 := by
    intro hT0
    apply hBij_ne
    simp only [B, Matrix.of_apply, hT0, zero_mul, zero_div]
  let M_new := replaceRowWithBasis M j i
  let M_prev := maxWeightedMinorNN M_new⁻¹ d (R'.erase i) (J'.erase j)
  have hM_prev_nn : 0 ≤ M_prev := maxWeightedMinorNN_nonneg M_new⁻¹ d (R'.erase i) (J'.erase j)
  have hM_new_off : ∀ r c : ι, r ≠ i → c ≠ j → M_new⁻¹ r c = T r c - T r j * T i c / T i j :=
    (row_replace_pivot_inverse M hM (fun _ => 0) i j hTij_ne 0).2.1
  have hminor_bound : maxWeightedMinorNN T d R' J' ≤ ((n + 1 : ℕ) : ℝ) * |B i j| * M_prev := by
    unfold maxWeightedMinorNN
    dsimp only
    refine (Finset.fold_max_le _).mpr
      ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hM_prev_nn,
       fun I' hI'_mem => ?_⟩
    obtain ⟨hIR', hIcard⟩ := Finset.mem_powersetCard.mp hI'_mem
    rw [dif_pos hIcard]
    let eI : Fin J'.card ≃ {r // r ∈ I'} :=
      (Fintype.equivFinOfCardEq (by simpa using hIcard)).symm
    let eJ : Fin J'.card ≃ {c // c ∈ J'} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe J')).symm
    let hc : Fin (n + 1) ≃ Fin J'.card := finCongr hJ'card.symm
    let eR0 : Fin (n + 1) ≃ {r // r ∈ I'} := hc.trans eI
    let eJ0 : Fin (n + 1) ≃ {c // c ∈ J'} := hc.trans eJ
    have hdet_eq :
        |(Matrix.of fun a b : Fin J'.card => B (eI a).1 (eJ b).1).det| =
          |(B.submatrix (fun a => (eR0 a).1) (fun b => (eJ0 b).1)).det| := by
      have hsub : B.submatrix (fun a => (eR0 a).1) (fun b => (eJ0 b).1) =
          (Matrix.of fun a b : Fin J'.card => B (eI a).1 (eJ b).1).submatrix hc hc := by
        ext a b
        rfl
      rw [hsub, Matrix.abs_det_submatrix_equiv_equiv]
    change |(Matrix.of fun a b : Fin J'.card => B (eI a).1 (eJ b).1).det| ≤
      ((n + 1 : ℕ) : ℝ) * |B i j| * M_prev
    rw [hdet_eq]
    refine weighted_minor_pivot_le B I' J' (hIcard.trans hJ'card) hJ'card i j hj hBij_ne
      (fun l hl => hmax l (hIR' hl) j hj) M_prev hM_prev_nn ?_ eR0 eJ0
    intro l hl B' eR eJ
    by_cases hi_mem : i ∈ I'.erase l
    · let a₀ : Fin n := eR.symm ⟨i, hi_mem⟩
      have hzero_row : ∀ b : Fin n,
          (B'.submatrix (fun a => (eR a).1) (fun b => (eJ b).1)) a₀ b = 0 := by
        intro b
        have ha₀ : (eR a₀).1 = i := by
          simp [a₀]
        simp only [Matrix.submatrix_apply, ha₀, B', Matrix.of_apply]
        rw [mul_div_cancel_left₀ (B i (eJ b).1) hBij_ne, sub_self]
      rw [Matrix.det_eq_zero_of_row_eq_zero a₀ hzero_row, abs_zero]
      exact hM_prev_nn
    · have hsub_erase : I'.erase l ⊆ R'.erase i := by
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun hxi => hi_mem (hxi ▸ hx), hIR' (Finset.mem_of_mem_erase hx)⟩
      have hcard_erase : (I'.erase l).card = (J'.erase j).card := by
        rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem hj, hIcard]
      have hmat_eq : B'.submatrix (fun a => (eR a).1) (fun b => (eJ b).1) =
          Matrix.of fun a b : Fin n =>
            M_new⁻¹ (eR a).1 (eJ b).1 * d (eJ b).1 / d (eR a).1 := by
        ext a b
        have hr_ne : (eR a).1 ≠ i := fun hri => hi_mem (hri ▸ (eR a).2)
        have hc_ne : (eJ b).1 ≠ j := Finset.ne_of_mem_erase (eJ b).2
        have hdr : d (eR a).1 ≠ 0 :=
          (hdR (eR a).1 (hIR' (Finset.mem_of_mem_erase (eR a).2))).ne'
        have hdi : d i ≠ 0 := (hdR i hi).ne'
        have hdj : d j ≠ 0 := (hdJ j hj).ne'
        rw [Matrix.submatrix_apply, Matrix.of_apply, hM_new_off (eR a).1 (eJ b).1 hr_ne hc_ne]
        dsimp only [B', B, Matrix.of_apply]
        field_simp <;> ring
      rw [hmat_eq]
      exact le_maxWeightedMinorNN_of_mem M_new⁻¹ d (R'.erase i) (J'.erase j) (I'.erase l)
        hsub_erase hcard_erase eR eJ
  exact ⟨i, hi, j, hj, hTij_ne, hmax, hminor_bound⟩

private def diagPerturbSet {ι : Type*} [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (J' : Finset ι) (V : J' → ℝ) : Matrix ι ι ℝ :=
  A₀ + Matrix.diagonal (fun l => if h : l ∈ J' then V ⟨l, h⟩ else 0)

private def restrictErase {ι : Type*} [DecidableEq ι]
    (J' : Finset ι) (j : ι) (V : J' → ℝ) : J'.erase j → ℝ :=
  fun x => V ⟨x.1, Finset.mem_of_mem_erase x.2⟩

private def ampEvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ) (J₀ R₀ J' : Finset ι) (d : ι → ℝ) (δ : ℝ) :
    Set (J' → ℝ) :=
  {V | IsUnit (diagPerturbSet A₀ J' V).det ∧
    (∀ l ∈ R₀, |((diagPerturbSet A₀ J' V)⁻¹ *ᵥ z₀) l| ≤ (2 + δ) * d l) ∧
    (∀ l ∈ J₀, (1 / 2 - δ) * d l ≤ |((diagPerturbSet A₀ J' V)⁻¹ *ᵥ z₀) l|)}

private lemma diagPerturbSet_split_eq {ι : Type*} [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (J' : Finset ι) (j_sub : J') (V : J' → ℝ) :
    diagPerturbSet A₀ J' V =
      diagPerturbSet A₀ (J'.erase j_sub.1) (restrictErase J' j_sub.1 V) +
        diagPerturbR j_sub.1 (V j_sub) := by
  ext r c
  simp only [diagPerturbSet, diagPerturbR, restrictErase, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · rw [← hrc]
    simp only [↓reduceIte]
    by_cases hrj : r = j_sub.1
    · have hj_not : r ∉ J'.erase j_sub.1 := hrj ▸ Finset.notMem_erase j_sub.1 J'
      have hj_mem : r ∈ J' := hrj.symm ▸ j_sub.2
      have hsub_eq : (⟨r, hj_mem⟩ : J') = j_sub := Subtype.ext hrj
      rw [dif_pos hj_mem, dif_neg hj_not, if_pos hrj, hsub_eq]
      ring
    · rw [if_neg hrj]
      by_cases hrJ : r ∈ J'
      · have hr_er : r ∈ J'.erase j_sub.1 := Finset.mem_erase.mpr ⟨hrj, hrJ⟩
        rw [dif_pos hrJ, dif_pos hr_er]
        ring
      · have hr_not_er : r ∉ J'.erase j_sub.1 := fun h => hrJ (Finset.mem_of_mem_erase h)
        rw [dif_neg hrJ, dif_neg hr_not_er]
        ring
  · simp only [if_neg hrc, add_zero]

private lemma replaceRowWithBasis_diagPerturbSet {ι : Type*} [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (J' : Finset ι) (j i : ι) (V : J' → ℝ) :
    replaceRowWithBasis (diagPerturbSet A₀ J' V) j i =
      diagPerturbSet (replaceRowWithBasis A₀ j i) (J'.erase j) (restrictErase J' j V) := by
  ext r c
  simp only [replaceRowWithBasis, diagPerturbSet, restrictErase, Matrix.of_apply,
    Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hrj : r = j
  · simp only [if_pos hrj]
    by_cases hrc : r = c
    · rw [← hrc]
      have hnot : r ∉ J'.erase j := hrj ▸ Finset.notMem_erase j J'
      simp only [↓reduceIte, dif_neg hnot, add_zero]
    · simp only [if_neg hrc, add_zero]
  · simp only [if_neg hrj]
    by_cases hrc : r = c
    · rw [← hrc]
      simp only [↓reduceIte]
      by_cases hrJ : r ∈ J'
      · have hr_er : r ∈ J'.erase j := Finset.mem_erase.mpr ⟨hrj, hrJ⟩
        rw [dif_pos hrJ, dif_pos hr_er]
      · have hr_not_er : r ∉ J'.erase j := fun h => hrJ (Finset.mem_of_mem_erase h)
        rw [dif_neg hrJ, dif_neg hr_not_er]
    · simp only [if_neg hrc]

private lemma measurable_matrix_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {A : α → Matrix ι ι ℝ} (hA : ∀ r c, Measurable (fun x => A x r c)) :
    Measurable (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  refine Finset.univ.measurable_sum fun σ _ => ?_
  exact measurable_const.mul (Finset.univ.measurable_prod fun i _ => hA (σ i) i)

private lemma measurable_matrix_inv_apply {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι]
    {A : α → Matrix ι ι ℝ} (hA : ∀ r c, Measurable (fun x => A x r c)) (r c : ι) :
    Measurable (fun x => (A x)⁻¹ r c) := by
  have hdet : Measurable (fun x => (A x).det) := measurable_matrix_det hA
  have hadj : Measurable (fun x => (A x).adjugate r c) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_matrix_det fun r' c' => ?_
    by_cases hr' : r' = c
    · simp only [hr', Matrix.updateRow_self]
      exact measurable_const
    · simp only [Matrix.updateRow_ne hr']
      exact hA r' c'
  have h_eq : (fun x => (A x)⁻¹ r c) = fun x => ((A x).det)⁻¹ * (A x).adjugate r c := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [h_eq]
  exact hdet.inv.mul hadj

private lemma measurable_finset_fold_max {α β : Type*} [MeasurableSpace α] [DecidableEq β]
    (s : Finset β) (b : ℝ) (f : β → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.fold max b (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.fold_empty]
    exact measurable_const
  | insert a s has ih =>
    simp only [Finset.fold_insert has]
    rw [Finset.forall_mem_insert] at hf
    exact Measurable.max hf.1 (ih hf.2)

private lemma measurable_maxWeightedMinorNN {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι]
    {T : α → Matrix ι ι ℝ} (hT : ∀ r c, Measurable (fun x => T x r c))
    (d : ι → ℝ) (R' J' : Finset ι) :
    Measurable (fun x => maxWeightedMinorNN (T x) d R' J') := by
  unfold maxWeightedMinorNN
  dsimp only
  refine measurable_finset_fold_max _ 0 _ fun I' _ => ?_
  by_cases hcard : I'.card = J'.card
  · simp only [dif_pos hcard]
    refine continuous_abs.measurable.comp ?_
    refine measurable_matrix_det fun a b => ?_
    dsimp only [Matrix.of_apply]
    exact ((hT _ _).mul measurable_const).div measurable_const
  · simp only [dif_neg hcard]
    exact measurable_const

private lemma measurableSet_forall_finset {α β : Type*} [MeasurableSpace α] [DecidableEq β]
    (s : Finset β) {P : β → α → Prop} (hP : ∀ l ∈ s, MeasurableSet {x | P l x}) :
    MeasurableSet {x | ∀ l ∈ s, P l x} := by
  induction s using Finset.induction_on with
  | empty =>
    convert MeasurableSet.univ
    ext x
    simp
  | insert a s _ ih =>
    rw [Finset.forall_mem_insert] at hP
    have h_eq : {x | ∀ l ∈ insert a s, P l x} = {x | P a x} ∩ {x | ∀ l ∈ s, P l x} := by
      ext x
      simp
    rw [h_eq]
    exact hP.1.inter (ih hP.2)

private lemma measurable_diagPerturbSet_apply {ι : Type*} [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (J₁ : Finset ι) (r c : ι) :
    Measurable (fun V : J₁ → ℝ => diagPerturbSet A₀ J₁ V r c) := by
  dsimp only [diagPerturbSet, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · rw [← hrc]
    simp only [↓reduceIte]
    by_cases hr : r ∈ J₁
    · simp only [dif_pos hr]
      exact measurable_const.add (measurable_pi_apply (⟨r, hr⟩ : J₁))
    · simp only [dif_neg hr]
      exact measurable_const
  · simp only [if_neg hrc]
    exact measurable_const

private lemma measurable_diagPerturbSet_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ) (J₁ : Finset ι) (l : ι) :
    Measurable (fun V : J₁ → ℝ => ((diagPerturbSet A₀ J₁ V)⁻¹ *ᵥ z₀) l) := by
  simp_rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.univ.measurable_sum fun c _ => ?_
  exact (measurable_matrix_inv_apply (measurable_diagPerturbSet_apply A₀ J₁) l c).mul
    measurable_const

private lemma measurableSet_ampEvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ) (J₀ R₀ J₁ : Finset ι) (d : ι → ℝ) (δ : ℝ) :
    MeasurableSet (ampEvent A₀ z₀ J₀ R₀ J₁ d δ) := by
  have h1 : MeasurableSet {V : J₁ → ℝ | IsUnit (diagPerturbSet A₀ J₁ V).det} := by
    have h_eq : {V : J₁ → ℝ | IsUnit (diagPerturbSet A₀ J₁ V).det} =
        ((fun V : J₁ → ℝ => (diagPerturbSet A₀ J₁ V).det) ⁻¹' {(0 : ℝ)})ᶜ := by
      ext V
      simp [isUnit_iff_ne_zero]
    rw [h_eq]
    exact (isClosed_singleton.measurableSet.preimage
      (measurable_matrix_det (measurable_diagPerturbSet_apply A₀ J₁))).compl
  have h2 : MeasurableSet {V : J₁ → ℝ |
      ∀ l ∈ R₀, |((diagPerturbSet A₀ J₁ V)⁻¹ *ᵥ z₀) l| ≤ (2 + δ) * d l} := by
    refine measurableSet_forall_finset R₀ fun l _ => ?_
    exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp (measurable_diagPerturbSet_mulVec_apply A₀ z₀ J₁ l))
  have h3 : MeasurableSet {V : J₁ → ℝ |
      ∀ l ∈ J₀, (1 / 2 - δ) * d l ≤ |((diagPerturbSet A₀ J₁ V)⁻¹ *ᵥ z₀) l|} := by
    refine measurableSet_forall_finset J₀ fun l _ => ?_
    exact measurableSet_Ici.preimage
      (continuous_abs.measurable.comp (measurable_diagPerturbSet_mulVec_apply A₀ z₀ J₁ l))
  exact h1.inter (h2.inter h3)

private lemma measurable_ampIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ) (J₀ R₀ J₁ R₁ : Finset ι) (d : ι → ℝ) (δ p : ℝ)
    (hp0 : 0 ≤ p) :
    Measurable (fun V : J₁ → ℝ =>
      (ampEvent A₀ z₀ J₀ R₀ J₁ d δ).indicator
        (fun V => ENNReal.ofReal ((maxWeightedMinorNN (diagPerturbSet A₀ J₁ V)⁻¹ d R₁ J₁) ^ p))
        V) := by
  refine Measurable.indicator ?_ (measurableSet_ampEvent A₀ z₀ J₀ R₀ J₁ d δ)
  have hminor : Measurable (fun V : J₁ → ℝ =>
      maxWeightedMinorNN (diagPerturbSet A₀ J₁ V)⁻¹ d R₁ J₁) :=
    measurable_maxWeightedMinorNN
      (measurable_matrix_inv_apply (measurable_diagPerturbSet_apply A₀ J₁)) d R₁ J₁
  exact ((Real.continuous_rpow_const hp0).measurable.comp hminor).ennreal_ofReal

private lemma measurable_restrictErase {ι : Type*} [DecidableEq ι] (J' : Finset ι) (j : ι) :
    Measurable (restrictErase J' j) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : J')

private lemma measurable_singleVarPullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ) (J' : Finset ι) (i : ι) (j_sub : J')
    (d : ι → ℝ) (p : ℝ) (hp0 : 0 ≤ p) :
    let j := j_sub.1
    let E_single : (J'.erase j → ℝ) → Set ℝ := fun V_r =>
      {v : ℝ | IsUnit (diagPerturbSet A₀ (J'.erase j) V_r + diagPerturbR j v).det ∧
        |((diagPerturbSet A₀ (J'.erase j) V_r + diagPerturbR j v)⁻¹ *ᵥ z₀) i / d i| ≤ 3 ∧
        (1 / 4 : ℝ) ≤ |((diagPerturbSet A₀ (J'.erase j) V_r + diagPerturbR j v)⁻¹ *ᵥ z₀) j / d j|}
    Measurable (fun V : J' → ℝ =>
      (E_single (restrictErase J' j V)).indicator
        (fun v => ENNReal.ofReal
          (|((diagPerturbSet A₀ (J'.erase j) (restrictErase J' j V) +
              diagPerturbR j v)⁻¹ i j * d j / d i)| ^ p))
        (V j_sub)) := by
  intro j E_single
  let E_J : Set (J' → ℝ) :=
    {V : J' → ℝ | IsUnit (diagPerturbSet A₀ J' V).det ∧
      |((diagPerturbSet A₀ J' V)⁻¹ *ᵥ z₀) i / d i| ≤ 3 ∧
      (1 / 4 : ℝ) ≤ |((diagPerturbSet A₀ J' V)⁻¹ *ᵥ z₀) j / d j|}
  have h_eq : (fun V : J' → ℝ =>
      (E_single (restrictErase J' j V)).indicator
        (fun v => ENNReal.ofReal
          (|((diagPerturbSet A₀ (J'.erase j) (restrictErase J' j V) +
              diagPerturbR j v)⁻¹ i j * d j / d i)| ^ p))
        (V j_sub)) =
      E_J.indicator
        (fun V : J' → ℝ => ENNReal.ofReal
          (|((diagPerturbSet A₀ J' V)⁻¹ i j * d j / d i)| ^ p)) := by
    ext V
    have hsplit :
        diagPerturbSet A₀ (J'.erase j) (restrictErase J' j V) + diagPerturbR j (V j_sub) =
          diagPerturbSet A₀ J' V :=
      (diagPerturbSet_split_eq A₀ J' j_sub V).symm
    have hmem : V j_sub ∈ E_single (restrictErase J' j V) ↔ V ∈ E_J := by
      simp only [E_single, E_J, Set.mem_setOf_eq]
      rw [hsplit]
    by_cases hV : V ∈ E_J
    · rw [Set.indicator_of_mem (hmem.mpr hV), Set.indicator_of_mem hV, hsplit]
    · rw [Set.indicator_of_notMem (fun h => hV (hmem.mp h)), Set.indicator_of_notMem hV]
  rw [h_eq]
  have hE_meas : MeasurableSet E_J := by
    have h1 : MeasurableSet {V : J' → ℝ | IsUnit (diagPerturbSet A₀ J' V).det} := by
      have heq1 : {V : J' → ℝ | IsUnit (diagPerturbSet A₀ J' V).det} =
          ((fun V : J' → ℝ => (diagPerturbSet A₀ J' V).det) ⁻¹' {(0 : ℝ)})ᶜ := by
        ext V
        simp [isUnit_iff_ne_zero]
      rw [heq1]
      exact (isClosed_singleton.measurableSet.preimage
        (measurable_matrix_det (measurable_diagPerturbSet_apply A₀ J'))).compl
    have h2 : MeasurableSet {V : J' → ℝ |
        |((diagPerturbSet A₀ J' V)⁻¹ *ᵥ z₀) i / d i| ≤ 3} :=
      measurableSet_Iic.preimage (continuous_abs.measurable.comp
        ((measurable_diagPerturbSet_mulVec_apply A₀ z₀ J' i).div measurable_const))
    have h3 : MeasurableSet {V : J' → ℝ |
        (1 / 4 : ℝ) ≤ |((diagPerturbSet A₀ J' V)⁻¹ *ᵥ z₀) j / d j|} :=
      measurableSet_Ici.preimage (continuous_abs.measurable.comp
        ((measurable_diagPerturbSet_mulVec_apply A₀ z₀ J' j).div measurable_const))
    exact h1.inter (h2.inter h3)
  refine Measurable.indicator ?_ hE_meas
  have hBij : Measurable (fun V : J' → ℝ =>
      |((diagPerturbSet A₀ J' V)⁻¹ i j * d j / d i)|) :=
    continuous_abs.measurable.comp
      (((measurable_matrix_inv_apply (measurable_diagPerturbSet_apply A₀ J') i j).mul
        measurable_const).div measurable_const)
  exact ((Real.continuous_rpow_const hp0).measurable.comp hBij).ennreal_ofReal

private def joinEraseIdxEquiv {ι : Type*} [DecidableEq ι] (J' : Finset ι) (j_sub : J') :
    (J'.erase j_sub.1) ⊕ Unit ≃ J' where
  toFun
    | Sum.inl y => ⟨y.1, Finset.mem_of_mem_erase y.2⟩
    | Sum.inr _ => j_sub
  invFun x :=
    if hx : x.1 = j_sub.1 then Sum.inr ()
    else Sum.inl ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
  left_inv := by
    rintro (y | ⟨⟩)
    · simp only [Finset.ne_of_mem_erase y.2, ↓reduceDIte, Subtype.eta]
    · simp only [↓reduceDIte]
  right_inv := by
    intro x
    by_cases hx : x.1 = j_sub.1
    · simp only [hx, ↓reduceDIte]
      exact Subtype.ext hx.symm
    · simp only [hx, ↓reduceDIte, Subtype.eta]

private noncomputable def joinEraseMeasurableEquiv {ι : Type*} [DecidableEq ι]
    (J' : Finset ι) (j_sub : J') :
    ((J'.erase j_sub.1 → ℝ) × ℝ) ≃ᵐ (J' → ℝ) :=
  let em0 : ((J'.erase j_sub.1 → ℝ) × ℝ) ≃ᵐ ((J'.erase j_sub.1 → ℝ) × (Unit → ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl (J'.erase j_sub.1 → ℝ))
      (MeasurableEquiv.piUnique (fun _ : Unit => ℝ)).symm
  let em1 : ((J'.erase j_sub.1 → ℝ) × (Unit → ℝ)) ≃ᵐ (((J'.erase j_sub.1) ⊕ Unit) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : (J'.erase j_sub.1) ⊕ Unit => ℝ)).symm
  let em2 : (((J'.erase j_sub.1) ⊕ Unit) → ℝ) ≃ᵐ (J' → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : J' => ℝ) (joinEraseIdxEquiv J' j_sub)
  (em0.trans em1).trans em2

private lemma joinEraseMeasurableEquiv_apply_self {ι : Type*} [DecidableEq ι]
    (J' : Finset ι) (j_sub : J') (V_r : J'.erase j_sub.1 → ℝ) (v : ℝ) :
    joinEraseMeasurableEquiv J' j_sub (V_r, v) j_sub = v := by
  change MeasurableEquiv.piCongrLeft (fun _ : J' => ℝ) (joinEraseIdxEquiv J' j_sub)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (J'.erase j_sub.1) ⊕ Unit => ℝ)).symm
      (V_r, (MeasurableEquiv.piUnique (fun _ : Unit => ℝ)).symm v))
    (joinEraseIdxEquiv J' j_sub (Sum.inr ())) = v
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma restrictErase_joinEraseMeasurableEquiv {ι : Type*} [DecidableEq ι]
    (J' : Finset ι) (j_sub : J') (V_r : J'.erase j_sub.1 → ℝ) (v : ℝ) :
    restrictErase J' j_sub.1 (joinEraseMeasurableEquiv J' j_sub (V_r, v)) = V_r := by
  ext y
  change MeasurableEquiv.piCongrLeft (fun _ : J' => ℝ) (joinEraseIdxEquiv J' j_sub)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (J'.erase j_sub.1) ⊕ Unit => ℝ)).symm
      (V_r, (MeasurableEquiv.piUnique (fun _ : Unit => ℝ)).symm v))
    (joinEraseIdxEquiv J' j_sub (Sum.inl y)) = V_r y
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma lintegral_pi_split_erase {ι : Type*} [DecidableEq ι]
    (J' : Finset ι) (j_sub : J') (ν : J' → Measure ℝ) [hν : ∀ x : J', IsProbabilityMeasure (ν x)]
    (f : (J' → ℝ) → ℝ≥0∞) :
    (∫⁻ V : J' → ℝ, f V ∂(Measure.pi ν)) ≤
      ∫⁻ V_r : J'.erase j_sub.1 → ℝ,
        (∫⁻ v : ℝ, f (joinEraseMeasurableEquiv J' j_sub (V_r, v)) ∂(ν j_sub))
        ∂(Measure.pi (fun y : J'.erase j_sub.1 => ν ⟨y.1, Finset.mem_of_mem_erase y.2⟩)) := by
  let ν_rest : J'.erase j_sub.1 → Measure ℝ :=
    fun y => ν ⟨y.1, Finset.mem_of_mem_erase y.2⟩
  haveI : ∀ y : J'.erase j_sub.1, IsProbabilityMeasure (ν_rest y) :=
    fun y => hν ⟨y.1, Finset.mem_of_mem_erase y.2⟩
  let e_idx := joinEraseIdxEquiv J' j_sub
  haveI : ∀ b : (J'.erase j_sub.1) ⊕ Unit, IsProbabilityMeasure (ν (e_idx b)) :=
    fun b => hν (e_idx b)
  haveI : ∀ _ : Unit, IsProbabilityMeasure (ν j_sub) := fun _ => hν j_sub
  let μ_rest := Measure.pi ν_rest
  let em0 : ((J'.erase j_sub.1 → ℝ) × ℝ) ≃ᵐ ((J'.erase j_sub.1 → ℝ) × (Unit → ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl (J'.erase j_sub.1 → ℝ))
      (MeasurableEquiv.piUnique (fun _ : Unit => ℝ)).symm
  let em1 : ((J'.erase j_sub.1 → ℝ) × (Unit → ℝ)) ≃ᵐ (((J'.erase j_sub.1) ⊕ Unit) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : (J'.erase j_sub.1) ⊕ Unit => ℝ)).symm
  let em2 : (((J'.erase j_sub.1) ⊕ Unit) → ℝ) ≃ᵐ (J' → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : J' => ℝ) e_idx
  have h0 : MeasurePreserving em0
      (μ_rest.prod (ν j_sub))
      (μ_rest.prod (Measure.pi (fun _ : Unit => ν j_sub))) := by
    have h_fn : (em0 : ((J'.erase j_sub.1 → ℝ) × ℝ) → _) =
        Prod.map id ((MeasurableEquiv.piUnique (fun _ : Unit => ℝ)).symm) := by
      ext ⟨a, b⟩ <;> rfl
    rw [h_fn]
    exact (MeasurePreserving.id μ_rest).prod
      ((measurePreserving_piUnique (fun _ : Unit => ν j_sub)).symm _)
  have h1 : MeasurePreserving em1
      (μ_rest.prod (Measure.pi (fun _ : Unit => ν j_sub)))
      (Measure.pi (fun b => ν (e_idx b))) :=
    measurePreserving_sumPiEquivProdPi_symm (fun b => ν (e_idx b))
  have h2 : MeasurePreserving em2 (Measure.pi (fun b => ν (e_idx b))) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν e_idx
  have hmp : MeasurePreserving (joinEraseMeasurableEquiv J' j_sub)
      (μ_rest.prod (ν j_sub)) (Measure.pi ν) :=
    (h0.trans h1).trans h2
  rw [← hmp.map_eq, MeasureTheory.lintegral_map_equiv f (joinEraseMeasurableEquiv J' j_sub)]
  exact lintegral_prod_le _

private lemma ampEvent_pivot_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k n : ℕ) (hk : 1 ≤ k) (hnk : n + 1 ≤ k)
    (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ)
    (J₀ R₀ J' R' : Finset ι) (hJ₀R₀ : J₀ ⊆ R₀) (hJ' : J' ⊆ J₀) (hR' : R' ⊆ R₀)
    (d : ι → ℝ) (hd : ∀ l ∈ R₀, 0 < d l)
    (hfix : ∀ l ∈ R₀, l ∉ R' → ∃ r : ι, r ∉ J' ∧ ∀ c : ι, A₀ r c = if c = l then 1 else 0)
    (V : J' → ℝ)
    (hV : V ∈ ampEvent A₀ z₀ J₀ R₀ J' d (((k - (n + 1) : ℕ) : ℝ) / (8 * (k : ℝ))))
    (i : ι) (hi : i ∈ R') (j_sub : J')
    (hTij : (diagPerturbSet A₀ J' V)⁻¹ i j_sub.1 ≠ 0)
    (hmax : ∀ l ∈ R', ∀ m ∈ J',
      |(diagPerturbSet A₀ J' V)⁻¹ l m * d m / d l| ≤
        |(diagPerturbSet A₀ J' V)⁻¹ i j_sub.1 * d j_sub.1 / d i|) :
    let j := j_sub.1
    let V_r := restrictErase J' j V
    let M₀_r := diagPerturbSet A₀ (J'.erase j) V_r
    (IsUnit (M₀_r + diagPerturbR j (V j_sub)).det ∧
      |((M₀_r + diagPerturbR j (V j_sub))⁻¹ *ᵥ z₀) i / d i| ≤ 3 ∧
      (1 / 4 : ℝ) ≤ |((M₀_r + diagPerturbR j (V j_sub))⁻¹ *ᵥ z₀) j / d j|) ∧
    ∃ m : Fin (48 * k + 1),
      let q : ℝ := -3 + (m.1 : ℝ) / (8 * (k : ℝ))
      V_r ∈ ampEvent (replaceRowWithBasis A₀ j i) (Function.update z₀ j (q * d i))
        J₀ R₀ (J'.erase j) d (((k - n : ℕ) : ℝ) / (8 * (k : ℝ))) := by
  intro j V_r M₀_r
  let δ : ℝ := ((k - (n + 1) : ℕ) : ℝ) / (8 * (k : ℝ))
  let δ_next : ℝ := ((k - n : ℕ) : ℝ) / (8 * (k : ℝ))
  let M := diagPerturbSet A₀ J' V
  let T := M⁻¹
  let y := T *ᵥ z₀
  obtain ⟨hM, hyR, hyJ⟩ := hV
  have hsplit : M₀_r + diagPerturbR j (V j_sub) = M :=
    (diagPerturbSet_split_eq A₀ J' j_sub V).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h8k_pos : (0 : ℝ) < 8 * (k : ℝ) := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    rw [div_le_iff₀ h8k_pos]
    have hsub_le : ((k - (n + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k (n + 1)
    linarith
  have hδ_step : δ_next = δ + 1 / (8 * (k : ℝ)) := by
    dsimp only [δ_next, δ]
    have hnat : k - n = (k - (n + 1)) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one, add_div]
  have hdi_pos : 0 < d i := hd i (hR' hi)
  have hdj_pos : 0 < d j := hd j (hJ₀R₀ (hJ' j_sub.2))
  have hyi_bound : |y i / d i| ≤ 3 := by
    have hyi := hyR i (hR' hi)
    rw [abs_div, abs_of_pos hdi_pos, div_le_iff₀ hdi_pos]
    nlinarith
  have hyj_bound : (1 / 4 : ℝ) ≤ |y j / d j| := by
    have hyj := hyJ j (hJ' j_sub.2)
    rw [abs_div, abs_of_pos hdj_pos, le_div_iff₀ hdj_pos]
    nlinarith
  refine ⟨by rw [hsplit]; exact ⟨hM, hyi_bound, hyj_bound⟩, ?_⟩
  obtain ⟨m, hm⟩ := rounding_mesh_cover k hk (y i / d i) hyi_bound
  refine ⟨m, ?_⟩
  let q : ℝ := -3 + (m.1 : ℝ) / (8 * (k : ℝ))
  let A_new := replaceRowWithBasis A₀ j i
  let z_new := Function.update z₀ j (q * d i)
  let M_new := replaceRowWithBasis M j i
  have hM_new_eq : diagPerturbSet A_new (J'.erase j) V_r = M_new :=
    (replaceRowWithBasis_diagPerturbSet A₀ J' j i V).symm
  obtain ⟨hM_new_unit, _, hy_shift⟩ :=
    row_replace_pivot_inverse M hM z₀ i j hTij (q * d i)
  let y_new := M_new⁻¹ *ᵥ z_new
  have hdiff : ∀ l ∈ R₀, |y_new l - y l| ≤ (1 / (8 * (k : ℝ))) * d l := by
    intro l hlR₀
    have hdl_pos : 0 < d l := hd l hlR₀
    by_cases hlR' : l ∈ R'
    · have hshift_l : y_new l - y l = (T l j / T i j) * (q * d i - y i) := by
        dsimp only [y_new, y]
        rw [hy_shift l]
        ring
      rw [hshift_l, abs_mul]
      have hdl_ne : d l ≠ 0 := hdl_pos.ne'
      have hdi_ne : d i ≠ 0 := hdi_pos.ne'
      have hdj_ne : d j ≠ 0 := hdj_pos.ne'
      have hBij_pos : 0 < |T i j * d j / d i| :=
        abs_pos.mpr (div_ne_zero (mul_ne_zero hTij hdj_ne) hdi_ne)
      have hratio_eq : T l j / T i j =
          ((T l j * d j / d l) / (T i j * d j / d i)) * (d l / d i) := by
        field_simp
      have hfac1 : |T l j / T i j| ≤ d l / d i := by
        rw [hratio_eq, abs_mul, abs_div, abs_of_pos (div_pos hdl_pos hdi_pos)]
        have h1 : |T l j * d j / d l| / |T i j * d j / d i| ≤ 1 :=
          (div_le_one hBij_pos).mpr (hmax l hlR' j j_sub.2)
        calc (|T l j * d j / d l| / |T i j * d j / d i|) * (d l / d i)
            ≤ 1 * (d l / d i) :=
              mul_le_mul_of_nonneg_right h1 (div_pos hdl_pos hdi_pos).le
          _ = d l / d i := one_mul _
      have hfac2 : |q * d i - y i| ≤ (1 / (8 * (k : ℝ))) * d i := by
        have hq_eq : q * d i - y i = - ((y i / d i - q) * d i) := by
          field_simp
          ring
        rw [hq_eq, abs_neg, abs_mul, abs_of_pos hdi_pos]
        exact mul_le_mul_of_nonneg_right hm hdi_pos.le
      calc |T l j / T i j| * |q * d i - y i|
          ≤ (d l / d i) * ((1 / (8 * (k : ℝ))) * d i) :=
            mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
        _ = (1 / (8 * (k : ℝ))) * d l := by
            field_simp
    · obtain ⟨r, hr_not_J', hAr⟩ := hfix l hlR₀ hlR'
      have hr_ne_j : r ≠ j := fun h => hr_not_J' (h ▸ j_sub.2)
      have hMr : ∀ c : ι, M r c = if c = l then 1 else 0 := by
        intro c
        simp only [M, diagPerturbSet, Matrix.add_apply, Matrix.diagonal_apply, hAr c]
        by_cases hrc : r = c
        · rw [← hrc, if_pos rfl, dif_neg hr_not_J', add_zero]
        · rw [if_neg hrc, add_zero]
      have hy_eq : y l = z₀ r := by
        have hMy : M *ᵥ y = z₀ := by
          simp only [y, T, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
        have hrow := congr_fun hMy r
        rw [Matrix.mulVec_apply_eq_sum] at hrow
        simp_rw [hMr] at hrow
        simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] using hrow
      have hy_new_eq : y_new l = z₀ r := by
        have hMy_new : M_new *ᵥ y_new = z_new := by
          simp only [y_new, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_new hM_new_unit,
            Matrix.one_mulVec]
        have hrow := congr_fun hMy_new r
        have hM_new_r : ∀ c : ι, M_new r c = if c = l then 1 else 0 := by
          intro c
          simp only [M_new, replaceRowWithBasis, Matrix.of_apply, if_neg hr_ne_j, hMr c]
        have hz_new_r : z_new r = z₀ r := Function.update_of_ne hr_ne_j (q * d i) z₀
        rw [Matrix.mulVec_apply_eq_sum, hz_new_r] at hrow
        simp_rw [hM_new_r] at hrow
        simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] using hrow
      rw [hy_new_eq, hy_eq, sub_self, abs_zero]
      positivity
  simp only [ampEvent, Set.mem_setOf_eq]
  dsimp only [A_new] at hM_new_eq
  rw [hM_new_eq]
  refine ⟨hM_new_unit, ?_, ?_⟩
  · intro l hlR₀
    have htri1 : |y_new l| ≤ |y l| + |y_new l - y l| := by
      have habs := abs_add_le (y l) (y_new l - y l)
      rw [add_sub_cancel] at habs
      exact habs
    have h1 : |y l| ≤ (2 + δ) * d l := hyR l hlR₀
    have h2 : |y_new l - y l| ≤ (1 / (8 * (k : ℝ))) * d l := hdiff l hlR₀
    have h3 : (2 + δ) * d l + (1 / (8 * (k : ℝ))) * d l = (2 + δ_next) * d l := by
      rw [hδ_step]
      ring
    change |y_new l| ≤ (2 + δ_next) * d l
    linarith
  · intro l hlJ₀
    have hlR₀ : l ∈ R₀ := hJ₀R₀ hlJ₀
    have htri2 : |y l| ≤ |y_new l| + |y_new l - y l| := by
      have heq : y_new l + (y l - y_new l) = y l := add_sub_cancel (y_new l) (y l)
      have habs := abs_add_le (y_new l) (y l - y_new l)
      rw [heq, abs_sub_comm (y l) (y_new l)] at habs
      exact habs
    have h1 : (1 / 2 - δ) * d l ≤ |y l| := hyJ l hlJ₀
    have h2 : |y_new l - y l| ≤ (1 / (8 * (k : ℝ))) * d l := hdiff l hlR₀
    have h3 : (1 / 2 - δ_next) * d l + (1 / (8 * (k : ℝ))) * d l = (1 / 2 - δ) * d l := by
      rw [hδ_step]
      ring
    change (1 / 2 - δ_next) * d l ≤ |y_new l|
    linarith

private theorem weighted_elimination_ind {C_F α_F : ℝ}
    (hCF : 0 < C_F) (hα0 : 0 < α_F) (hα1 : α_F ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : 1 ≤ k)
    (J₀ R₀ : Finset ι) (hJ₀R₀ : J₀ ⊆ R₀) (hR₀card : R₀.card ≤ 2 * k)
    (d : ι → ℝ) (hd : ∀ l ∈ R₀, 0 < d l)
    (μ : J₀ → Measure ℝ) [hprob : ∀ j : J₀, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j : J₀, HasFrostmanBound (μ j) C_F α_F) :
    let p : ℝ := α_F / 2
    let C₁ : ℝ := 1 + 4 * C_F * (12 : ℝ) ^ α_F
    let C : ℝ := 100 * C₁
    ∀ (n : ℕ), n ≤ k →
      ∀ (A₀ : Matrix ι ι ℝ) (z₀ : ι → ℝ)
        (J' : Finset ι) (hJ' : J' ⊆ J₀) (_ : J'.card = n)
        (R' : Finset ι) (_ : R' ⊆ R₀)
        (_ : ∀ l ∈ R₀, l ∉ R' → ∃ r : ι, r ∉ J' ∧ ∀ c : ι, A₀ r c = if c = l then 1 else 0),
        let δ : ℝ := ((k - n : ℕ) : ℝ) / (8 * (k : ℝ))
        let 𝒰_n : Set (J' → ℝ) := ampEvent A₀ z₀ J₀ R₀ J' d δ
        let μ' : J' → Measure ℝ := fun x => μ ⟨x.1, hJ' x.2⟩
        (∫⁻ V : J' → ℝ, 𝒰_n.indicator
          (fun V => ENNReal.ofReal
            ((maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p)) V
          ∂(Measure.pi μ')) ≤
          ENNReal.ofReal ((C * (k : ℝ) ^ 4) ^ n) := by
  intro p C₁ C n
  have hp_pos : 0 < p := by
    dsimp only [p]
    linarith
  have hp0 : 0 ≤ p := hp_pos.le
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    linarith
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    positivity
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  induction n with
  | zero =>
    intro _ A₀ z₀ J' hJ' hJ'card R' _ _ δ 𝒰_0 μ'
    haveI : ∀ x : J', IsProbabilityMeasure (μ' x) := fun x => hprob ⟨x.1, hJ' x.2⟩
    have hJ'_empty : J' = ∅ := Finset.card_eq_zero.mp hJ'card
    have hle1 : ∀ V : J' → ℝ,
        𝒰_0.indicator
          (fun V => ENNReal.ofReal
            ((maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p)) V ≤ 1 := by
      intro V
      by_cases hV : V ∈ 𝒰_0
      · rw [Set.indicator_of_mem hV]
        have hm1 : ∀ T : Matrix ι ι ℝ, maxWeightedMinorNN T d R' J' = 1 := by
          intro T
          rw [hJ'_empty]
          exact maxWeightedMinorNN_empty T d R'
        rw [hm1, Real.one_rpow]
        exact le_of_eq ENNReal.ofReal_one
      · rw [Set.indicator_of_notMem hV]
        exact zero_le
    calc (∫⁻ V : J' → ℝ, 𝒰_0.indicator
            (fun V => ENNReal.ofReal
              ((maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p)) V
            ∂(Measure.pi μ'))
        ≤ ∫⁻ _ : J' → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi μ') := lintegral_mono hle1
      _ = (Measure.pi μ') Set.univ := lintegral_one
      _ = 1 := measure_univ
      _ = ENNReal.ofReal ((C * (k : ℝ) ^ 4) ^ 0) := by simp
  | succ n ih =>
    intro hnk A₀ z₀ J' hJ' hJ'card R' hR' hfix δ 𝒰_succ μ'
    haveI : ∀ x : J', IsProbabilityMeasure (μ' x) := fun x => hprob ⟨x.1, hJ' x.2⟩
    have hn_le_k : n ≤ k := Nat.le_of_succ_le hnk
    let δ_next : ℝ := ((k - n : ℕ) : ℝ) / (8 * (k : ℝ))
    let c_n : ℝ≥0∞ := ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ p)
    let q_of : Fin (48 * k + 1) → ℝ := fun m => -3 + (m.1 : ℝ) / (8 * (k : ℝ))
    let E_single : ι → (j_sub : J') → (J'.erase j_sub.1 → ℝ) → Set ℝ := fun i j_sub V_r =>
      {v : ℝ | IsUnit (diagPerturbSet A₀ (J'.erase j_sub.1) V_r + diagPerturbR j_sub.1 v).det ∧
        |((diagPerturbSet A₀ (J'.erase j_sub.1) V_r + diagPerturbR j_sub.1 v)⁻¹ *ᵥ z₀) i / d i| ≤
          3 ∧
        (1 / 4 : ℝ) ≤
          |((diagPerturbSet A₀ (J'.erase j_sub.1) V_r +
              diagPerturbR j_sub.1 v)⁻¹ *ᵥ z₀) j_sub.1 / d j_sub.1|}
    let φ_single : ι → (j_sub : J') → (J'.erase j_sub.1 → ℝ) → ℝ → ℝ≥0∞ := fun i j_sub V_r v =>
      (E_single i j_sub V_r).indicator
        (fun v => ENNReal.ofReal
          (|((diagPerturbSet A₀ (J'.erase j_sub.1) V_r +
              diagPerturbR j_sub.1 v)⁻¹ i j_sub.1 * d j_sub.1 / d i)| ^ p)) v
    let ψ_next : ι → (j_sub : J') → Fin (48 * k + 1) → (J'.erase j_sub.1 → ℝ) → ℝ≥0∞ :=
      fun i j_sub m V_r =>
        (ampEvent (replaceRowWithBasis A₀ j_sub.1 i)
          (Function.update z₀ j_sub.1 (q_of m * d i))
          J₀ R₀ (J'.erase j_sub.1) d δ_next).indicator
          (fun V_r => ENNReal.ofReal
            ((maxWeightedMinorNN
              (diagPerturbSet (replaceRowWithBasis A₀ j_sub.1 i) (J'.erase j_sub.1) V_r)⁻¹
              d (R'.erase i) (J'.erase j_sub.1)) ^ p)) V_r
    let term : ι → J' → Fin (48 * k + 1) → (J' → ℝ) → ℝ≥0∞ := fun i j_sub m V =>
      c_n * φ_single i j_sub (restrictErase J' j_sub.1 V) (V j_sub) *
        ψ_next i j_sub m (restrictErase J' j_sub.1 V)
    have hpointwise : ∀ V : J' → ℝ,
        𝒰_succ.indicator
          (fun V => ENNReal.ofReal
            ((maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p)) V ≤
        ∑ i ∈ R', ∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i j_sub m V := by
      intro V
      by_cases hV : V ∈ 𝒰_succ
      · rw [Set.indicator_of_mem hV]
        by_cases hm_pos : 0 < maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J'
        · obtain ⟨i₀, hi₀, j₀, hj₀, hTij₀, hmax₀, hminor_le⟩ :=
            maxWeightedMinorNN_pivot_exists (diagPerturbSet A₀ J' V) hV.1 d R' J' hJ'card
              (fun l hl => hd l (hR' hl)) (fun m hm => hd m (hJ₀R₀ (hJ' hm))) hm_pos
          let j_sub₀ : J' := ⟨j₀, hj₀⟩
          obtain ⟨hE₀, m₀, h𝒰₀⟩ :=
            ampEvent_pivot_step k n hk hnk A₀ z₀ J₀ R₀ J' R' hJ₀R₀ hJ' hR' d hd hfix
              V hV i₀ hi₀ j_sub₀ hTij₀ hmax₀
          have hE₀' : V j_sub₀ ∈ E_single i₀ j_sub₀ (restrictErase J' j_sub₀.1 V) := hE₀
          have h𝒰₀' : restrictErase J' j_sub₀.1 V ∈
              ampEvent (replaceRowWithBasis A₀ j_sub₀.1 i₀)
                (Function.update z₀ j_sub₀.1 (q_of m₀ * d i₀))
                J₀ R₀ (J'.erase j_sub₀.1) d δ_next := h𝒰₀
          have hφ₀ : φ_single i₀ j_sub₀ (restrictErase J' j_sub₀.1 V) (V j_sub₀) =
              ENNReal.ofReal
                (|((diagPerturbSet A₀ J' V)⁻¹ i₀ j₀ * d j₀ / d i₀)| ^ p) := by
            dsimp only [φ_single]
            rw [Set.indicator_of_mem hE₀', ← diagPerturbSet_split_eq A₀ J' j_sub₀ V]
          have hψ₀ : ψ_next i₀ j_sub₀ m₀ (restrictErase J' j_sub₀.1 V) =
              ENNReal.ofReal
                ((maxWeightedMinorNN
                  (replaceRowWithBasis (diagPerturbSet A₀ J' V) j₀ i₀)⁻¹
                  d (R'.erase i₀) (J'.erase j₀)) ^ p) := by
            dsimp only [ψ_next]
            rw [Set.indicator_of_mem h𝒰₀',
                ← replaceRowWithBasis_diagPerturbSet A₀ J' j_sub₀.1 i₀ V]
          have hle_term :
              ENNReal.ofReal ((maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p) ≤
                term i₀ j_sub₀ m₀ V := by
            dsimp only [term, c_n]
            rw [hφ₀, hψ₀]
            have hM_prev_nn : 0 ≤ maxWeightedMinorNN
                (replaceRowWithBasis (diagPerturbSet A₀ J' V) j₀ i₀)⁻¹
                d (R'.erase i₀) (J'.erase j₀) :=
              maxWeightedMinorNN_nonneg _ _ _ _
            have hrpow : (maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p ≤
                (((n + 1 : ℕ) : ℝ) ^ p *
                  |((diagPerturbSet A₀ J' V)⁻¹ i₀ j₀ * d j₀ / d i₀)| ^ p) *
                (maxWeightedMinorNN
                  (replaceRowWithBasis (diagPerturbSet A₀ J' V) j₀ i₀)⁻¹
                  d (R'.erase i₀) (J'.erase j₀)) ^ p := by
              calc (maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p
                  ≤ (((n + 1 : ℕ) : ℝ) *
                      |((diagPerturbSet A₀ J' V)⁻¹ i₀ j₀ * d j₀ / d i₀)| *
                      maxWeightedMinorNN
                        (replaceRowWithBasis (diagPerturbSet A₀ J' V) j₀ i₀)⁻¹
                        d (R'.erase i₀) (J'.erase j₀)) ^ p :=
                    Real.rpow_le_rpow hm_pos.le hminor_le hp0
                _ = (((n + 1 : ℕ) : ℝ) *
                      |((diagPerturbSet A₀ J' V)⁻¹ i₀ j₀ * d j₀ / d i₀)|) ^ p *
                    (maxWeightedMinorNN
                      (replaceRowWithBasis (diagPerturbSet A₀ J' V) j₀ i₀)⁻¹
                      d (R'.erase i₀) (J'.erase j₀)) ^ p :=
                    Real.mul_rpow (by positivity) hM_prev_nn
                _ = (((n + 1 : ℕ) : ℝ) ^ p *
                      |((diagPerturbSet A₀ J' V)⁻¹ i₀ j₀ * d j₀ / d i₀)| ^ p) *
                    (maxWeightedMinorNN
                      (replaceRowWithBasis (diagPerturbSet A₀ J' V) j₀ i₀)⁻¹
                      d (R'.erase i₀) (J'.erase j₀)) ^ p := by
                    rw [Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hrpow
          have hsum1 : term i₀ j_sub₀ m₀ V ≤ ∑ m : Fin (48 * k + 1), term i₀ j_sub₀ m V :=
            Finset.single_le_sum (f := fun m => term i₀ j_sub₀ m V)
              (fun _ _ => zero_le) (Finset.mem_univ m₀)
          have hsum2 : (∑ m : Fin (48 * k + 1), term i₀ j_sub₀ m V) ≤
              ∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i₀ j_sub m V :=
            Finset.single_le_sum (f := fun j_sub => ∑ m : Fin (48 * k + 1), term i₀ j_sub m V)
              (fun _ _ => zero_le) (Finset.mem_univ j_sub₀)
          have hsum3 : (∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i₀ j_sub m V) ≤
              ∑ i ∈ R', ∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i j_sub m V :=
            Finset.single_le_sum
              (f := fun i => ∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i j_sub m V)
              (fun _ _ => zero_le) hi₀
          exact hle_term.trans (hsum1.trans (hsum2.trans hsum3))
        · have hm_zero : maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J' = 0 :=
            le_antisymm (not_lt.mp hm_pos) (maxWeightedMinorNN_nonneg _ _ _ _)
          rw [hm_zero, Real.zero_rpow hp_pos.ne', ENNReal.ofReal_zero]
          exact zero_le
      · rw [Set.indicator_of_notMem hV]
        exact zero_le
    have hterm_meas : ∀ (i : ι) (j_sub : J') (m : Fin (48 * k + 1)),
        Measurable (term i j_sub m) := by
      intro i j_sub m
      have hφ : Measurable (fun V : J' → ℝ =>
          φ_single i j_sub (restrictErase J' j_sub.1 V) (V j_sub)) :=
        measurable_singleVarPullback A₀ z₀ J' i j_sub d p hp0
      have hψ : Measurable (fun V : J' → ℝ =>
          ψ_next i j_sub m (restrictErase J' j_sub.1 V)) :=
        (measurable_ampIndicator (replaceRowWithBasis A₀ j_sub.1 i)
          (Function.update z₀ j_sub.1 (q_of m * d i))
          J₀ R₀ (J'.erase j_sub.1) (R'.erase i) d δ_next p hp0).comp
          (measurable_restrictErase J' j_sub.1)
      exact (measurable_const.mul hφ).mul hψ
    let B_real : ℝ := ((n + 1 : ℕ) : ℝ) ^ p * C₁ * (C * (k : ℝ) ^ 4) ^ n
    have hB_nn : 0 ≤ B_real := by
      dsimp only [B_real]
      positivity
    have hterm_int : ∀ i ∈ R', ∀ (j_sub : J') (m : Fin (48 * k + 1)),
        (∫⁻ V : J' → ℝ, term i j_sub m V ∂(Measure.pi μ')) ≤ ENNReal.ofReal B_real := by
      intro i hi j_sub m
      have hsplit_le := lintegral_pi_split_erase J' j_sub μ' (term i j_sub m)
      have heval : ∀ (V_r : J'.erase j_sub.1 → ℝ) (v : ℝ),
          term i j_sub m (joinEraseMeasurableEquiv J' j_sub (V_r, v)) =
            (c_n * φ_single i j_sub V_r v) * ψ_next i j_sub m V_r := by
        intro V_r v
        dsimp only [term]
        rw [restrictErase_joinEraseMeasurableEquiv J' j_sub V_r v,
            joinEraseMeasurableEquiv_apply_self J' j_sub V_r v]
      have hinner : ∀ V_r : J'.erase j_sub.1 → ℝ,
          (∫⁻ v : ℝ, term i j_sub m (joinEraseMeasurableEquiv J' j_sub (V_r, v))
            ∂(μ' j_sub)) ≤
            (c_n * ENNReal.ofReal C₁) * ψ_next i j_sub m V_r := by
        intro V_r
        simp_rw [heval V_r]
        have hψ_ne_top : ψ_next i j_sub m V_r ≠ ⊤ := by
          dsimp only [ψ_next]
          by_cases hmem : V_r ∈ ampEvent (replaceRowWithBasis A₀ j_sub.1 i)
              (Function.update z₀ j_sub.1 (q_of m * d i))
              J₀ R₀ (J'.erase j_sub.1) d δ_next
          · rw [Set.indicator_of_mem hmem]
            exact ENNReal.ofReal_ne_top
          · rw [Set.indicator_of_notMem hmem]
            exact ENNReal.zero_ne_top
        have hc_ne_top : c_n ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [lintegral_mul_const' (ψ_next i j_sub m V_r) _ hψ_ne_top,
            lintegral_const_mul' c_n _ hc_ne_top]
        have h1d : (∫⁻ v : ℝ, φ_single i j_sub V_r v ∂(μ' j_sub)) ≤ ENNReal.ofReal C₁ :=
          weighted_elim_single_var_pmoment (hμ ⟨j_sub.1, hJ' j_sub.2⟩)
            (diagPerturbSet A₀ (J'.erase j_sub.1) V_r) z₀ i j_sub.1 (d i) (d j_sub.1)
            (hd i (hR' hi)) (hd j_sub.1 (hJ₀R₀ (hJ' j_sub.2)))
        gcongr
      have hJ'_next : J'.erase j_sub.1 ⊆ J₀ := (Finset.erase_subset j_sub.1 J').trans hJ'
      have hJ'_next_card : (J'.erase j_sub.1).card = n := by
        rw [Finset.card_erase_of_mem j_sub.2, hJ'card]
        omega
      have hR'_next : R'.erase i ⊆ R₀ := (Finset.erase_subset i R').trans hR'
      have hfix_next : ∀ l ∈ R₀, l ∉ R'.erase i →
          ∃ r : ι, r ∉ J'.erase j_sub.1 ∧
            ∀ c : ι, replaceRowWithBasis A₀ j_sub.1 i r c = if c = l then 1 else 0 := by
        intro l hlR₀ hl_not_er
        by_cases hli : l = i
        · refine ⟨j_sub.1, Finset.notMem_erase j_sub.1 J', fun c => ?_⟩
          simp only [replaceRowWithBasis, Matrix.of_apply, ↓reduceIte, hli]
        · have hl_not_R' : l ∉ R' :=
            fun hlR' => hl_not_er (Finset.mem_erase.mpr ⟨hli, hlR'⟩)
          obtain ⟨r, hr_not_J', hAr⟩ := hfix l hlR₀ hl_not_R'
          have hr_not_er : r ∉ J'.erase j_sub.1 :=
            fun h => hr_not_J' (Finset.mem_of_mem_erase h)
          have hr_ne_j : r ≠ j_sub.1 := fun h => hr_not_J' (h ▸ j_sub.2)
          refine ⟨r, hr_not_er, fun c => ?_⟩
          simp only [replaceRowWithBasis, Matrix.of_apply, if_neg hr_ne_j, hAr c]
      have hih := ih hn_le_k (replaceRowWithBasis A₀ j_sub.1 i)
        (Function.update z₀ j_sub.1 (q_of m * d i))
        (J'.erase j_sub.1) hJ'_next hJ'_next_card (R'.erase i) hR'_next hfix_next
      have hcC_ne_top : c_n * ENNReal.ofReal C₁ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      calc (∫⁻ V : J' → ℝ, term i j_sub m V ∂(Measure.pi μ'))
          ≤ ∫⁻ V_r : J'.erase j_sub.1 → ℝ,
              ((c_n * ENNReal.ofReal C₁) * ψ_next i j_sub m V_r)
              ∂(Measure.pi (fun y : J'.erase j_sub.1 =>
                μ' ⟨y.1, Finset.mem_of_mem_erase y.2⟩)) :=
            hsplit_le.trans (lintegral_mono hinner)
        _ = (c_n * ENNReal.ofReal C₁) *
              ∫⁻ V_r : J'.erase j_sub.1 → ℝ, ψ_next i j_sub m V_r
                ∂(Measure.pi (fun y : J'.erase j_sub.1 => μ ⟨y.1, hJ'_next y.2⟩)) :=
            lintegral_const_mul' (c_n * ENNReal.ofReal C₁) _ hcC_ne_top
        _ ≤ (c_n * ENNReal.ofReal C₁) * ENNReal.ofReal ((C * (k : ℝ) ^ 4) ^ n) :=
            mul_le_mul_of_nonneg_left hih zero_le
        _ = ENNReal.ofReal B_real := by
            dsimp only [c_n, B_real]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    calc (∫⁻ V : J' → ℝ, 𝒰_succ.indicator
            (fun V => ENNReal.ofReal
              ((maxWeightedMinorNN (diagPerturbSet A₀ J' V)⁻¹ d R' J') ^ p)) V
            ∂(Measure.pi μ'))
        ≤ ∫⁻ V : J' → ℝ, (∑ i ∈ R', ∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i j_sub m V)
            ∂(Measure.pi μ') := lintegral_mono hpointwise
      _ = ∑ i ∈ R', ∫⁻ V : J' → ℝ,
            (∑ j_sub : J', ∑ m : Fin (48 * k + 1), term i j_sub m V) ∂(Measure.pi μ') := by
          refine lintegral_finsetSum R' fun i _ => ?_
          exact Finset.univ.measurable_sum fun j_sub _ =>
            Finset.univ.measurable_sum fun m _ => hterm_meas i j_sub m
      _ = ∑ i ∈ R', ∑ j_sub : J',
            ∫⁻ V : J' → ℝ, (∑ m : Fin (48 * k + 1), term i j_sub m V) ∂(Measure.pi μ') := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_finsetSum Finset.univ fun j_sub _ =>
            Finset.univ.measurable_sum fun m _ => hterm_meas i j_sub m
      _ = ∑ i ∈ R', ∑ j_sub : J', ∑ m : Fin (48 * k + 1),
            ∫⁻ V : J' → ℝ, term i j_sub m V ∂(Measure.pi μ') := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j_sub _ => ?_
          exact lintegral_finsetSum Finset.univ fun m _ => hterm_meas i j_sub m
      _ ≤ ∑ _i ∈ R', ∑ _j_sub : J', ∑ _m : Fin (48 * k + 1), ENNReal.ofReal B_real := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j_sub _ =>
            Finset.sum_le_sum fun m _ => hterm_int i hi j_sub m
      _ = ENNReal.ofReal
            ((R'.card : ℝ) * ((J'.card : ℝ) * (((48 * k + 1 : ℕ) : ℝ) * B_real))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin,
            ← ENNReal.ofReal_nsmul]
          simp only [nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((C * (k : ℝ) ^ 4) ^ (n + 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hR_le : (R'.card : ℝ) ≤ 2 * (k : ℝ) := by
            have h1 : R'.card ≤ 2 * k := (Finset.card_le_card hR').trans hR₀card
            exact_mod_cast h1
          have hJ_le : (J'.card : ℝ) ≤ (k : ℝ) := by
            have h2 : J'.card ≤ k := by omega
            exact_mod_cast h2
          have hmesh_le : ((48 * k + 1 : ℕ) : ℝ) ≤ 49 * (k : ℝ) := by
            have h3 : 48 * k + 1 ≤ 49 * k := by omega
            exact_mod_cast h3
          have hpow_le : ((n + 1 : ℕ) : ℝ) ^ p ≤ (k : ℝ) := by
            have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ n + 1)
            have hn1_lek : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
            calc ((n + 1 : ℕ) : ℝ) ^ p
                ≤ ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1_ge1 hp_le1
              _ = ((n + 1 : ℕ) : ℝ) := Real.rpow_one _
              _ ≤ (k : ℝ) := hn1_lek
          have hB_le : B_real ≤ (k : ℝ) * C₁ * (C * (k : ℝ) ^ 4) ^ n := by
            dsimp only [B_real]
            gcongr
          calc (R'.card : ℝ) * ((J'.card : ℝ) * (((48 * k + 1 : ℕ) : ℝ) * B_real))
              ≤ (2 * (k : ℝ)) * ((k : ℝ) * ((49 * (k : ℝ)) *
                  ((k : ℝ) * C₁ * (C * (k : ℝ) ^ 4) ^ n))) := by
                gcongr
            _ = (98 * C₁) * (k : ℝ) ^ 4 * (C * (k : ℝ) ^ 4) ^ n := by ring
            _ ≤ (100 * C₁) * (k : ℝ) ^ 4 * (C * (k : ℝ) ^ 4) ^ n := by
                have hrest_nn : 0 ≤ (k : ℝ) ^ 4 * (C * (k : ℝ) ^ 4) ^ n := by positivity
                nlinarith
            _ = (C * (k : ℝ) ^ 4) ^ (n + 1) := by
                dsimp only [C]
                rw [pow_succ']
                ring

/-- Step 4: **Full Lemma 2.3 (Weighted elimination, `lem:boxelim`)**:
for any Frostman parameters `(C_F, α_F)` (`0 < C_F`, `0 < α_F ≤ 1`), there exists a universal
constant `C > 0` depending ONLY on `(C_F, α_F)` such that for every finite index set `ι`,
deterministic real matrix `A : Matrix ι ι ℝ`, deterministic vector `z : ι → ℝ`, subsets
`J ⊆ R ⊆ univ` with `k = J.card ≥ 1` and `R.card ≤ 2 * k`, positive weights `d : ι → ℝ` on `R`,
and independent probability measures `μ : J → Measure ℝ` each satisfying
`HasFrostmanBound (μ j) C_F α_F`, letting `p = α_F / 2` and on the amplitude event
`𝒰 = {V | IsUnit (M V).det ∧ (∀ l ∈ R, |y_l| ≤ 2 d_l) ∧ (∀ j ∈ J, d_j / 2 ≤ |y_j|)}`,
we have
`∫⁻ V, 𝒰.indicator (fun V => ENNReal.ofReal ((maxWeightedMinorNN (M V)⁻¹ d R J) ^ p)) V ∂(Measure.pi μ) ≤ ENNReal.ofReal ((C * (k : ℝ) ^ 4) ^ k)`. -/
theorem lemma_2_3_weighted_elimination {C_F α_F : ℝ}
    (hCF : 0 < C_F) (hα0 : 0 < α_F) (hα1 : α_F ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
        (A : Matrix ι ι ℝ) (z : ι → ℝ)
        (J R : Finset ι) (hk : 1 ≤ J.card) (hJR : J ⊆ R) (hRcard : R.card ≤ 2 * J.card)
        (d : ι → ℝ) (hd : ∀ l ∈ R, 0 < d l)
        (μ : J → Measure ℝ) [∀ j : J, IsProbabilityMeasure (μ j)]
        (hμ : ∀ j : J, HasFrostmanBound (μ j) C_F α_F),
        let p : ℝ := α_F / 2
        let M : (J → ℝ) → Matrix ι ι ℝ := fun V =>
          A + Matrix.diagonal (fun l => if h : l ∈ J then V ⟨l, h⟩ else 0)
        let 𝒰 : Set (J → ℝ) := {V |
          IsUnit (M V).det ∧
          (∀ l ∈ R, |((M V)⁻¹ *ᵥ z) l| ≤ 2 * d l) ∧
          (∀ j ∈ J, d j / 2 ≤ |((M V)⁻¹ *ᵥ z) j|)}
        (∫⁻ V : J → ℝ, 𝒰.indicator
          (fun V => ENNReal.ofReal ((maxWeightedMinorNN (M V)⁻¹ d R J) ^ p)) V
          ∂(Measure.pi μ)) ≤
          ENNReal.ofReal ((C * (J.card : ℝ) ^ 4) ^ J.card) := by
  let C₁ : ℝ := 1 + 4 * C_F * (12 : ℝ) ^ α_F
  let C : ℝ := 100 * C₁
  have hC_pos : 0 < C := by
    dsimp only [C, C₁]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro ι _ _ A z J R hk hJR hRcard d hd μ _ hμ p M 𝒰
  have hfix0 : ∀ l ∈ R, l ∉ R → ∃ r : ι, r ∉ J ∧ ∀ c : ι, A r c = if c = l then 1 else 0 :=
    fun _ hl hnot => absurd hl hnot
  have hind := weighted_elimination_ind hCF hα0 hα1 J.card hk J R hJR hRcard d hd μ hμ
    J.card le_rfl A z J Finset.Subset.rfl rfl R Finset.Subset.rfl hfix0
  have h𝒰_sub :
      𝒰 ⊆ ampEvent A z J R J d (((J.card - J.card : ℕ) : ℝ) / (8 * (J.card : ℝ))) := by
    intro V hV
    obtain ⟨hunit, hyR, hyJ⟩ := hV
    have hδ0 : ((J.card - J.card : ℕ) : ℝ) / (8 * (J.card : ℝ)) = 0 := by simp
    refine ⟨hunit, ?_, ?_⟩
    · intro l hl
      rw [hδ0, add_zero]
      exact hyR l hl
    · intro l hl
      rw [hδ0, sub_zero]
      have hyJl : d l / 2 ≤ |((diagPerturbSet A J V)⁻¹ *ᵥ z) l| := hyJ l hl
      linarith
  refine le_trans (lintegral_mono fun V => ?_) hind
  by_cases hV : V ∈ 𝒰
  · exact le_of_eq (by rw [Set.indicator_of_mem hV, Set.indicator_of_mem (h𝒰_sub hV)]; rfl)
  · rw [Set.indicator_of_notMem hV]
    exact zero_le

end AndersonRandomWaves
