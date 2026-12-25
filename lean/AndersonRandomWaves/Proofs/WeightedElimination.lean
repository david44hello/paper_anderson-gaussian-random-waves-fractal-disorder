-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Weighted Determinant Elimination (Lemma 2.3 — Deterministic & 1D Cores)

Proves the deterministic pivoting linear algebra and 1D Frostman moment ingredients of
Lemma 2.3 (`lem:boxelim`) of the paper (the full multi-variable elimination induction is in
`WeightedEliminationFull.lean`):
1. `schur_pivot_inverse_and_shift`: dropping row/equation `j` and fixing unknown `i` when
   `T = M⁻¹` and `T i j ≠ 0` gives reduced inverse `T'_{lm} = T_{lm} - T_{lj} T_{im} / T_{ij}`
   and solution shift `y'_l - y_l = (T_{lj} / T_{ij}) * (y'_i - y_i)`.
2. `weighted_minor_pivot_le`: if `P = max |B_{lm}|` over `R' × J'` and `|B_{ij}| = P > 0`, then
   every `n`-minor of `B` on `I' × J'` (whether or not `i ∈ I'`) is bounded by `n * P * M_{n-1}`
   where `M_{n-1}` is the maximum `(n-1)`-minor of the weighted reduced inverse `B'`.
3. `fractional_linear_superlevel_cover` and `frostman_fractional_linear_pmoment`: under a Frostman
   interval bound `μ(closedBall a u) ≤ ENNReal.ofReal (C_F u^{α_F})` with `0 < α_F ≤ 1` and
   `p = α_F / 2`, a fractional-linear map `f(v) = (a v + b)/(c v + d)` restricted to `{|f(v)| ≤ 3}`
   has `∫⁻ 1_{|f|≤3} (4 |f'(v)|)^p dμ(v) ≤ ENNReal.ofReal (1 + 2 C_F 12^{α_F} / (1 - p/α_F))`.
4. `rounding_mesh_cover`: `48 * k + 1` grid points spaced by `1 / (8 * k)` covering `[-3, 3]`.
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Matrix BigOperators Finset
open scoped ENNReal

/-- Schur-pivot inverse and solution-shift identities (Lemma 2.3, step 1):
given an invertible matrix `M : Matrix ι ι ℝ` with `T = M⁻¹`, solution `y = T *ᵥ z`, and pivot
`(i, j)` with `T i j ≠ 0`, the reduced inverse `T' l m = T l m - T l j * T i m / T i j`
satisfies `M_red * T' = 1` on `(ι \ {j}) × (ι \ {i})` and any vector `y'` agreeing with
`M *ᵥ y' = z` off equation `j` satisfies `y' l - y l = (T l j / T i j) * (y' i - y i)`. -/
theorem schur_pivot_inverse_and_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (z : ι → ℝ) (i j : ι)
    (hpivot : M⁻¹ i j ≠ 0) :
    let T := M⁻¹
    let y := T *ᵥ z
    let T' : Matrix ι ι ℝ := Matrix.of fun l m => T l m - T l j * T i m / T i j
    (∀ l : ι, T' i l = 0) ∧
    (∀ l : ι, T' l j = 0) ∧
    (∀ (r m : ι), r ≠ j → m ≠ j →
      (∑ l ∈ Finset.univ.erase i, M r l * T' l m) = if r = m then 1 else 0) ∧
    (∀ (y' : ι → ℝ), (∀ r : ι, r ≠ j → (M *ᵥ y') r = z r) →
      ∀ l : ι, y' l - y l = (T l j / T i j) * (y' i - y i)) := by
  dsimp only
  have hMT : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hTM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    simp only [Matrix.of_apply]
    rw [mul_div_cancel_left₀ _ hpivot, sub_self]
  · intro l
    simp only [Matrix.of_apply]
    rw [mul_div_cancel_right₀ _ hpivot, sub_self]
  · intro r m hrj _hmj
    have hi0 : M r i * (M⁻¹ i m - M⁻¹ i j * M⁻¹ i m / M⁻¹ i j) = 0 := by
      rw [mul_div_cancel_left₀ _ hpivot, sub_self, mul_zero]
    have hsum_all : (∑ l ∈ Finset.univ.erase i,
        M r l * (M⁻¹ l m - M⁻¹ l j * M⁻¹ i m / M⁻¹ i j)) =
        ∑ l : ι, M r l * (M⁻¹ l m - M⁻¹ l j * M⁻¹ i m / M⁻¹ i j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi0, zero_add]
    simp only [Matrix.of_apply]
    rw [hsum_all]
    have hsplit : (∑ l : ι, M r l * (M⁻¹ l m - M⁻¹ l j * M⁻¹ i m / M⁻¹ i j)) =
        (∑ l : ι, M r l * M⁻¹ l m) - (∑ l : ι, M r l * M⁻¹ l j) * (M⁻¹ i m / M⁻¹ i j) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hsplit]
    have h1 : (∑ l : ι, M r l * M⁻¹ l m) = (M * M⁻¹) r m := rfl
    have h2 : (∑ l : ι, M r l * M⁻¹ l j) = (M * M⁻¹) r j := rfl
    rw [h1, h2, hMT, Matrix.one_apply, Matrix.one_apply_ne hrj, zero_mul, sub_zero]
  · intro y' hy' l
    have hMy : M *ᵥ (M⁻¹ *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, hMT, Matrix.one_mulVec]
    set d : ι → ℝ := fun k => y' k - (M⁻¹ *ᵥ z) k
    have hd_def : d = y' - M⁻¹ *ᵥ z := rfl
    have hMd_off : ∀ r : ι, r ≠ j → (M *ᵥ d) r = 0 := by
      intro r hr
      rw [hd_def, Matrix.mulVec_sub, Pi.sub_apply, hy' r hr, hMy, sub_self]
    have hd_recover : d = M⁻¹ *ᵥ (M *ᵥ d) := by
      rw [Matrix.mulVec_mulVec, hTM, Matrix.one_mulVec]
    have hd_val : ∀ k : ι, d k = M⁻¹ k j * (M *ᵥ d) j := by
      intro k
      have hk := congr_fun hd_recover k
      rw [hk]
      change (∑ r : ι, M⁻¹ k r * (M *ᵥ d) r) = M⁻¹ k j * (M *ᵥ d) j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hzero : (∑ r ∈ Finset.univ.erase j, M⁻¹ k r * (M *ᵥ d) r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [hMd_off r (Finset.ne_of_mem_erase hr), mul_zero]
      rw [hzero, add_zero]
    have hdi : d i = M⁻¹ i j * (M *ᵥ d) j := hd_val i
    have hdl : d l = M⁻¹ l j * (M *ᵥ d) j := hd_val l
    change d l = (M⁻¹ l j / M⁻¹ i j) * d i
    rw [hdl, hdi]
    field_simp [hpivot]

private lemma det_unit_spike_row {m : ℕ} (j0 : Fin (m + 1)) (c_factor : Fin (m + 1) → ℝ) :
    (Matrix.of fun r c : Fin (m + 1) =>
      (if r = c then (1 : ℝ) else 0) - (if r = j0 ∧ c ≠ j0 then c_factor c else 0)).det = 1 := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r c =>
      (if r = c then (1 : ℝ) else 0) - (if r = j0 ∧ c ≠ j0 then c_factor c else 0)
  change U.det = 1
  -- Expand det U along row j0? No, expand det U along column... wait:
  -- For c ≠ j0, column c of U has nonzeros at r = c (value 1) and r = j0 (value -c_factor c).
  -- Column j0 of U has U r j0 = (if r = j0 then 1 else 0) - (if r = j0 ∧ j0 ≠ j0 then ... else 0)
  -- = if r = j0 then 1 else 0!
  -- So expand U (NOT Uᵀ!) along column j0!
  rw [Matrix.det_succ_column U j0]
  have h_col : ∀ r : Fin (m + 1), U r j0 = if r = j0 then 1 else 0 := by
    intro r
    simp only [U, Matrix.of_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_zero]
  rw [Finset.sum_eq_single j0]
  · rw [h_col j0, if_pos rfl, mul_one]
    have h_sub : U.submatrix j0.succAbove j0.succAbove = 1 := by
      ext a b
      simp only [Matrix.submatrix_apply, U, Matrix.of_apply, Matrix.one_apply]
      have ha_ne : j0.succAbove a ≠ j0 := Fin.succAbove_ne j0 a
      simp only [ha_ne, false_and, ↓reduceIte, sub_zero]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : j0.succAbove a ≠ j0.succAbove b :=
          fun h => hab (Fin.succAbove_right_injective h)
        simp [hne, hab]
    rw [h_sub, Matrix.det_one, mul_one]
    rw [← two_mul, pow_mul]
    norm_num
  · intro r _ hr
    rw [h_col r, if_neg hr, mul_zero, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ j0))

private lemma det_col_elim_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j0 : Fin (m + 1)) (c_factor : Fin (m + 1) → ℝ) :
    (Matrix.of fun r c => if c = j0 then A r j0 else A r c - A r j0 * c_factor c).det =
      A.det := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r c =>
      (if r = c then (1 : ℝ) else 0) - (if r = j0 ∧ c ≠ j0 then c_factor c else 0)
  have hAU : A * U = Matrix.of fun r c =>
      if c = j0 then A r j0 else A r c - A r j0 * c_factor c := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply, U]
    by_cases hc : c = j0
    · subst hc
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hc, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      have hsum : (∑ x : Fin (m + 1),
          A r x * ((if x = c then (1 : ℝ) else 0) - if x = j0 then c_factor c else 0)) =
          (∑ x : Fin (m + 1), A r x * if x = c then (1 : ℝ) else 0) -
          (∑ x : Fin (m + 1), A r x * if x = j0 then c_factor c else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hsum]
      simp [mul_ite]
  rw [← hAU, Matrix.det_mul, det_unit_spike_row j0 c_factor, mul_one]

private noncomputable def equivEraseOfEquiv {X : Type*} [DecidableEq X] {m : ℕ}
    (S : Finset X) (e : Fin (m + 1) ≃ {x // x ∈ S}) (k0 : Fin (m + 1)) :
    Fin m ≃ {x // x ∈ S.erase (e k0).1} :=
  Equiv.ofBijective
    (fun a : Fin m =>
      ⟨(e (k0.succAbove a)).1, by
        rw [Finset.mem_erase]
        refine ⟨?_, (e (k0.succAbove a)).2⟩
        intro heq
        exact Fin.succAbove_ne k0 a (e.injective (Subtype.ext heq))⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a₁ a₂ h => by
          have h1 : (e (k0.succAbove a₁)).1 = (e (k0.succAbove a₂)).1 :=
            congr_arg (fun z : {x // x ∈ S.erase (e k0).1} => z.1) h
          exact Fin.succAbove_right_injective (e.injective (Subtype.ext h1)),
       by
          rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (e k0).2]
          have hcard : S.card = m + 1 := by
            rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
          omega⟩)

/-- Weighted minor pivot inequality (Lemma 2.3, step 2):
for `n ≥ 1`, an `n × n` matrix `B` over `ℝ` with pivot `(i₀, j₀)` where `B i₀ j₀ ≠ 0`
(or an `I' × J'` submatrix of `B : Matrix R' J' ℝ` where `(i, j)` maximizes `|B_{lm}|` with
value `P = |B i j| > 0`), the reduced matrix `B'_{lm} = B_{lm} - B_{lj} B_{im} / B_{ij}`
satisfies `|det B_{I' J'}| ≤ n * P * max_{I'' ⊂ I', |I''|=n-1} |det B'_{I'', J'\{j}}|`.
Note: works even when `i ∉ I'`. -/
theorem weighted_minor_pivot_le {R J : Type*} [DecidableEq R] [DecidableEq J]
    {m : ℕ} (B : Matrix R J ℝ) (I' : Finset R) (J' : Finset J)
    (hI : I'.card = m + 1) (hJ : J'.card = m + 1) (i : R) (j : J) (hj : j ∈ J')
    (hP : B i j ≠ 0) (hmax : ∀ l ∈ I', |B l j| ≤ |B i j|)
    (M_prev : ℝ) (hM_nonneg : 0 ≤ M_prev)
    (hM_bound : ∀ l ∈ I',
      let B' : Matrix R J ℝ := Matrix.of fun r c => B r c - B r j * B i c / B i j
      ∀ (eR : Fin m ≃ {r // r ∈ I'.erase l})
        (eJ : Fin m ≃ {c // c ∈ J'.erase j}),
        |(B'.submatrix (fun a => (eR a).1) (fun b => (eJ b).1)).det| ≤ M_prev)
    (eR0 : Fin (m + 1) ≃ {r // r ∈ I'}) (eJ0 : Fin (m + 1) ≃ {c // c ∈ J'}) :
    |(B.submatrix (fun a => (eR0 a).1) (fun b => (eJ0 b).1)).det| ≤
      ((m + 1 : ℕ) : ℝ) * |B i j| * M_prev := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    B.submatrix (fun a => (eR0 a).1) (fun b => (eJ0 b).1)
  let j0 : Fin (m + 1) := eJ0.symm ⟨j, hj⟩
  have hj0 : (eJ0 j0).1 = j := congr_arg Subtype.val (eJ0.apply_symm_apply ⟨j, hj⟩)
  let c_factor : Fin (m + 1) → ℝ := fun c => B i (eJ0 c).1 / B i j
  let A_red : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r c => if c = j0 then A r j0 else A r c - A r j0 * c_factor c
  have hdet_eq : A.det = A_red.det := (det_col_elim_eq A j0 c_factor).symm
  change |A.det| ≤ ((m + 1 : ℕ) : ℝ) * |B i j| * M_prev
  rw [hdet_eq, Matrix.det_succ_column A_red j0]
  let B' : Matrix R J ℝ := Matrix.of fun r c => B r c - B r j * B i c / B i j
  let eJ_raw : Fin m ≃ {c // c ∈ J'.erase (eJ0 j0).1} := equivEraseOfEquiv J' eJ0 j0
  let eJ_sub : Fin m ≃ {c // c ∈ J'.erase j} :=
    eJ_raw.trans (Equiv.subtypeEquivRight (fun c => by rw [hj0]))
  have heJ_apply : ∀ b : Fin m, (eJ_sub b).1 = (eJ0 (j0.succAbove b)).1 := fun _ => rfl
  have hterm_le : ∀ r : Fin (m + 1),
      |(-1 : ℝ) ^ ((r : ℕ) + (j0 : ℕ)) * A_red r j0 *
        (A_red.submatrix r.succAbove j0.succAbove).det| ≤ |B i j| * M_prev := by
    intro r
    let l := (eR0 r).1
    have hl : l ∈ I' := (eR0 r).2
    let eR_sub : Fin m ≃ {x // x ∈ I'.erase l} := equivEraseOfEquiv I' eR0 r
    have heR_apply : ∀ a : Fin m, (eR_sub a).1 = (eR0 (r.succAbove a)).1 := fun _ => rfl
    have hsub_eq : A_red.submatrix r.succAbove j0.succAbove =
        B'.submatrix (fun a => (eR_sub a).1) (fun b => (eJ_sub b).1) := by
      ext a b
      simp only [Matrix.submatrix_apply, A_red, Matrix.of_apply, Fin.succAbove_ne j0 b,
        ↓reduceIte, A, c_factor, hj0, B', heR_apply, heJ_apply]
      ring
    have hA_rj0 : A_red r j0 = B l j := by
      simp only [A_red, Matrix.of_apply, ↓reduceIte, A, Matrix.submatrix_apply, hj0, l]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hA_rj0, hsub_eq]
    exact mul_le_mul (hmax l hl) (hM_bound l hl eR_sub eJ_sub) (abs_nonneg _) (abs_nonneg _)
  calc |∑ r : Fin (m + 1), (-1 : ℝ) ^ ((r : ℕ) + (j0 : ℕ)) * A_red r j0 *
          (A_red.submatrix r.succAbove j0.succAbove).det|
      ≤ ∑ r : Fin (m + 1), |(-1 : ℝ) ^ ((r : ℕ) + (j0 : ℕ)) * A_red r j0 *
          (A_red.submatrix r.succAbove j0.succAbove).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin (m + 1), (|B i j| * M_prev) := Finset.sum_le_sum fun r _ => hterm_le r
    _ = ((m + 1 : ℕ) : ℝ) * |B i j| * M_prev := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Fractional-linear superlevel measure bound (Lemma 2.3, step 3):
for real `a, b, c, d` with `Δ = a * d - b * c`, let `f(v) = (a * v + b) / (c * v + d)` and
`g(v) = Δ / (c * v + d)^2` (its derivative off `c * v + d = 0`). For any `u > 0`, the set
`{v : ℝ | c * v + d ≠ 0 ∧ |f v| ≤ 3 ∧ u / 4 ≤ |g v|}` is covered by the union of at most two
closed intervals each of length at most `24 / u` (and is empty if `c = 0` or `Δ = 0` for large `u`,
or in general covered by 2 closed intervals of radius `12 / u`). -/
theorem fractional_linear_superlevel_cover (a b c d u : ℝ) (hu : 0 < u) :
    ∃ x₁ x₂ : ℝ,
      {v : ℝ | c * v + d ≠ 0 ∧ |(a * v + b) / (c * v + d)| ≤ 3 ∧
        u / 4 ≤ |(a * d - b * c) / (c * v + d) ^ 2|} ⊆
      Metric.closedBall x₁ (12 / u) ∪ Metric.closedBall x₂ (12 / u) := by
  set S : Set ℝ := {v : ℝ | c * v + d ≠ 0 ∧ |(a * v + b) / (c * v + d)| ≤ 3 ∧
    u / 4 ≤ |(a * d - b * c) / (c * v + d) ^ 2|}
  by_cases hS : S.Nonempty
  · have hdiam : ∀ v₁ ∈ S, ∀ v₂ ∈ S, |v₁ - v₂| ≤ 24 / u := by
      intro v₁ hv₁ v₂ hv₂
      rcases hv₁ with ⟨ht₁, hf₁, hg₁⟩
      rcases hv₂ with ⟨ht₂, hf₂, hg₂⟩
      set Δ := a * d - b * c
      have hΔ_pos : 0 < |Δ| := by
        have hpos : 0 < u / 4 := by positivity
        have h1 : 0 < |Δ / (c * v₁ + d) ^ 2| := lt_of_lt_of_le hpos hg₁
        rw [abs_div, abs_sq] at h1
        have ht1_pos : 0 < (c * v₁ + d) ^ 2 := sq_pos_of_ne_zero ht₁
        have h2 := mul_pos h1 ht1_pos
        rwa [div_mul_cancel₀ _ (ne_of_gt ht1_pos)] at h2
      have hid : (a * v₁ + b) / (c * v₁ + d) - (a * v₂ + b) / (c * v₂ + d) =
          Δ * (v₁ - v₂) / ((c * v₁ + d) * (c * v₂ + d)) := by
        rw [div_sub_div _ _ ht₁ ht₂]
        congr 1
        dsimp [Δ]
        ring
      have habs_diff : |(a * v₁ + b) / (c * v₁ + d) - (a * v₂ + b) / (c * v₂ + d)| ≤ 6 := by
        calc |(a * v₁ + b) / (c * v₁ + d) - (a * v₂ + b) / (c * v₂ + d)|
            ≤ |(a * v₁ + b) / (c * v₁ + d)| + |(a * v₂ + b) / (c * v₂ + d)| := abs_sub _ _
          _ ≤ 3 + 3 := add_le_add hf₁ hf₂
          _ = 6 := by norm_num
      have h_t1_sq : (c * v₁ + d) ^ 2 ≤ 4 * |Δ| / u := by
        rw [abs_div, abs_sq] at hg₁
        have ht1_pos : 0 < (c * v₁ + d) ^ 2 := sq_pos_of_ne_zero ht₁
        rw [le_div_iff₀ ht1_pos] at hg₁
        rw [le_div_iff₀ hu]
        linarith
      have h_t2_sq : (c * v₂ + d) ^ 2 ≤ 4 * |Δ| / u := by
        rw [abs_div, abs_sq] at hg₂
        have ht2_pos : 0 < (c * v₂ + d) ^ 2 := sq_pos_of_ne_zero ht₂
        rw [le_div_iff₀ ht2_pos] at hg₂
        rw [le_div_iff₀ hu]
        linarith
      have h_prod_sq : (|c * v₁ + d| * |c * v₂ + d|) ^ 2 ≤ (4 * |Δ| / u) ^ 2 := by
        have hnn : 0 ≤ 4 * |Δ| / u := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (le_of_lt hu)
        calc (|c * v₁ + d| * |c * v₂ + d|) ^ 2
            = (c * v₁ + d) ^ 2 * (c * v₂ + d) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
          _ ≤ (4 * |Δ| / u) * (4 * |Δ| / u) := mul_le_mul h_t1_sq h_t2_sq (sq_nonneg _) hnn
          _ = (4 * |Δ| / u) ^ 2 := (sq _).symm
      have h_prod : |c * v₁ + d| * |c * v₂ + d| ≤ 4 * |Δ| / u := by
        have hnn : 0 ≤ 4 * |Δ| / u := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (le_of_lt hu)
        exact nonneg_le_nonneg_of_sq_le_sq hnn (by simpa only [sq] using h_prod_sq)
      have h_eq : |Δ| * |v₁ - v₂| =
          |(a * v₁ + b) / (c * v₁ + d) - (a * v₂ + b) / (c * v₂ + d)| *
            (|c * v₁ + d| * |c * v₂ + d|) := by
        have hprod_ne : |c * v₁ + d| * |c * v₂ + d| ≠ 0 :=
          mul_ne_zero (abs_ne_zero.mpr ht₁) (abs_ne_zero.mpr ht₂)
        have h1 := congr_arg abs hid
        rw [abs_div, abs_mul, abs_mul] at h1
        rw [h1, div_mul_cancel₀ _ hprod_ne]
      have h_ineq : |Δ| * |v₁ - v₂| ≤ 6 * (4 * |Δ| / u) := by
        rw [h_eq]
        exact mul_le_mul habs_diff h_prod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      have h_ineq2 : |Δ| * |v₁ - v₂| ≤ |Δ| * (24 / u) := by
        calc |Δ| * |v₁ - v₂| ≤ 6 * (4 * |Δ| / u) := h_ineq
          _ = |Δ| * (24 / u) := by ring
      exact le_of_mul_le_mul_left h_ineq2 hΔ_pos
    rcases hS with ⟨v₀, hv₀⟩
    have hBddBelow : BddBelow S := ⟨v₀ - 24 / u, fun v hv => by
      have h := (abs_le.mp (hdiam v hv v₀ hv₀)).1
      linarith⟩
    have hBddAbove : BddAbove S := ⟨v₀ + 24 / u, fun v hv => by
      have h := (abs_le.mp (hdiam v hv v₀ hv₀)).2
      linarith⟩
    let s := sInf S
    let M := sSup S
    have hMs : M - s ≤ 24 / u := by
      have h1 : M ≤ s + 24 / u := by
        refine csSup_le ⟨v₀, hv₀⟩ fun v hv => ?_
        have h2 : s ≥ v - 24 / u := by
          refine le_csInf ⟨v₀, hv₀⟩ fun w hw => ?_
          have h3 := (abs_le.mp (hdiam v hv w hw)).2
          linarith
        linarith
      linarith
    refine ⟨(s + M) / 2, (s + M) / 2, fun v hv => Or.inl ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hsv : s ≤ v := csInf_le hBddBelow hv
    have hvM : v ≤ M := le_csSup hBddAbove hv
    have hhalf : 24 / u / 2 = 12 / u := by ring
    constructor <;> linarith
  · refine ⟨0, 0, fun v hv => False.elim (hS ⟨v, hv⟩)⟩

/-- Frostman `p`-moment bound for the fractional-linear derivative on `{|f| ≤ 3}` (Lemma 2.3, step 4):
under `HasFrostmanBound μ C_F α_F` with `p = α_F / 2`, the restricted `p`-moment of
`4 * |f'(v)|` on `{c v + d ≠ 0 ∧ |f v| ≤ 3}` is bounded by an explicit constant depending only
on `(C_F, α_F)`. -/
theorem frostman_fractional_linear_pmoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C_F α_F : ℝ} (hF : HasFrostmanBound μ C_F α_F) (a b c d : ℝ) :
    let p := α_F / 2
    let E : Set ℝ := {v : ℝ | c * v + d ≠ 0 ∧ |(a * v + b) / (c * v + d)| ≤ 3}
    ∫⁻ v in E, ENNReal.ofReal ((4 * |(a * d - b * c) / (c * v + d) ^ 2|) ^ p) ∂μ ≤
      ENNReal.ofReal (1 + 2 * C_F * (12 : ℝ) ^ α_F * (1 / (1 - p / α_F))) := by
  dsimp only
  rcases hF with ⟨hCF_pos, hα_pos, hα_lt_one, hFrost⟩
  set p : ℝ := α_F / 2
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt_α : p < α_F := by dsimp [p]; linarith
  let E : Set ℝ := {v : ℝ | c * v + d ≠ 0 ∧ |(a * v + b) / (c * v + d)| ≤ 3}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {v : ℝ | c * v + d ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const |>.measurableSet
    have h2 : MeasurableSet {v : ℝ | |(a * v + b) / (c * v + d)| ≤ 3} :=
      measurableSet_le (by fun_prop) measurable_const
    exact h1.inter h2
  let g : ℝ → ℝ := E.indicator (fun v => 4 * |(a * d - b * c) / (c * v + d) ^ 2|)
  have hg_nn : ∀ v, 0 ≤ g v := fun v => Set.indicator_apply_nonneg (fun _ => by positivity)
  have hg_meas : Measurable g := by
    refine Measurable.indicator ?_ hE_meas
    fun_prop
  -- Notice ∫⁻ v in E, ofReal ((4 * |...|)^p) ∂μ = ∫⁻ v, ofReal ((g v)^p) ∂μ
  have hint_eq : (∫⁻ v in E, ENNReal.ofReal ((4 * |(a * d - b * c) / (c * v + d) ^ 2|) ^ p) ∂μ) =
      ∫⁻ v, ENNReal.ofReal (g v ^ p) ∂μ := by
    rw [← lintegral_indicator hE_meas]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ E
    · simp [g, hv]
    · simp [g, hv, Real.zero_rpow (ne_of_gt hp_pos)]
  rw [hint_eq]
  have hrpow_layercake : (∫⁻ v, ENNReal.ofReal (g v ^ p) ∂μ) =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
        μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1)) := by
    have h_rpow_ii : ∀ t : ℝ, IntervalIntegrable (fun s : ℝ => s ^ (p - 1)) volume 0 t :=
      fun _ => intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
    have h_g_intble : ∀ t > 0, IntervalIntegrable (fun s : ℝ => p * s ^ (p - 1)) volume 0 t :=
      fun t _ => ⟨(h_rpow_ii t).1.const_mul p, (h_rpow_ii t).2.const_mul p⟩
    have h_g_mble : Measurable (fun s : ℝ => p * s ^ (p - 1)) :=
      measurable_const.mul (measurable_id.pow_const (p - 1))
    have h_g_nn : ∀ t > 0, 0 ≤ p * t ^ (p - 1) :=
      fun t ht => mul_nonneg (le_of_lt hp_pos) (Real.rpow_nonneg (le_of_lt ht) _)
    have h_lc :=
      MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite
        μ (hg_nn : 0 ≤ g) hg_meas h_g_intble h_g_mble h_g_nn
    have h_prim : ∀ v : ℝ, (∫ s in (0 : ℝ)..g v, p * s ^ (p - 1)) = g v ^ p := by
      intro v
      rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < p - 1))]
      have hp1 : p - 1 + 1 = p := sub_add_cancel p 1
      have hp_ne : p ≠ 0 := ne_of_gt hp_pos
      rw [hp1, Real.zero_rpow hp_ne, sub_zero, mul_comm, div_mul_cancel₀ _ hp_ne]
    have h_lhs : (∫⁻ v, ENNReal.ofReal (g v ^ p) ∂μ) =
        ∫⁻ v, ENNReal.ofReal (∫ s in (0 : ℝ)..g v, p * s ^ (p - 1)) ∂μ := by
      refine lintegral_congr fun v => ?_
      rw [h_prim v]
    rw [h_lhs, h_lc]
    have h_rhs : (∫⁻ t in Set.Ioi (0 : ℝ),
        μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (p * t ^ (p - 1))) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal p * (μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))) := by
      refine lintegral_congr fun t => ?_
      rw [ENNReal.ofReal_mul (le_of_lt hp_pos), mul_left_comm]
    rw [h_rhs, lintegral_const_mul' (ENNReal.ofReal p) _ ENNReal.ofReal_ne_top]
  rw [hrpow_layercake]
  -- Split Ioi 0 into Ioc 0 1 ∪ Ioi 1
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have h_disj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi_same
  rw [hIoi_split, lintegral_union measurableSet_Ioi h_disj, mul_add]
  -- Part 1: integral over Ioc 0 1 is ≤ 1
  have h_part1 : ENNReal.ofReal p *
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))) ≤
      ENNReal.ofReal 1 := by
    have h_le : (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))) ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
      calc μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))
          ≤ 1 * ENNReal.ofReal (t ^ (p - 1)) := by
            gcongr
            exact prob_le_one
        _ = ENNReal.ofReal (t ^ (p - 1)) := one_mul _
    have h_int1 : (∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ^ (p - 1)) = 1 / p := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith : -1 < p - 1))]
      simp [Real.zero_rpow (ne_of_gt hp_pos), Real.one_rpow]
    have h_intble1 : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).1
    have h_lint1 : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1))) =
        ENNReal.ofReal (1 / p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal h_intble1, h_int1]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg (le_of_lt ht.1) _
    calc ENNReal.ofReal p *
          (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ENNReal.ofReal p * ENNReal.ofReal (1 / p) := by
          gcongr
          exact h_le.trans_eq h_lint1
      _ = ENNReal.ofReal (p * (1 / p)) := (ENNReal.ofReal_mul (le_of_lt hp_pos)).symm
      _ = ENNReal.ofReal 1 := by rw [mul_one_div_cancel (ne_of_gt hp_pos)]
  -- Part 2: integral over Ioi 1
  have h_meas_tail : ∀ t : ℝ, 0 < t →
      μ {v : ℝ | t ≤ g v} ≤ ENNReal.ofReal (2 * C_F * (12 / t) ^ α_F) := by
    intro t ht
    rcases fractional_linear_superlevel_cover a b c d t ht with ⟨x₁, x₂, hcov⟩
    have hsub : {v : ℝ | t ≤ g v} ⊆
        Metric.closedBall x₁ (12 / t) ∪ Metric.closedBall x₂ (12 / t) := by
      intro v hv
      refine hcov ?_
      have hvE : v ∈ E := by
        by_contra hnot
        have hg0 : g v = 0 := Set.indicator_of_notMem hnot _
        linarith [ Set.mem_setOf.mp hv ]
      have hgv : g v = 4 * |(a * d - b * c) / (c * v + d) ^ 2| := Set.indicator_of_mem hvE _
      have hle : t ≤ 4 * |(a * d - b * c) / (c * v + d) ^ 2| := by
        have h1 : t ≤ g v := hv
        rwa [hgv] at h1
      exact ⟨hvE.1, hvE.2, by linarith⟩
    have hr_pos : 0 < 12 / t := div_pos (by norm_num) ht
    have hball : ∀ x : ℝ, μ (Metric.closedBall x (12 / t)) ≤
        ENNReal.ofReal (C_F * (12 / t) ^ α_F) :=
      fun x => hFrost x (12 / t) hr_pos
    calc μ {v : ℝ | t ≤ g v}
        ≤ μ (Metric.closedBall x₁ (12 / t) ∪ Metric.closedBall x₂ (12 / t)) := measure_mono hsub
      _ ≤ μ (Metric.closedBall x₁ (12 / t)) + μ (Metric.closedBall x₂ (12 / t)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (C_F * (12 / t) ^ α_F) + ENNReal.ofReal (C_F * (12 / t) ^ α_F) :=
          add_le_add (hball x₁) (hball x₂)
      _ = ENNReal.ofReal (2 * C_F * (12 / t) ^ α_F) := by
          have hnn : 0 ≤ C_F * (12 / t) ^ α_F := by positivity
          rw [← ENNReal.ofReal_add hnn hnn]
          ring_nf
  have h_part2 : ENNReal.ofReal p *
      (∫⁻ t in Set.Ioi (1 : ℝ), μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))) ≤
      ENNReal.ofReal (2 * C_F * (12 : ℝ) ^ α_F * (1 / (1 - p / α_F))) := by
    let K : ℝ := 2 * C_F * (12 : ℝ) ^ α_F
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have h_le : (∫⁻ t in Set.Ioi (1 : ℝ), μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))) ≤
        ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (K * t ^ (p - 1 - α_F)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      calc μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal (2 * C_F * (12 / t) ^ α_F) * ENNReal.ofReal (t ^ (p - 1)) := by
            gcongr
            exact h_meas_tail t ht_pos
        _ = ENNReal.ofReal (2 * C_F * (12 / t) ^ α_F * t ^ (p - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (K * t ^ (p - 1 - α_F)) := by
            congr 1
            rw [Real.div_rpow (by norm_num) (le_of_lt ht_pos), div_eq_mul_inv,
                ← Real.rpow_neg (le_of_lt ht_pos)]
            dsimp [K]
            have hpow : t ^ (-α_F) * t ^ (p - 1) = t ^ (p - 1 - α_F) := by
              rw [← Real.rpow_add ht_pos]
              congr 1
              ring
            calc 2 * C_F * ((12 : ℝ) ^ α_F * t ^ (-α_F)) * t ^ (p - 1)
                = 2 * C_F * (12 : ℝ) ^ α_F * (t ^ (-α_F) * t ^ (p - 1)) := by ring
              _ = 2 * C_F * (12 : ℝ) ^ α_F * t ^ (p - 1 - α_F) := by rw [hpow]
    have hexp_lt : p - 1 - α_F < -1 := by linarith
    have h_intble2 : IntegrableOn (fun t : ℝ => K * t ^ (p - 1 - α_F)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul K
    have h_int2 : (∫ t : ℝ in Set.Ioi (1 : ℝ), K * t ^ (p - 1 - α_F)) = K / (α_F - p) := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt zero_lt_one]
      rw [Real.one_rpow]
      have hne : p - 1 - α_F + 1 ≠ 0 := by linarith
      have hne2 : α_F - p ≠ 0 := by linarith
      field_simp
      ring
    have h_lint2 : (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (K * t ^ (p - 1 - α_F))) =
        ENNReal.ofReal (K / (α_F - p)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal h_intble2, h_int2]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      positivity
    calc ENNReal.ofReal p *
          (∫⁻ t in Set.Ioi (1 : ℝ), μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ENNReal.ofReal p * ENNReal.ofReal (K / (α_F - p)) := by
          gcongr
          exact h_le.trans_eq h_lint2
      _ = ENNReal.ofReal (p * (K / (α_F - p))) := (ENNReal.ofReal_mul (le_of_lt hp_pos)).symm
      _ ≤ ENNReal.ofReal (K * (1 / (1 - p / α_F))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : p / (α_F - p) = 1 := by
            dsimp [p]
            have : α_F - α_F / 2 ≠ 0 := by linarith
            field_simp
            ring
          have h2 : 1 / (1 - p / α_F) = 2 := by
            dsimp [p]
            have : α_F ≠ 0 := ne_of_gt hα_pos
            field_simp
            ring
          have h3 : p * (K / (α_F - p)) = K * (p / (α_F - p)) := by ring
          rw [h3, h1, h2]
          linarith
  calc ENNReal.ofReal p *
        (∫⁻ t in Set.Ioc 0 1, μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal p *
        (∫⁻ t in Set.Ioi 1, μ {v : ℝ | t ≤ g v} * ENNReal.ofReal (t ^ (p - 1)))
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * C_F * (12 : ℝ) ^ α_F * (1 / (1 - p / α_F))) :=
        add_le_add h_part1 h_part2
    _ = ENNReal.ofReal (1 + 2 * C_F * (12 : ℝ) ^ α_F * (1 / (1 - p / α_F))) := by
        have h_rhs_nn : 0 ≤ 2 * C_F * (12 : ℝ) ^ α_F * (1 / (1 - p / α_F)) := by
          have : 0 < 1 - p / α_F := by
            dsimp [p]
            rw [div_right_comm, div_self (ne_of_gt hα_pos)]
            norm_num
          positivity
        rw [← ENNReal.ofReal_add zero_le_one h_rhs_nn]

/-- Rounding mesh lemma (Lemma 2.3): for any `k ≥ 1`, the interval `[-3, 3]` is covered by
`48 * k + 1` grid points spaced by `1 / (8 * k)`, so every `t ∈ [-3, 3]` lies within `1 / (8 * k)`
of a deterministic mesh point. -/
theorem rounding_mesh_cover (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : |t| ≤ 3) :
    ∃ m : Fin (48 * k + 1),
      |t - (-3 + (m.1 : ℝ) / (8 * (k : ℝ)))| ≤ 1 / (8 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h8k_pos : (0 : ℝ) < 8 * (k : ℝ) := by positivity
  have ht_bounds := abs_le.mp ht
  set x : ℝ := (t + 3) * (8 * (k : ℝ))
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    have : 0 ≤ t + 3 := by linarith
    positivity
  have hx_le : x ≤ (48 * k : ℕ) := by
    dsimp [x]
    push_cast
    nlinarith
  let n : ℕ := ⌊x⌋₊
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_le_48k : n ≤ 48 * k := Nat.floor_le_of_le hx_le
  refine ⟨⟨n, Nat.lt_succ_of_le hn_le_48k⟩, ?_⟩
  simp only
  have h_diff_nonneg : 0 ≤ t - (-3 + (n : ℝ) / (8 * (k : ℝ))) := by
    have : (n : ℝ) / (8 * (k : ℝ)) ≤ t + 3 := by
      rw [div_le_iff₀ h8k_pos]
      exact hn_le_x
    linarith
  have h_diff_le : t - (-3 + (n : ℝ) / (8 * (k : ℝ))) ≤ 1 / (8 * (k : ℝ)) := by
    have : t + 3 ≤ ((n : ℝ) + 1) / (8 * (k : ℝ)) := by
      rw [le_div_iff₀ h8k_pos]
      exact le_of_lt hx_lt_n1
    have hdiv : ((n : ℝ) + 1) / (8 * (k : ℝ)) = (n : ℝ) / (8 * (k : ℝ)) + 1 / (8 * (k : ℝ)) :=
      add_div _ _ _
    linarith
  rw [abs_of_nonneg h_diff_nonneg]
  exact h_diff_le

end AndersonRandomWaves
