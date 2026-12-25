-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rademacher Sign Symmetry, Conditional CLT, and Torus Transfer (Section 6)

Proves the core theorems of Section 6 of the paper:
1. `rademacher_second_moment`: `𝔼_ε [X_i X_j] = A_{ij}`.
2. `rademacher_fourth_moment_diag`: exact identity
   `𝔼_ε [X_i^4] = 3 A_{ii}^2 - 2 ∑_k c_{ik}^4`.
3. `rademacher_fourth_moment_offdiag`: exact identity
   `𝔼_ε [X_i^2 X_j^2] = A_{ii} A_{jj} + 2 A_{ij}^2 - 2 ∑_k c_{ik}^2 c_{jk}^2`.
4. `rademacher_charFun_eq_prod_cos`: exact trigonometric characteristic function
   `𝔼_ε [exp(i ∑_k a_k ε_k)] = ∏_k cos(a_k)`.
5. `prod_cos_sub_exp_sq_le`: quantitative conditional CLT error bound
   `|∏_k cos(a_k) - exp(-½ ∑_k a_k^2)| ≤ (max_k a_k^2) * (∑_k a_k^2)` for `|a_k| ≤ 1/2`.
6. `torus_translation_invariance_transfer`: Section 6.3 torus translation-invariance transfer
   lemma on `Λ_L = (ℤ/Lℤ)^d` (`N = L^d`): if `e_x ≥ 0`, `∑_x e_x ≤ 4 K`, `𝔼[e_x] = 𝔼[e_0]`,
   then `N * 𝔼[e_0] = 𝔼[∑_x e_x]`, and convergence in probability of `∑_x e_x → 0` implies
   `N * 𝔼[e_0] → 0`.
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Filter Topology BigOperators Finset
open scoped ENNReal

private lemma signVal_true : signVal true = 1 := rfl

private lemma signVal_false : signVal false = -1 := rfl

private lemma rademacherExpect_zero (f : RademacherSign 0 → ℝ) :
    rademacherExpect f = f default := by
  rw [rademacherExpect, pow_zero, one_mul, Fintype.sum_unique]
  congr 1
  ext x
  exact Fin.elim0 x

private lemma rademacherExpect_succ {n : ℕ} (f : RademacherSign (n + 1) → ℝ) :
    rademacherExpect f =
      (rademacherExpect (fun ε => f (Fin.cons true ε)) +
        rademacherExpect (fun ε => f (Fin.cons false ε))) / 2 := by
  simp only [rademacherExpect]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ, div_eq_mul_inv]
  ring

private lemma rademacherExpect_add {n : ℕ} (f g : RademacherSign n → ℝ) :
    rademacherExpect (fun ε => f ε + g ε) = rademacherExpect f + rademacherExpect g := by
  simp only [rademacherExpect, Finset.sum_add_distrib, mul_add]

private lemma rademacherExpect_const_mul {n : ℕ} (c : ℝ) (f : RademacherSign n → ℝ) :
    rademacherExpect (fun ε => c * f ε) = c * rademacherExpect f := by
  simp only [rademacherExpect, ← Finset.mul_sum]
  ring

private lemma rademacherExpect_const {n : ℕ} (c : ℝ) :
    rademacherExpect (n := n) (fun _ => c) = c := by
  induction n with
  | zero =>
    rw [rademacherExpect_zero]
  | succ n ih =>
    rw [rademacherExpect_succ, ih]
    ring

private lemma rademacherExpect_succ_avg {n : ℕ} (f : RademacherSign (n + 1) → ℝ) :
    rademacherExpect f =
      rademacherExpect (fun ε => (f (Fin.cons true ε) + f (Fin.cons false ε)) / 2) := by
  rw [rademacherExpect_succ, div_eq_inv_mul, ← rademacherExpect_add, ← rademacherExpect_const_mul]
  congr 1
  ext ε
  ring

private lemma sum_signVal_cons_true {n : ℕ} (a : Fin (n + 1) → ℝ) (ε : RademacherSign n) :
    (∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) true ε k) * a k) =
      a 0 + ∑ k : Fin n, signVal (ε k) * a k.succ := by
  rw [Fin.sum_univ_succ, Fin.cons_zero, signVal_true, one_mul]
  congr 1

private lemma sum_signVal_cons_false {n : ℕ} (a : Fin (n + 1) → ℝ) (ε : RademacherSign n) :
    (∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) false ε k) * a k) =
      -a 0 + ∑ k : Fin n, signVal (ε k) * a k.succ := by
  rw [Fin.sum_univ_succ, Fin.cons_zero, signVal_false, neg_one_mul]
  congr 1

/-- Exact second moment under uniform Rademacher signs:
`𝔼_ε [(∑_k a_k ε_k)(∑_k b_k ε_k)] = ∑_k a_k b_k`. -/
theorem rademacher_second_moment {n : ℕ} (a b : Fin n → ℝ) :
    rademacherExpect (fun ε => (∑ k : Fin n, signVal (ε k) * a k) *
      (∑ k : Fin n, signVal (ε k) * b k)) = ∑ k : Fin n, a k * b k := by
  revert a b
  induction n with
  | zero =>
    intro a b
    simp only [rademacherExpect_zero, Fin.sum_univ_zero, mul_zero]
  | succ n ih =>
    intro a b
    rw [rademacherExpect_succ_avg, Fin.sum_univ_succ]
    have hpoint : (fun ε : RademacherSign n =>
        (((∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) true ε k) * a k) *
          (∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) true ε k) * b k)) +
         ((∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) false ε k) * a k) *
          (∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) false ε k) * b k))) / 2) =
        (fun ε : RademacherSign n =>
          a 0 * b 0 +
            (∑ k : Fin n, signVal (ε k) * a k.succ) *
            (∑ k : Fin n, signVal (ε k) * b k.succ)) := by
      ext ε
      simp only [sum_signVal_cons_true, sum_signVal_cons_false]
      ring
    rw [hpoint, rademacherExpect_add, rademacherExpect_const,
      ih (fun k => a k.succ) (fun k => b k.succ)]

private lemma rademacher_fourth_moment_offdiag_aux {n : ℕ} (a b : Fin n → ℝ) :
    rademacherExpect (fun ε => (∑ k : Fin n, signVal (ε k) * a k) ^ 2 *
      (∑ k : Fin n, signVal (ε k) * b k) ^ 2) =
      (∑ k : Fin n, a k ^ 2) * (∑ k : Fin n, b k ^ 2) +
      2 * (∑ k : Fin n, a k * b k) ^ 2 -
      2 * ∑ k : Fin n, a k ^ 2 * b k ^ 2 := by
  revert a b
  induction n with
  | zero =>
    intro a b
    rw [rademacherExpect_zero]
    simp only [Fin.sum_univ_zero]
    ring
  | succ n ih =>
    intro a b
    rw [rademacherExpect_succ_avg]
    let a' : Fin n → ℝ := fun k => a k.succ
    let b' : Fin n → ℝ := fun k => b k.succ
    have hpoint : (fun ε : RademacherSign n =>
        (((∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) true ε k) * a k) ^ 2 *
          (∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) true ε k) * b k) ^ 2) +
         ((∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) false ε k) * a k) ^ 2 *
          (∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) false ε k) * b k) ^ 2)) / 2) =
        (fun ε : RademacherSign n =>
          a 0 ^ 2 * b 0 ^ 2 +
          (a 0 ^ 2 * ((∑ k : Fin n, signVal (ε k) * b' k) *
            (∑ k : Fin n, signVal (ε k) * b' k)) +
          (b 0 ^ 2 * ((∑ k : Fin n, signVal (ε k) * a' k) *
            (∑ k : Fin n, signVal (ε k) * a' k)) +
          ((4 * a 0 * b 0) * ((∑ k : Fin n, signVal (ε k) * a' k) *
            (∑ k : Fin n, signVal (ε k) * b' k)) +
          ((∑ k : Fin n, signVal (ε k) * a' k) ^ 2 *
            (∑ k : Fin n, signVal (ε k) * b' k) ^ 2))))) := by
      ext ε
      simp only [sum_signVal_cons_true, sum_signVal_cons_false]
      dsimp only [a', b']
      ring
    rw [hpoint, rademacherExpect_add, rademacherExpect_const,
      rademacherExpect_add, rademacherExpect_const_mul, rademacher_second_moment b' b',
      rademacherExpect_add, rademacherExpect_const_mul, rademacher_second_moment a' a',
      rademacherExpect_add, rademacherExpect_const_mul, rademacher_second_moment a' b',
      ih a' b']
    rw [Fin.sum_univ_succ (fun k => a k ^ 2),
      Fin.sum_univ_succ (fun k => b k ^ 2),
      Fin.sum_univ_succ (fun k => a k * b k),
      Fin.sum_univ_succ (fun k => a k ^ 2 * b k ^ 2)]
    dsimp only [a', b']
    have hsq_a : (∑ k : Fin n, a k.succ * a k.succ) = ∑ k : Fin n, a k.succ ^ 2 :=
      Finset.sum_congr rfl (fun k _ => by ring)
    have hsq_b : (∑ k : Fin n, b k.succ * b k.succ) = ∑ k : Fin n, b k.succ ^ 2 :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsq_a, hsq_b]
    ring

/-- Exact diagonal fourth-moment identity under uniform Rademacher signs (Section 6.2):
`𝔼_ε [(∑_k a_k ε_k)^4] = 3 (∑_k a_k^2)^2 - 2 ∑_k a_k^4`. -/
theorem rademacher_fourth_moment_diag {n : ℕ} (a : Fin n → ℝ) :
    rademacherExpect (fun ε => (∑ k : Fin n, signVal (ε k) * a k) ^ 4) =
      3 * (∑ k : Fin n, a k ^ 2) ^ 2 - 2 * ∑ k : Fin n, a k ^ 4 := by
  have h := rademacher_fourth_moment_offdiag_aux a a
  have h1 : (fun ε : RademacherSign n => (∑ k : Fin n, signVal (ε k) * a k) ^ 4) =
      (fun ε : RademacherSign n =>
        (∑ k : Fin n, signVal (ε k) * a k) ^ 2 *
        (∑ k : Fin n, signVal (ε k) * a k) ^ 2) := by
    ext ε
    ring
  have h2 : (∑ k : Fin n, a k * a k) = ∑ k : Fin n, a k ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by ring)
  have h3 : (∑ k : Fin n, a k ^ 2 * a k ^ 2) = ∑ k : Fin n, a k ^ 4 :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [h1, h, h2, h3]
  ring

/-- Exact off-diagonal fourth-moment identity under uniform Rademacher signs (Section 6.2):
`𝔼_ε [(∑_k a_k ε_k)^2 (∑_k b_k ε_k)^2] = (∑ a_k^2)(∑ b_k^2) + 2(∑ a_k b_k)^2 - 2 ∑ a_k^2 b_k^2`. -/
theorem rademacher_fourth_moment_offdiag {n : ℕ} (a b : Fin n → ℝ) :
    rademacherExpect (fun ε => (∑ k : Fin n, signVal (ε k) * a k) ^ 2 *
      (∑ k : Fin n, signVal (ε k) * b k) ^ 2) =
      (∑ k : Fin n, a k ^ 2) * (∑ k : Fin n, b k ^ 2) +
      2 * (∑ k : Fin n, a k * b k) ^ 2 -
      2 * ∑ k : Fin n, a k ^ 2 * b k ^ 2 :=
  rademacher_fourth_moment_offdiag_aux a b

private lemma rademacherExpectC_zero (f : RademacherSign 0 → ℂ) :
    rademacherExpectC f = f default := by
  rw [rademacherExpectC, pow_zero, one_mul, Fintype.sum_unique]
  congr 1
  ext x
  exact Fin.elim0 x

private lemma rademacherExpectC_succ {n : ℕ} (f : RademacherSign (n + 1) → ℂ) :
    rademacherExpectC f =
      (rademacherExpectC (fun ε => f (Fin.cons true ε)) +
        rademacherExpectC (fun ε => f (Fin.cons false ε))) / 2 := by
  simp only [rademacherExpectC]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ,
    Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv]
  dsimp only
  ring

private lemma rademacherExpectC_const_mul {n : ℕ} (c : ℂ) (f : RademacherSign n → ℂ) :
    rademacherExpectC (fun ε => c * f ε) = c * rademacherExpectC f := by
  simp only [rademacherExpectC, ← Finset.mul_sum]
  ring

/-- Exact characteristic function of a Rademacher linear combination (Section 6.2):
`𝔼_ε [exp(i ∑_k a_k ε_k)] = ∏_k cos(a_k)`. -/
theorem rademacher_charFun_eq_prod_cos {n : ℕ} (a : Fin n → ℝ) :
    rademacherExpectC (fun ε =>
      Complex.exp (Complex.I * ((∑ k : Fin n, signVal (ε k) * a k : ℝ) : ℂ))) =
      ∏ k : Fin n, ((Real.cos (a k) : ℝ) : ℂ) := by
  revert a
  induction n with
  | zero =>
    intro a
    rw [rademacherExpectC_zero, Fin.sum_univ_zero, Fin.prod_univ_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  | succ n ih =>
    intro a
    rw [rademacherExpectC_succ, Fin.prod_univ_succ]
    have htrue : (fun ε : RademacherSign n =>
        Complex.exp (Complex.I *
          ((∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) true ε k) * a k : ℝ) : ℂ))) =
        (fun ε : RademacherSign n =>
          Complex.exp ((a 0 : ℂ) * Complex.I) *
            Complex.exp (Complex.I *
              ((∑ k : Fin n, signVal (ε k) * a k.succ : ℝ) : ℂ))) := by
      ext ε
      rw [sum_signVal_cons_true, Complex.ofReal_add, mul_add, Complex.exp_add,
        mul_comm Complex.I (a 0 : ℂ)]
    have hfalse : (fun ε : RademacherSign n =>
        Complex.exp (Complex.I *
          ((∑ k : Fin (n + 1), signVal (Fin.cons (α := fun _ => Bool) false ε k) * a k : ℝ) : ℂ))) =
        (fun ε : RademacherSign n =>
          Complex.exp (-(a 0 : ℂ) * Complex.I) *
            Complex.exp (Complex.I *
              ((∑ k : Fin n, signVal (ε k) * a k.succ : ℝ) : ℂ))) := by
      ext ε
      rw [sum_signVal_cons_false, Complex.ofReal_add, Complex.ofReal_neg, mul_add, Complex.exp_add,
        show Complex.I * -(a 0 : ℂ) = -(a 0 : ℂ) * Complex.I by ring]
    rw [htrue, hfalse, rademacherExpectC_const_mul, rademacherExpectC_const_mul,
      ih (fun k => a k.succ), Complex.ofReal_cos (a 0), Complex.cos]
    simp only [div_eq_mul_inv]
    ring

private lemma prod_fin_nonneg {n : ℕ} (u : Fin n → ℝ) (hu0 : ∀ k, 0 ≤ u k) :
    0 ≤ ∏ k : Fin n, u k := by
  revert u
  induction n with
  | zero =>
    intro u _
    rw [Fin.prod_univ_zero]
    exact zero_le_one
  | succ n ih =>
    intro u hu0
    rw [Fin.prod_univ_succ]
    exact mul_nonneg (hu0 0) (ih (fun k => u k.succ) (fun k => hu0 k.succ))

private lemma prod_fin_le_one {n : ℕ} (u : Fin n → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k ≤ 1) :
    (∏ k : Fin n, u k) ≤ 1 := by
  revert u
  induction n with
  | zero =>
    intro u _ _
    rw [Fin.prod_univ_zero]
  | succ n ih =>
    intro u hu0 hu1
    rw [Fin.prod_univ_succ]
    have hP0 : 0 ≤ ∏ k : Fin n, u k.succ :=
      prod_fin_nonneg (fun k => u k.succ) (fun k => hu0 k.succ)
    have hP1 : (∏ k : Fin n, u k.succ) ≤ 1 :=
      ih (fun k => u k.succ) (fun k => hu0 k.succ) (fun k => hu1 k.succ)
    have hmul : u 0 * (∏ k : Fin n, u k.succ) ≤ 1 * (∏ k : Fin n, u k.succ) :=
      mul_le_mul_of_nonneg_right (hu1 0) hP0
    linarith

private lemma abs_prod_sub_prod_le {n : ℕ} (u v : Fin n → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k ≤ 1)
    (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    |(∏ k : Fin n, u k) - (∏ k : Fin n, v k)| ≤ ∑ k : Fin n, |u k - v k| := by
  revert u v
  induction n with
  | zero =>
    intro u v _ _ _ _
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, Fin.sum_univ_zero, sub_self, abs_zero]
  | succ n ih =>
    intro u v hu0 hu1 hv0 hv1
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hP0 : 0 ≤ ∏ k : Fin n, u k.succ :=
      prod_fin_nonneg (fun k => u k.succ) (fun k => hu0 k.succ)
    have hP1 : (∏ k : Fin n, u k.succ) ≤ 1 :=
      prod_fin_le_one (fun k => u k.succ) (fun k => hu0 k.succ) (fun k => hu1 k.succ)
    have hv0_0 : 0 ≤ v 0 := hv0 0
    have hv1_0 : v 0 ≤ 1 := hv1 0
    have hsplit : u 0 * (∏ k : Fin n, u k.succ) - v 0 * (∏ k : Fin n, v k.succ) =
        (u 0 - v 0) * (∏ k : Fin n, u k.succ) +
        v 0 * ((∏ k : Fin n, u k.succ) - (∏ k : Fin n, v k.succ)) := by ring
    rw [hsplit]
    have htri : |(u 0 - v 0) * (∏ k : Fin n, u k.succ) +
          v 0 * ((∏ k : Fin n, u k.succ) - (∏ k : Fin n, v k.succ))| ≤
        |(u 0 - v 0) * (∏ k : Fin n, u k.succ)| +
          |v 0 * ((∏ k : Fin n, u k.succ) - (∏ k : Fin n, v k.succ))| :=
      abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg hv0_0] at htri
    have h1 : |u 0 - v 0| * (∏ k : Fin n, u k.succ) ≤ |u 0 - v 0| * 1 :=
      mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
    have hih : |(∏ k : Fin n, u k.succ) - (∏ k : Fin n, v k.succ)| ≤
        ∑ k : Fin n, |u k.succ - v k.succ| :=
      ih (fun k => u k.succ) (fun k => v k.succ)
        (fun k => hu0 k.succ) (fun k => hu1 k.succ)
        (fun k => hv0 k.succ) (fun k => hv1 k.succ)
    have h2 : v 0 * |(∏ k : Fin n, u k.succ) - (∏ k : Fin n, v k.succ)| ≤
        1 * (∑ k : Fin n, |u k.succ - v k.succ|) :=
      mul_le_mul hv1_0 hih (abs_nonneg _) zero_le_one
    linarith

private lemma abs_cos_sub_exp_neg_sq_div_two_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 := by
  have hx1 : |x| ≤ 1 := by linarith
  have hcos : |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 * (5 / 96) := Real.cos_bound hx1
  have habs4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [habs4] at hcos
  have hx_bounds : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := abs_le.mp hx
  have hx2_le : x ^ 2 ≤ 1 / 4 := by
    have hdiff : 0 ≤ (1 / 2 - x) * (1 / 2 + x) :=
      mul_nonneg (by linarith [hx_bounds.2]) (by linarith [hx_bounds.1])
    linarith [show (1 / 2 - x) * (1 / 2 + x) = 1 / 4 - x ^ 2 by ring]
  have hx2_nonneg : 0 ≤ x ^ 2 / 2 := div_nonneg (sq_nonneg x) (by norm_num)
  have harg : |-(x ^ 2 / 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg hx2_nonneg]
    linarith
  have hexp : |(1 - x ^ 2 / 2) - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 / 4 := by
    have h0 := Real.abs_exp_sub_one_sub_id_le harg
    rw [show Real.exp (-(x ^ 2 / 2)) - 1 - -(x ^ 2 / 2) =
        Real.exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2) by ring,
      abs_sub_comm] at h0
    linarith [show (-(x ^ 2 / 2)) ^ 2 = x ^ 4 / 4 by ring]
  have htri : |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤
      |Real.cos x - (1 - x ^ 2 / 2)| + |(1 - x ^ 2 / 2) - Real.exp (-(x ^ 2 / 2))| :=
    abs_sub_le _ _ _
  have hx4_nonneg : 0 ≤ x ^ 4 := by
    have hsq2 : 0 ≤ (x ^ 2) ^ 2 := sq_nonneg (x ^ 2)
    linarith [show x ^ 4 = (x ^ 2) ^ 2 by ring]
  linarith

/-- Quantitative conditional CLT comparison between `∏_k cos(a_k)` and `exp(-½ ∑_k a_k^2)`
(Section 6.2): if `|a_k| ≤ 1/2` for all `k` and `M = max_k |a_k|` (or `∀ k, |a_k| ≤ M`), then
`|∏_k cos(a_k) - exp(-½ ∑_k a_k^2)| ≤ M^2 * (∑_k a_k^2)`. -/
theorem prod_cos_sub_exp_sq_le {n : ℕ} (a : Fin n → ℝ) (M : ℝ)
    (hM_nonneg : 0 ≤ M) (hM_le : M ≤ 1 / 2) (ha : ∀ k : Fin n, |a k| ≤ M) :
    |(∏ k : Fin n, Real.cos (a k)) - Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, a k ^ 2)| ≤
      M ^ 2 * ∑ k : Fin n, a k ^ 2 := by
  have hexp_eq : Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, a k ^ 2) =
      ∏ k : Fin n, Real.exp (-(a k ^ 2 / 2)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hexp_eq]
  have hu0 : ∀ k : Fin n, 0 ≤ Real.cos (a k) := fun k => by
    have hk1 : |a k| ≤ 1 := by linarith [ha k, hM_le]
    exact (Real.cos_pos_of_le_one hk1).le
  have hu1 : ∀ k : Fin n, Real.cos (a k) ≤ 1 := fun k => Real.cos_le_one (a k)
  have hv0 : ∀ k : Fin n, 0 ≤ Real.exp (-(a k ^ 2 / 2)) := fun k => (Real.exp_pos _).le
  have hv1 : ∀ k : Fin n, Real.exp (-(a k ^ 2 / 2)) ≤ 1 := fun k => by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ a k ^ 2 / 2 := div_nonneg (sq_nonneg (a k)) (by norm_num)
    linarith
  have hprod := abs_prod_sub_prod_le
    (fun k => Real.cos (a k)) (fun k => Real.exp (-(a k ^ 2 / 2)))
    hu0 hu1 hv0 hv1
  have hsum1 : (∑ k : Fin n, |Real.cos (a k) - Real.exp (-(a k ^ 2 / 2))|) ≤
      ∑ k : Fin n, a k ^ 4 := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact abs_cos_sub_exp_neg_sq_div_two_le ((ha k).trans hM_le)
  have hsum2 : (∑ k : Fin n, a k ^ 4) ≤ M ^ 2 * ∑ k : Fin n, a k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hak_abs : -M ≤ a k ∧ a k ≤ M := abs_le.mp (ha k)
    have hak2 : a k ^ 2 ≤ M ^ 2 := by
      have hdiff : 0 ≤ (M - a k) * (M + a k) :=
        mul_nonneg (by linarith [hM_nonneg, hak_abs.2]) (by linarith [hM_nonneg, hak_abs.1])
      linarith [show (M - a k) * (M + a k) = M ^ 2 - a k ^ 2 by ring]
    have hmul : a k ^ 2 * a k ^ 2 ≤ M ^ 2 * a k ^ 2 :=
      mul_le_mul_of_nonneg_right hak2 (sq_nonneg (a k))
    linarith [show a k ^ 4 = a k ^ 2 * a k ^ 2 by ring]
  exact (hprod.trans hsum1).trans hsum2

/-- Torus translation-invariance transfer identity (Section 6.3):
on `Λ_L = (ℤ/Lℤ)^d` (`N = L^d`), if `e : Torus L d → Ω → ℝ` has integrable nonnegative
coordinates whose expectations are independent of the site `x`, then
`L^d * ∫ e x_0 dP = ∫ (∑_x e x) dP`. -/
theorem torus_translation_invariance_expect {L d : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : Torus L d → Ω → ℝ)
    (hint : ∀ x : Torus L d, Integrable (e x) P)
    (hinv : ∀ x y : Torus L d, (∫ ω, e x ω ∂P) = ∫ ω, e y ω ∂P)
    (x₀ : Torus L d) :
    ((L ^ d : ℕ) : ℝ) * (∫ ω, e x₀ ω ∂P) = ∫ ω, (∑ x : Torus L d, e x ω) ∂P := by
  rw [integral_finsetSum Finset.univ (fun x _ => hint x)]
  have hsum : (∑ x : Torus L d, ∫ ω, e x ω ∂P) =
      ∑ _x : Torus L d, ∫ ω, e x₀ ω ∂P :=
    Finset.sum_congr rfl (fun x _ => hinv x x₀)
  have hcard : Fintype.card (Torus L d) = L ^ d := by
    change Fintype.card (Fin d → ZMod L) = L ^ d
    rw [Fintype.card_pi_const, ZMod.card]
  rw [hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

/-- Torus translation-invariance transfer limit (Section 6.3):
if a sequence of site-indexed nonnegative errors `e_m(x, ω)` on `Λ_{L_m}` satisfies
`∑_x e_m(x, ω) ≤ B` everywhere, translation invariance of expectations `𝔼[e_m(x)] = 𝔼[e_m(0)]`,
and `∑_x e_m(x) → 0` in probability as `m → ∞`, then `L_m^d * 𝔼[e_m(0)] → 0`. -/
theorem torus_translation_invariance_transfer {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] (P : ∀ m, Measure (Ω m))
    [∀ m, IsProbabilityMeasure (P m)]
    (L : ℕ → ℕ) [∀ m, NeZero (L m)] (d : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (e : ∀ m, Torus (L m) d → Ω m → ℝ)
    (he_nonneg : ∀ m x ω, 0 ≤ e m x ω)
    (he_meas : ∀ m x, Measurable (e m x))
    (hsum_le : ∀ m ω, (∑ x : Torus (L m) d, e m x ω) ≤ B)
    (hinv : ∀ m (x y : Torus (L m) d), (∫ ω, e m x ω ∂(P m)) = ∫ ω, e m y ω ∂(P m))
    (hprob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun m : ℕ => ((P m) {ω | δ < ∑ x : Torus (L m) d, e m x ω}).toReal)
        atTop (nhds 0)) :
    Tendsto (fun m : ℕ => (((L m) ^ d : ℕ) : ℝ) * (∫ ω, e m 0 ω ∂(P m)))
      atTop (nhds 0) := by
  have hint : ∀ m (x : Torus (L m) d), Integrable (e m x) (P m) := fun m x =>
    Integrable.of_mem_Icc 0 B (he_meas m x).aemeasurable
      (Filter.Eventually.of_forall fun (ω : Ω m) =>
        ⟨he_nonneg m x ω,
          (Finset.single_le_sum (fun y _ => he_nonneg m y ω) (Finset.mem_univ x)).trans
            (hsum_le m ω)⟩)
  have hS_int : ∀ m, Integrable (fun ω => ∑ x : Torus (L m) d, e m x ω) (P m) := fun m =>
    integrable_finsetSum Finset.univ (fun x _ => hint m x)
  have hS_meas : ∀ m, Measurable (fun ω => ∑ x : Torus (L m) d, e m x ω) := fun m =>
    Finset.measurable_sum Finset.univ (fun x _ => he_meas m x)
  have hEq : ∀ m,
      (((L m) ^ d : ℕ) : ℝ) * (∫ ω, e m 0 ω ∂(P m)) =
        ∫ ω, (∑ x : Torus (L m) d, e m x ω) ∂(P m) := fun m =>
    torus_translation_invariance_expect (P m) (e m) (hint m) (hinv m) 0
  have hNonneg : ∀ m, 0 ≤ (((L m) ^ d : ℕ) : ℝ) * (∫ ω, e m 0 ω ∂(P m)) := fun m => by
    rw [hEq m]
    exact integral_nonneg (fun ω => Finset.sum_nonneg (fun x _ => he_nonneg m x ω))
  have hUpper : ∀ (δ : ℝ), 0 < δ → ∀ m,
      (((L m) ^ d : ℕ) : ℝ) * (∫ ω, e m 0 ω ∂(P m)) ≤
        δ + B * ((P m) {ω | δ < ∑ x : Torus (L m) d, e m x ω}).toReal := by
    intro δ hδ m
    rw [hEq m]
    let A : Set (Ω m) := {ω | δ < ∑ x : Torus (L m) d, e m x ω}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (hS_meas m)
    have hInd_int : Integrable (A.indicator (fun _ => B)) (P m) :=
      (integrable_const B).indicator hA_meas
    have hDom_int : Integrable (fun ω => δ + A.indicator (fun _ => B) ω) (P m) :=
      (integrable_const δ).add hInd_int
    have hPoint : (fun ω => ∑ x : Torus (L m) d, e m x ω) ≤
        (fun ω => δ + A.indicator (fun _ => B) ω) := by
      intro ω
      dsimp only
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω]
        linarith [hsum_le m ω, hδ]
      · simp only [Set.indicator_of_notMem hω, add_zero]
        have hnot : ¬ (δ < ∑ x : Torus (L m) d, e m x ω) := hω
        exact le_of_not_gt hnot
    have hMono : (∫ ω, (∑ x : Torus (L m) d, e m x ω) ∂(P m)) ≤
        ∫ ω, (δ + A.indicator (fun _ => B) ω) ∂(P m) :=
      integral_mono (hS_int m) hDom_int hPoint
    rw [integral_add (integrable_const δ) hInd_int,
      integral_const δ, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      integral_indicator_const B hA_meas, measureReal_def, smul_eq_mul,
      mul_comm (((P m) A).toReal) B] at hMono
    exact hMono
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hη : 0 < ε / (2 * (B + 1)) := div_pos hε (by linarith [hB])
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hprob (ε / 2) hδ) (ε / (2 * (B + 1))) hη
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg m)]
  have hp0 : 0 ≤ ((P m) {ω | ε / 2 < ∑ x : Torus (L m) d, e m x ω}).toReal :=
    ENNReal.toReal_nonneg
  have hp1 : ((P m) {ω | ε / 2 < ∑ x : Torus (L m) d, e m x ω}).toReal <
      ε / (2 * (B + 1)) := by
    have hd := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hp0] at hd
  have hmul : (B + 1) * ((P m) {ω | ε / 2 < ∑ x : Torus (L m) d, e m x ω}).toReal <
      (B + 1) * (ε / (2 * (B + 1))) :=
    mul_lt_mul_of_pos_left hp1 (by linarith [hB])
  have heq : (B + 1) * (ε / (2 * (B + 1))) = ε / 2 := by
    apply eq_div_of_mul_eq (by norm_num : (2 : ℝ) ≠ 0)
    calc (B + 1) * (ε / (2 * (B + 1))) * 2
        = (ε / (2 * (B + 1))) * (2 * (B + 1)) := by ring
      _ = ε := div_mul_cancel₀ ε (by linarith [hB])
  have hBp : B * ((P m) {ω | ε / 2 < ∑ x : Torus (L m) d, e m x ω}).toReal < ε / 2 := by
    have hle : B * ((P m) {ω | ε / 2 < ∑ x : Torus (L m) d, e m x ω}).toReal ≤
        (B + 1) * ((P m) {ω | ε / 2 < ∑ x : Torus (L m) d, e m x ω}).toReal := by
      nlinarith
    linarith
  linarith [hUpper (ε / 2) hδ m]

end AndersonRandomWaves
