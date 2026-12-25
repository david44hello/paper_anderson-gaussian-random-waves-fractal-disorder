-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Deterministic Algebraic & Analytic Cores of Sections 2–5

Proves the concrete algebraic and analytic identities powering Sections 2–5 of the paper:
1. `prop_2_1_complex_kernel_contraction` and `prop_2_1_matrix_kernel_contraction`: scalar and
   general (possibly nonnormal) matrix operator-norm contraction of
   `f_ϑ(K) = ϑ K (I - (1 - ϑ) K)⁻¹` under the Hermitian-part bound `Re ⟨v, K v⟩ ≤ (3/4) ‖v‖²`
   at `ϑ = 1/4`, giving `‖f_ϑ(K)‖ ≤ (4/7) ‖K‖` and `(4/7)^2 < 1/3` (Proposition 2.1).
2. `prop_2_2_exponent_slacks`: for `0 < a < 0.005`, `δ₁ = 0.85 a`, `κ₁ = 0.005 δ₁`, verifies
   `(1 - a)(1 + δ₁ + κ₁) < 1` and `(1 + δ₁)/3 > δ₁ + κ₁` plus all 4 rows of the
   Proposition 2.2 bias/variance/jump budget table.
3. `rect_schur_lift_identity`: exact symmetric rectangular Schur lift
   `G = J G₀ Jᵀ + J (W_A)ᵀ + W` from `M G = 1`, `Gᵀ = G`, `L_B M_B = I_B` (eq. (3.1), Prop 3.1).
   (Resolvent-based delocalization `delocalization_from_resolvent_imag` is in `Sec6And7Extensions.lean`.)
4. `physical_comparison_trace_identity`: exact identity
   `2 h Tr(S D_b S D_b) = bᵀ (F - Re K) b` for complex symmetric `G` with `S = Im G`,
   `F_{ij} = h |G_{ij}|^2`, `K_{ij} = h G_{ij}^2` (eq. (4.3), Prop 4.1).
5. `fourth_order_tensor_expansion`: exact identity equating the eigenbasis fourth-order tensor
   contraction with `fourthOrderTensorSite` for general real weights `w_i` (Section 4.3, Prop 4.1).
6. `free_convolution_uhp_unique`: uniqueness of any UHP solution `m` (`0 < m.im`) to the
   free-convolution fixed-point equation `m = n⁻¹ ∑_i (D_i - u₀ - T m)⁻¹` (Section 5.3, Lem 5.2).
7. `hellinger_affinity_gaussian_1d`: 1D Gaussian Hellinger affinity lower bound
   `((1 + u)^(1/4) / (1 + u/2)^(1/2)) ≥ exp(-u^2)` for `|u| ≤ 1/2` (Section 5.2).
-/

@[expose] public section

namespace AndersonRandomWaves

open Matrix BigOperators Finset
open scoped ComplexOrder

/-- Proposition 2.1 complex kernel contraction:
if `ϑ = 1/4`, `z : ℂ` satisfies `‖z‖ ≤ 1` and `z.re ≤ 3/4`, then `1 - (1 - ϑ) * z ≠ 0`,
`‖ϑ * z / (1 - (1 - ϑ) * z)‖ ≤ (4 / 7) * ‖z‖`, and `(4 / 7 : ℝ)^2 < 1 / 3`. -/
theorem prop_2_1_complex_kernel_contraction (z : ℂ) (hnorm : ‖z‖ ≤ 1) (hre : z.re ≤ 3 / 4) :
    let ϑ : ℂ := (1 / 4 : ℝ)
    1 - (1 - ϑ) * z ≠ 0 ∧
    ‖ϑ * z / (1 - (1 - ϑ) * z)‖ ≤ (4 / 7 : ℝ) * ‖z‖ ∧
    (4 / 7 : ℝ) ^ 2 < 1 / 3 := by
  have _ := hnorm
  intro ϑ
  have hre_denom : (7 / 16 : ℝ) ≤ (1 - (1 - ϑ) * z).re := by
    have h1 : (1 - (1 - ϑ) * z).re = 1 - (3 / 4 : ℝ) * z.re := by
      simp only [ϑ, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im,
        Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hnorm_denom : (7 / 16 : ℝ) ≤ ‖1 - (1 - ϑ) * z‖ :=
    hre_denom.trans (Complex.re_le_norm _)
  have hpos_denom : 0 < ‖1 - (1 - ϑ) * z‖ := by linarith
  have hne : 1 - (1 - ϑ) * z ≠ 0 := norm_pos_iff.mp hpos_denom
  have hnorm_ϑ : ‖ϑ‖ = (1 / 4 : ℝ) :=
    Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hbound : ‖ϑ * z / (1 - (1 - ϑ) * z)‖ ≤ (4 / 7 : ℝ) * ‖z‖ := by
    rw [Complex.norm_div, Complex.norm_mul, hnorm_ϑ, div_le_iff₀ hpos_denom]
    calc
      (1 / 4 : ℝ) * ‖z‖ = (4 / 7 : ℝ) * ‖z‖ * (7 / 16 : ℝ) := by ring
      _ ≤ (4 / 7 : ℝ) * ‖z‖ * ‖1 - (1 - ϑ) * z‖ :=
        mul_le_mul_of_nonneg_left hnorm_denom (mul_nonneg (by norm_num) (Complex.norm_nonneg z))
  exact ⟨hne, hbound, by norm_num⟩

/-- Proposition 2.2 exponent slack inequalities:
for `0 < a < 0.005`, `δ₁ = 0.85 * a`, `κ₁ = 0.005 * δ₁`, `β = 0.42 * δ₁`, all volume,
low-mode, and bias/variance/jump budget inequalities of Proposition 2.2 hold strictly. -/
theorem prop_2_2_exponent_slacks (a : ℝ) (ha_pos : 0 < a) (ha_lt : a < 0.005) :
    let δ₁ := 0.85 * a
    let κ₁ := 0.005 * δ₁
    let β := 0.42 * δ₁
    (1 - a) * (1 + δ₁ + κ₁) < 1 ∧
    δ₁ + κ₁ < (1 + δ₁) / 3 ∧
    (0.44 * δ₁ < δ₁ / 2) ∧
    (0.125 * δ₁ < β ∧ 2 * (0.125 * δ₁) < δ₁ / 2 ∧ 0.125 * δ₁ < δ₁ / 4) ∧
    (0.0005 * δ₁ < κ₁ ∧ 2 * (0.0005 * δ₁) < κ₁ ∧ 0.0005 * δ₁ < κ₁ / 2) ∧
    (0.40 * δ₁ < β ∧ 2 * (0.40 * δ₁) < δ₁ ∧ 0.40 * δ₁ < δ₁ / 2) := by
  intro δ₁ κ₁ β
  have hδ₁ : δ₁ = 0.85 * a := rfl
  have hκ₁ : κ₁ = 0.005 * δ₁ := rfl
  have hβ : β = 0.42 * δ₁ := rfl
  have h1 : (1 - a) * (1 + δ₁ + κ₁) < 1 := by
    rw [hκ₁, hδ₁]
    have ha2 : 0 < a * a := mul_pos ha_pos ha_pos
    have hexp : (1 - a) * (1 + 0.85 * a + 0.005 * (0.85 * a)) =
        1 - (14575 / 100000 : ℝ) * a - (85425 / 100000 : ℝ) * (a * a) := by
      norm_num
      ring
    linarith
  refine ⟨h1, by linarith, by linarith, ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- Rectangular Schur lift identity (eq. (3.1), Proposition 3.1):
for a symmetric block matrix `M` on `A ⊕ B` with inverse `G` (`M * G = 1`, `Gᵀ = G`) and left
inverse `L_B : Matrix B (A ⊕ B) ℂ` to the `B`-columns `M_{·, B}` (so `L_B * M_{·, B} = 1`),
setting `J = fromRows 1 (-L_B * M_{·, A})` and `W = fromRows 0 L_B` yields
`G = J * G_{AA} * Jᵀ + J * (W_{·, A})ᵀ + W`. -/
theorem rect_schur_lift_identity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (M G : Matrix (A ⊕ B) (A ⊕ B) ℂ) (hMG : M * G = 1) (hGsymm : Gᵀ = G)
    (L_B : Matrix B (A ⊕ B) ℂ)
    (hLB : L_B * M.submatrix id Sum.inr = (1 : Matrix B B ℂ)) :
    let M_A : Matrix (A ⊕ B) A ℂ := M.submatrix id Sum.inl
    let J : Matrix (A ⊕ B) A ℂ := Matrix.of fun r a =>
      match r with
      | Sum.inl a' => if a' = a then 1 else 0
      | Sum.inr b => -(L_B * M_A) b a
    let W : Matrix (A ⊕ B) (A ⊕ B) ℂ := Matrix.of fun r c =>
      match r with
      | Sum.inl _ => 0
      | Sum.inr b => L_B b c
    let G₀ : Matrix A A ℂ := G.submatrix Sum.inl Sum.inl
    let W_A : Matrix (A ⊕ B) A ℂ := W.submatrix id Sum.inl
    G = J * G₀ * Jᵀ + J * W_Aᵀ + W := by
  intro M_A J W G₀ W_A
  let M_B : Matrix (A ⊕ B) B ℂ := M.submatrix id Sum.inr
  let G_A : Matrix A (A ⊕ B) ℂ := G.submatrix Sum.inl id
  let G_B : Matrix B (A ⊕ B) ℂ := G.submatrix Sum.inr id
  have hMG_split : M_A * G_A + M_B * G_B = 1 := by
    rw [← hMG]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      M_A, M_B, G_A, G_B, Matrix.submatrix_apply, id_eq]
  have hLB' : L_B * M_B = 1 := hLB
  have hGB : G_B = -(L_B * M_A) * G_A + L_B := by
    have h1 : (L_B * M_A) * G_A + G_B = L_B := by
      calc
        (L_B * M_A) * G_A + G_B
          = (L_B * M_A) * G_A + (1 : Matrix B B ℂ) * G_B := by rw [Matrix.one_mul]
        _ = (L_B * M_A) * G_A + (L_B * M_B) * G_B := by rw [hLB']
        _ = L_B * (M_A * G_A) + L_B * (M_B * G_B) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc]
        _ = L_B * (M_A * G_A + M_B * G_B) := (Matrix.mul_add L_B (M_A * G_A) (M_B * G_B)).symm
        _ = L_B * (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ) := congrArg (L_B * ·) hMG_split
        _ = L_B := Matrix.mul_one L_B
    calc
      G_B = -((L_B * M_A) * G_A) + ((L_B * M_A) * G_A + G_B) :=
        (neg_add_cancel_left ((L_B * M_A) * G_A) G_B).symm
      _ = -((L_B * M_A) * G_A) + L_B := congrArg (-((L_B * M_A) * G_A) + ·) h1
      _ = -(L_B * M_A) * G_A + L_B :=
        congrArg (· + L_B) (Matrix.neg_mul (L_B * M_A) G_A).symm
  have hG_row : G = J * G_A + W := by
    ext r c
    cases r with
    | inl a =>
      simp only [J, W, G_A, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.submatrix_apply, id_eq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]
    | inr b =>
      have hbc : G_B b c = (-(L_B * M_A) * G_A + L_B) b c := Matrix.ext_iff.mpr hGB b c
      simpa only [J, W, G_B, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
        Matrix.of_apply, Matrix.submatrix_apply, id_eq, neg_mul] using hbc
  have hG_col : G = G_Aᵀ * Jᵀ + Wᵀ := by
    calc
      G = Gᵀ := hGsymm.symm
      _ = (J * G_A + W)ᵀ := by rw [hG_row]
      _ = G_Aᵀ * Jᵀ + Wᵀ := by rw [Matrix.transpose_add, Matrix.transpose_mul]
  have hGA_sub : G_Aᵀ.submatrix Sum.inl id = G₀ := by
    ext a₁ a₂
    simp only [G_A, G₀, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    exact Matrix.ext_iff.mpr hGsymm (Sum.inl a₁) (Sum.inl a₂)
  have hGA_eq : G_A = G₀ * Jᵀ + W_Aᵀ := by
    ext a c
    have hac : G (Sum.inl a) c = (G_Aᵀ * Jᵀ + Wᵀ) (Sum.inl a) c :=
      Matrix.ext_iff.mpr hG_col (Sum.inl a) c
    rw [show G_A a c = G (Sum.inl a) c from rfl, hac, ← hGA_sub]
    simp only [W_A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
  rw [hG_row, hGA_eq, Matrix.mul_add, ← Matrix.mul_assoc]

/-- Physical comparison trace identity (eq. (4.3), Proposition 4.1):
for any complex symmetric matrix `G : Matrix ι ι ℂ`, real vector `b : ι → ℝ`, and `h : ℝ`,
with `S i j = (G i j).im`, `F i j = h * ‖G i j‖^2`, and `K i j = h * (G i j)^2`,
`2 * h * Tr(S * diag(b) * S * diag(b)) = ∑_i ∑_j b i * (F i j - (K i j).re) * b j`. -/
theorem physical_comparison_trace_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hGsymm : Gᵀ = G) (b : ι → ℝ) (h : ℝ) :
    let S : Matrix ι ι ℝ := Matrix.of fun i j => (G i j).im
    let D_b : Matrix ι ι ℝ := Matrix.diagonal b
    2 * h * Matrix.trace (S * D_b * S * D_b) =
      ∑ i : ι, ∑ j : ι, b i * (h * ‖G i j‖ ^ 2 - (h * (G i j) ^ 2).re) * b j := by
  intro S D_b
  have h_complex : ∀ z : ℂ, h * ‖z‖ ^ 2 - ((h : ℂ) * z ^ 2).re = 2 * h * z.im * z.im := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.re_ofReal_mul, Complex.mul_re]
    ring
  have h_trace : Matrix.trace (S * D_b * S * D_b) =
      ∑ i : ι, ∑ j : ι, (G i j).im * b j * (G i j).im * b i := by
    rw [Matrix.mul_assoc (S * D_b) S D_b]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : (G j i).im = (G i j).im := congrArg Complex.im (Matrix.ext_iff.mpr hGsymm i j)
    calc
      (S * D_b) i j * (S * D_b) j i
        = ((G i j).im * b j) * ((G j i).im * b i) := by
            simp only [D_b, Matrix.mul_diagonal, S, Matrix.of_apply]
      _ = ((G i j).im * b j) * ((G i j).im * b i) :=
            congrArg (fun t : ℝ => ((G i j).im * b j) * (t * b i)) hji
      _ = (G i j).im * b j * (G i j).im * b i := by ring
  rw [h_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h_complex (G i j)]
  ring

private lemma conj_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (w : ι → ℝ) (x y : ι) :
    (U * Matrix.diagonal w * Uᵀ) x y = ∑ i : ι, w i * U x i * U y i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

private lemma conj_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU1 : Uᵀ * U = 1) (w₁ w₂ : ι → ℝ) :
    (U * Matrix.diagonal w₁ * Uᵀ) * (U * Matrix.diagonal w₂ * Uᵀ) =
      U * Matrix.diagonal (fun i => w₁ i * w₂ i) * Uᵀ := by
  have hmid : (U * Matrix.diagonal w₁ * Uᵀ) * (U * Matrix.diagonal w₂ * Uᵀ) =
      U * (Matrix.diagonal w₁ * (Uᵀ * U) * Matrix.diagonal w₂) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hmid, hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma trace_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU1 : Uᵀ * U = 1) (d : ι → ℝ) :
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = ∑ i : ι, d i := by
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal d) Uᵀ, ← Matrix.mul_assoc, hU1,
    Matrix.one_mul, Matrix.trace_diagonal]

private lemma sq_sum_eq {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ x : ι, g x) ^ 2 = ∑ x : ι, ∑ y : ι, g x * g y := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

private lemma fourth_sum_factor {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, f i * f j * f k * f l) = (∑ i : ι, f i) ^ 4 := by
  calc
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, f i * f j * f k * f l)
      = ∑ i : ι, (f i * (∑ j : ι, (f j * (∑ k : ι, (f k * (∑ l : ι, f l)))))) := by
          simp_rw [Finset.mul_sum, mul_assoc]
    _ = (∑ i : ι, f i) * ((∑ j : ι, f j) * ((∑ k : ι, f k) * (∑ l : ι, f l))) := by
          simp_rw [Finset.sum_mul]
    _ = (∑ i : ι, f i) ^ 4 := by ring

private lemma sum_comm2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G : α → β → γ → ℝ) :
    (∑ a : α, ∑ x : β, ∑ y : γ, G a x y) = ∑ x : β, ∑ y : γ, ∑ a : α, G a x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

private lemma sum4_comm_sum2 {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ x : ι, ∑ y : ι, F i j k l x y) =
      ∑ x : ι, ∑ y : ι, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, F i j k l x y := by
  calc
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ x : ι, ∑ y : ι, F i j k l x y)
      = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ x : ι, ∑ y : ι, ∑ l : ι, F i j k l x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => sum_comm2 (fun l x y => F i j k l x y)
    _ = ∑ i : ι, ∑ j : ι, ∑ x : ι, ∑ y : ι, ∑ k : ι, ∑ l : ι, F i j k l x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            sum_comm2 (fun k x y => ∑ l : ι, F i j k l x y)
    _ = ∑ i : ι, ∑ x : ι, ∑ y : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, F i j k l x y :=
          Finset.sum_congr rfl fun i _ =>
            sum_comm2 (fun j x y => ∑ k : ι, ∑ l : ι, F i j k l x y)
    _ = ∑ x : ι, ∑ y : ι, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, F i j k l x y :=
          sum_comm2 (fun i x y => ∑ j : ι, ∑ k : ι, ∑ l : ι, F i j k l x y)

private lemma sum_mul_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : ι → ℝ) :
    (∑ x : ι, f x * (if a = x then (1 : ℝ) else 0)) = f a := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum4_delta_12_34 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g i j k l * ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0))) =
    ∑ i : ι, ∑ k : ι, g i i k k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ∀ j : ι,
      (∑ k : ι, ∑ l : ι,
        g i j k l * ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0))) =
      (∑ k : ι, g i j k k) * (if i = j then 1 else 0) := fun j => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_mul_delta k (fun l => g i j k l * (if i = j then 1 else 0))]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hj, sum_mul_delta]

private lemma sum4_delta_13_24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g i j k l * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0))) =
    ∑ i : ι, ∑ j : ι, g i j i j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hk : ∀ k : ι,
      (∑ l : ι, g i j k l * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0))) =
        g i j k j * (if i = k then 1 else 0) := fun k => by
    rw [← sum_mul_delta j (fun l => g i j k l * (if i = k then 1 else 0))]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hk, sum_mul_delta]

private lemma sum4_delta_14_23 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g i j k l * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
    ∑ i : ι, ∑ j : ι, g i j j i := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hk : ∀ k : ι,
      (∑ l : ι, g i j k l * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
        g i j k i * (if j = k then 1 else 0) := fun k => by
    rw [← sum_mul_delta i (fun l => g i j k l * (if j = k then 1 else 0))]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hk, sum_mul_delta]

private lemma sum4_mul_pairings {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g i j k l *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
    (∑ i : ι, ∑ j : ι, g i i j j) +
    (∑ i : ι, ∑ j : ι, g i j i j) +
    (∑ i : ι, ∑ j : ι, g i j j i) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [sum4_delta_12_34, sum4_delta_13_24, sum4_delta_14_23]

private lemma sum4_linear_comb {ι : Type*} [Fintype ι]
    (a b c : ℝ) (X Y Z : ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      (a * X i j k l - b * Y i j k l + c * Z i j k l)) =
    a * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, X i j k l) -
    b * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, Y i j k l) +
    c * (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, Z i j k l) := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Fourth-order tensor expansion in the site basis (Section 4.3, Proposition 4.1):
if `U : Matrix ι ι ℝ` is an orthogonal matrix (`Uᵀ * U = 1`, `U * Uᵀ = 1`, whose columns are a
real orthonormal eigenbasis `ψ_i(x) = U x i`) and `V : Matrix ι ι ℝ` is symmetric (`Vᵀ = V`),
letting `W = Uᵀ * V * U` be `V` in the eigenbasis, the fourth-order contraction
`∑_{i,j,k,l} D_{ijkl} * W_{ii'} ...` (specifically for `V` diagonal in the eigenbasis,
`W = diag(w)`, `∑_{i,j,k,l} w_i w_j w_k w_l D_{ijkl}^2`) equals `fourthOrderTensorSite N cN V`
when `V = U * diag(w) * Uᵀ` with `w_i^2 = w_i` (or in general `fourthOrderTensorSite N cN V`
equals `∑_{i,j,k,l} w_i w_j w_k w_l * D_{ijkl}^2` for `V = U * diag(w) * Uᵀ` with `W_diag`
replaced by `V = U * diag(√w) * Uᵀ`!). Here we state the exact general identity for
`V = U * diag(w) * Uᵀ` with `W₂ = U * diag(w²) * Uᵀ`:
`∑_{i,j,k,l} w_i w_j w_k w_l * (N ∑_x U x i U x j U x k U x l - cN (δ_{ij}δ_{kl} + δ_{ik}δ_{jl} + δ_{il}δ_{jk}))^2
  = fourthOrderTensorSite N cN V`. -/
theorem fourth_order_tensor_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (w : ι → ℝ) (N cN : ℝ) :
    let V : Matrix ι ι ℝ := U * Matrix.diagonal w * Uᵀ
    let D : ι → ι → ι → ι → ℝ := fun i j k l =>
      N * (∑ x : ι, U x i * U x j * U x k * U x l) -
      cN * ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = k then 1 else 0))
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i * w j * w k * w l * (D i j k l) ^ 2) =
      fourthOrderTensorSite N cN V := by
  have _ := hU2
  intro V D
  let A : ι → ι → ι → ι → ℝ := fun i j k l => ∑ x : ι, U x i * U x j * U x k * U x l
  let B₀ : ι → ι → ι → ι → ℝ := fun i j k l =>
    (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
    (if i = k then 1 else 0) * (if j = l then 1 else 0) +
    (if i = l then 1 else 0) * (if j = k then 1 else 0)
  have hV2 : V * V = U * Matrix.diagonal (fun i => w i ^ 2) * Uᵀ := by
    simpa only [V, sq] using conj_diagonal_mul U hU1 w w
  have hV4 : V * V * V * V = U * Matrix.diagonal (fun i => w i ^ 4) * Uᵀ := by
    have hassoc : V * V * V * V = (V * V) * (V * V) := by simp only [Matrix.mul_assoc]
    rw [hassoc, hV2, conj_diagonal_mul U hU1]
    have hpow : (fun i : ι => w i ^ 2 * w i ^ 2) = (fun i : ι => w i ^ 4) := by
      funext i; ring
    rw [hpow]
  have hV2_diag : ∀ x : ι, (V * V) x x = ∑ i : ι, w i ^ 2 * (U x i) ^ 2 := by
    intro x
    rw [hV2, conj_diagonal_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htrV2 : Matrix.trace (V * V) = ∑ i : ι, w i ^ 2 := by
    rw [hV2, trace_conj_diagonal U hU1]
  have htrV4 : Matrix.trace (V * V * V * V) = ∑ i : ι, w i ^ 4 := by
    rw [hV4, trace_conj_diagonal U hU1]
  have hTerm1 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w i * w j * w k * w l * (A i j k l) ^ 2) =
        ∑ x : ι, ∑ y : ι, (V x y) ^ 4 := by
    have hexp : ∀ i j k l : ι,
        w i * w j * w k * w l * (A i j k l) ^ 2 =
          ∑ x : ι, ∑ y : ι,
            (w i * U x i * U y i) * (w j * U x j * U y j) *
            (w k * U x k * U y k) * (w l * U x l * U y l) := by
      intro i j k l
      simp only [A, sq_sum_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hexp]
    rw [sum4_comm_sum2]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [fourth_sum_factor, show V x y = (U * Matrix.diagonal w * Uᵀ) x y from rfl,
      conj_diagonal_apply]
  let g₁ : ι → ι → ι → ι → ℝ := fun i j k l => w i * w j * w k * w l * A i j k l
  have hTerm2 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, g₁ i j k l * B₀ i j k l) =
        3 * ∑ x : ι, ((V * V) x x) ^ 2 := by
    have hpiece :
        (∑ i : ι, ∑ j : ι, ∑ x : ι, (w i ^ 2 * (U x i) ^ 2) * (w j ^ 2 * (U x j) ^ 2)) =
          ∑ x : ι, ((V * V) x x) ^ 2 := by
      rw [(sum_comm2 (fun x i j => (w i ^ 2 * (U x i) ^ 2) * (w j ^ 2 * (U x j) ^ 2))).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sq_sum_eq, hV2_diag x]
    have hg1 : ∀ i j : ι,
        g₁ i i j j = ∑ x : ι, (w i ^ 2 * (U x i) ^ 2) * (w j ^ 2 * (U x j) ^ 2) := by
      intro i j; simp only [g₁, A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hg2 : ∀ i j : ι,
        g₁ i j i j = ∑ x : ι, (w i ^ 2 * (U x i) ^ 2) * (w j ^ 2 * (U x j) ^ 2) := by
      intro i j; simp only [g₁, A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hg3 : ∀ i j : ι,
        g₁ i j j i = ∑ x : ι, (w i ^ 2 * (U x i) ^ 2) * (w j ^ 2 * (U x j) ^ 2) := by
      intro i j; simp only [g₁, A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    change (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g₁ i j k l *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0))) = _
    rw [sum4_mul_pairings]
    simp_rw [hg1, hg2, hg3, hpiece]
    ring
  let g₂ : ι → ι → ι → ι → ℝ := fun i j k l => w i * w j * w k * w l * B₀ i j k l
  have hTerm3 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, g₂ i j k l * B₀ i j k l) =
        3 * (Matrix.trace (V * V)) ^ 2 + 6 * Matrix.trace (V * V * V * V) := by
    have hpiece :
        (∑ i : ι, ∑ j : ι,
          (w i ^ 2 * w j ^ 2 + 2 * (w i ^ 2 * w j ^ 2) * (if i = j then (1 : ℝ) else 0))) =
          (Matrix.trace (V * V)) ^ 2 + 2 * Matrix.trace (V * V * V * V) := by
      simp_rw [Finset.sum_add_distrib]
      have hdiag :
          (∑ i : ι, ∑ j : ι, 2 * (w i ^ 2 * w j ^ 2) * (if i = j then (1 : ℝ) else 0)) =
            2 * ∑ i : ι, w i ^ 4 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          (∑ j : ι, 2 * (w i ^ 2 * w j ^ 2) * (if i = j then (1 : ℝ) else 0))
            = 2 * (w i ^ 2 * w i ^ 2) := sum_mul_delta i (fun j => 2 * (w i ^ 2 * w j ^ 2))
          _ = 2 * w i ^ 4 := by ring
      rw [hdiag, ← sq_sum_eq (fun i => w i ^ 2), htrV2, htrV4]
    have hg2_1 : ∀ i j : ι,
        g₂ i i j j =
          w i ^ 2 * w j ^ 2 + 2 * (w i ^ 2 * w j ^ 2) * (if i = j then (1 : ℝ) else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [g₂, B₀, eq_self, ↓reduceIte]; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [g₂, B₀, hij, hji, eq_self, ↓reduceIte]; ring
    have hg2_2 : ∀ i j : ι,
        g₂ i j i j =
          w i ^ 2 * w j ^ 2 + 2 * (w i ^ 2 * w j ^ 2) * (if i = j then (1 : ℝ) else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [g₂, B₀, eq_self, ↓reduceIte]; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [g₂, B₀, hij, hji, eq_self, ↓reduceIte]; ring
    have hg2_3 : ∀ i j : ι,
        g₂ i j j i =
          w i ^ 2 * w j ^ 2 + 2 * (w i ^ 2 * w j ^ 2) * (if i = j then (1 : ℝ) else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [g₂, B₀, eq_self, ↓reduceIte]; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [g₂, B₀, hij, hji, eq_self, ↓reduceIte]; ring
    change (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      g₂ i j k l *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0))) = _
    rw [sum4_mul_pairings]
    simp_rw [hg2_1, hg2_2, hg2_3, hpiece]
    ring
  have hD_expand : ∀ i j k l : ι,
      w i * w j * w k * w l * (D i j k l) ^ 2 =
        N ^ 2 * (w i * w j * w k * w l * (A i j k l) ^ 2) -
        (2 * cN * N) * (g₁ i j k l * B₀ i j k l) +
        cN ^ 2 * (g₂ i j k l * B₀ i j k l) := by
    intro i j k l
    change w i * w j * w k * w l * (N * A i j k l - cN * B₀ i j k l) ^ 2 = _
    simp only [g₁, g₂]
    ring
  simp_rw [hD_expand]
  rw [sum4_linear_comb, hTerm1, hTerm2, hTerm3, fourthOrderTensorSite]
  ring

private lemma uhp_fixed_point_info {n : ℕ} (D : Fin n → ℝ)
    (u₀ T : ℝ) (hT : 0 < T) (m : ℂ) (hm : 0 < m.im)
    (heq : m = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m)⁻¹) :
    (∀ i : Fin n, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m) ≠ 0) ∧
    (∀ i : Fin n, 0 < ((((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m)⁻¹).im) ∧
    (T / (n : ℝ)) * (∑ i : Fin n, Complex.normSq ((((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m)⁻¹)) = 1 := by
  let c : Fin n → ℂ := fun i => ((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m
  have hcim : ∀ i : Fin n, (c i).im = -T * m.im := by
    intro i
    simp only [c, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
    ring
  have hc_im_neg : ∀ i : Fin n, (c i).im < 0 := by
    intro i
    rw [hcim i]
    nlinarith
  have hc_ne : ∀ i : Fin n, c i ≠ 0 := by
    intro i h0
    have hlt : (c i).im < 0 := hc_im_neg i
    rw [h0, Complex.zero_im] at hlt
    exact lt_irrefl 0 hlt
  have hc_normSq_pos : ∀ i : Fin n, 0 < Complex.normSq (c i) :=
    fun i => Complex.normSq_pos.mpr (hc_ne i)
  have hcinv_im : ∀ i : Fin n, ((c i)⁻¹).im = T * m.im / Complex.normSq (c i) := by
    intro i
    rw [Complex.inv_im, hcim i]
    ring
  have hcinv_im_pos : ∀ i : Fin n, 0 < ((c i)⁻¹).im := by
    intro i
    rw [hcinv_im i]
    exact div_pos (mul_pos hT hm) (hc_normSq_pos i)
  have him_eq : m.im = (n : ℝ)⁻¹ * ∑ i : Fin n, ((c i)⁻¹).im := by
    have h1 : m.im = (((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, (c i)⁻¹).im := congrArg Complex.im heq
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum] at h1
    exact h1
  have hsum_im : (∑ i : Fin n, ((c i)⁻¹).im) =
      m.im * T * (∑ i : Fin n, Complex.normSq ((c i)⁻¹)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcinv_im i, Complex.normSq_inv, div_eq_mul_inv]
    ring
  have hnorm_sum : (T / (n : ℝ)) * (∑ i : Fin n, Complex.normSq ((c i)⁻¹)) = 1 := by
    rw [hsum_im] at him_eq
    have hm_ne : m.im ≠ 0 := ne_of_gt hm
    apply mul_left_cancel₀ hm_ne
    calc
      m.im * ((T / (n : ℝ)) * ∑ i : Fin n, Complex.normSq ((c i)⁻¹))
        = (n : ℝ)⁻¹ * (m.im * T * ∑ i : Fin n, Complex.normSq ((c i)⁻¹)) := by
            rw [div_eq_mul_inv]; ring
      _ = m.im := him_eq.symm
      _ = m.im * 1 := (mul_one m.im).symm
  exact ⟨hc_ne, hcinv_im_pos, hnorm_sum⟩

/-- Free-convolution UHP fixed-point uniqueness (Section 5.3, Lemma 5.2):
for `n ≥ 1`, real `D : Fin n → ℝ`, `u₀ : ℝ`, `T > 0`, any two upper-half-plane solutions
`m₁, m₂ : ℂ` (`0 < m₁.im`, `0 < m₂.im`) of
`m = (1 / n) * ∑_i (D i - u₀ - T * m)⁻¹` must be equal (`m₁ = m₂`). -/
theorem free_convolution_uhp_unique {n : ℕ} (hn : 0 < n) (D : Fin n → ℝ)
    (u₀ T : ℝ) (hT : 0 < T) (m₁ m₂ : ℂ) (hm₁ : 0 < m₁.im) (hm₂ : 0 < m₂.im)
    (heq₁ : m₁ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₁)⁻¹)
    (heq₂ : m₂ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₂)⁻¹) :
    m₁ = m₂ := by
  by_contra hne
  let a : Fin n → ℂ := fun i => ((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₁
  let b : Fin n → ℂ := fun i => ((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₂
  obtain ⟨ha_ne, hainv_pos, ha_sum⟩ := uhp_fixed_point_info D u₀ T hT m₁ hm₁ heq₁
  obtain ⟨hb_ne, hbinv_pos, hb_sum⟩ := uhp_fixed_point_info D u₀ T hT m₂ hm₂ heq₂
  have ha_ne' : ∀ i : Fin n, a i ≠ 0 := ha_ne
  have hb_ne' : ∀ i : Fin n, b i ≠ 0 := hb_ne
  have hainv_pos' : ∀ i : Fin n, 0 < ((a i)⁻¹).im := hainv_pos
  have hbinv_pos' : ∀ i : Fin n, 0 < ((b i)⁻¹).im := hbinv_pos
  have hinv_sub : ∀ i : Fin n,
      (a i)⁻¹ - (b i)⁻¹ = (T : ℂ) * (m₁ - m₂) * ((a i)⁻¹ * (b i)⁻¹) := by
    intro i
    have hab_ne : a i * b i ≠ 0 := mul_ne_zero (ha_ne' i) (hb_ne' i)
    apply mul_right_cancel₀ hab_ne
    have hba : b i - a i = (T : ℂ) * (m₁ - m₂) := by simp only [a, b]; ring
    calc
      ((a i)⁻¹ - (b i)⁻¹) * (a i * b i)
        = ((a i)⁻¹ * a i) * b i - ((b i)⁻¹ * b i) * a i := by ring
      _ = 1 * b i - 1 * a i := by rw [inv_mul_cancel₀ (ha_ne' i), inv_mul_cancel₀ (hb_ne' i)]
      _ = b i - a i := by ring
      _ = (T : ℂ) * (m₁ - m₂) := hba
      _ = ((T : ℂ) * (m₁ - m₂)) * (((a i)⁻¹ * a i) * ((b i)⁻¹ * b i)) := by
            rw [inv_mul_cancel₀ (ha_ne' i), inv_mul_cancel₀ (hb_ne' i)]; ring
      _ = ((T : ℂ) * (m₁ - m₂) * ((a i)⁻¹ * (b i)⁻¹)) * (a i * b i) := by ring
  have hprod_one : (((T / (n : ℝ) : ℝ) : ℂ) * ∑ i : Fin n, (a i)⁻¹ * (b i)⁻¹) = 1 := by
    have hsub : m₁ - m₂ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, ((a i)⁻¹ - (b i)⁻¹) := by
      have heq₁' : m₁ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, (a i)⁻¹ := heq₁
      have heq₂' : m₂ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, (b i)⁻¹ := heq₂
      rw [Finset.sum_sub_distrib, mul_sub, ← heq₁', ← heq₂']
    have hsub2 : m₁ - m₂ =
        (m₁ - m₂) * (((T / (n : ℝ) : ℝ) : ℂ) * ∑ i : Fin n, (a i)⁻¹ * (b i)⁻¹) := by
      calc
        m₁ - m₂ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, ((a i)⁻¹ - (b i)⁻¹) := hsub
        _ = ((n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, ((T : ℂ) * (m₁ - m₂) * ((a i)⁻¹ * (b i)⁻¹)) :=
          congrArg (((n : ℝ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => hinv_sub i)
        _ = ((n : ℝ) : ℂ)⁻¹ * ((T : ℂ) * (m₁ - m₂) * ∑ i : Fin n, (a i)⁻¹ * (b i)⁻¹) :=
          congrArg (((n : ℝ) : ℂ)⁻¹ * ·)
            (Finset.mul_sum Finset.univ (fun i : Fin n => (a i)⁻¹ * (b i)⁻¹)
              ((T : ℂ) * (m₁ - m₂))).symm
        _ = (m₁ - m₂) * (((T : ℂ) * ((n : ℝ) : ℂ)⁻¹) * ∑ i : Fin n, (a i)⁻¹ * (b i)⁻¹) := by
          ring
        _ = (m₁ - m₂) * (((T / (n : ℝ) : ℝ) : ℂ) * ∑ i : Fin n, (a i)⁻¹ * (b i)⁻¹) := by
          rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [← hsub2, mul_one]
  have hre_one : (T / (n : ℝ)) * (∑ i : Fin n, ((a i)⁻¹ * (b i)⁻¹).re) = 1 := by
    have h1 := congrArg Complex.re hprod_one
    rw [Complex.re_ofReal_mul, Complex.re_sum, Complex.one_re] at h1
    exact h1
  let f : Fin n → ℝ := fun i =>
    (((a i)⁻¹).re - ((b i)⁻¹).re) ^ 2 + (((a i)⁻¹).im + ((b i)⁻¹).im) ^ 2
  have hf_eq : ∀ i : Fin n,
      f i = Complex.normSq ((a i)⁻¹) + Complex.normSq ((b i)⁻¹) - 2 * ((a i)⁻¹ * (b i)⁻¹).re := by
    intro i
    simp only [f, Complex.normSq_apply, Complex.mul_re]
    ring
  have hsum_zero : (T / (n : ℝ)) * (∑ i : Fin n, f i) = 0 := by
    have hsum_split :
        (∑ i : Fin n, f i) =
          (∑ i : Fin n, Complex.normSq ((a i)⁻¹)) +
          (∑ i : Fin n, Complex.normSq ((b i)⁻¹)) -
          2 * (∑ i : Fin n, ((a i)⁻¹ * (b i)⁻¹).re) := by
      simp_rw [hf_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha_sum' : (T / (n : ℝ)) * (∑ i : Fin n, Complex.normSq ((a i)⁻¹)) = 1 := ha_sum
    have hb_sum' : (T / (n : ℝ)) * (∑ i : Fin n, Complex.normSq ((b i)⁻¹)) = 1 := hb_sum
    calc
      (T / (n : ℝ)) * (∑ i : Fin n, f i)
        = (T / (n : ℝ)) * (∑ i : Fin n, Complex.normSq ((a i)⁻¹)) +
          (T / (n : ℝ)) * (∑ i : Fin n, Complex.normSq ((b i)⁻¹)) -
          2 * ((T / (n : ℝ)) * (∑ i : Fin n, ((a i)⁻¹ * (b i)⁻¹).re)) := by
            rw [hsum_split]; ring
      _ = 1 + 1 - 2 * 1 := by rw [ha_sum', hb_sum', hre_one]
      _ = 0 := by norm_num
  let i₀ : Fin n := ⟨0, hn⟩
  have hfi₀_pos : 0 < f i₀ := by
    have him_pos : 0 < ((a i₀)⁻¹).im + ((b i₀)⁻¹).im := add_pos (hainv_pos' i₀) (hbinv_pos' i₀)
    have hsq_pos : 0 < (((a i₀)⁻¹).im + ((b i₀)⁻¹).im) ^ 2 := by
      rw [sq]
      exact mul_pos him_pos him_pos
    exact lt_of_lt_of_le hsq_pos
      (le_add_of_nonneg_left (sq_nonneg (((a i₀)⁻¹).re - ((b i₀)⁻¹).re)))
  have hf_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ f i := by
    intro i _
    dsimp only [f]
    exact add_nonneg (sq_nonneg (((a i)⁻¹).re - ((b i)⁻¹).re))
      (sq_nonneg (((a i)⁻¹).im + ((b i)⁻¹).im))
  have hsum_pos : 0 < ∑ i : Fin n, f i :=
    lt_of_lt_of_le hfi₀_pos (Finset.single_le_sum hf_nonneg (Finset.mem_univ i₀))
  have hTn_pos : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  have hprod_pos : 0 < (T / (n : ℝ)) * (∑ i : Fin n, f i) := mul_pos hTn_pos hsum_pos
  linarith

/-- 1D Gaussian Hellinger affinity lower bound (Section 5.2):
for `|u| ≤ 1/2`, `((1 + u)^(1/4) / (1 + u/2)^(1/2)) ≥ Real.exp (-u^2)` (equivalently
`Real.exp (-4 * u^2) * (1 + u / 2)^2 ≤ 1 + u`). -/
theorem hellinger_affinity_gaussian_1d (u : ℝ) (hu : |u| ≤ 1 / 2) :
    Real.exp (-4 * u ^ 2) * (1 + u / 2) ^ 2 ≤ 1 + u := by
  have h_abs : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  have h1u_nonneg : 0 ≤ 1 + u := by linarith [h_abs.1]
  have hpoly : (1 + u / 2) ^ 2 ≤ (1 + u) * (1 + 4 * u ^ 2) := by
    have h1 : 0 ≤ (15 / 4 : ℝ) + 4 * u := by linarith [h_abs.1]
    have h2 : 0 ≤ u ^ 2 * ((15 / 4 : ℝ) + 4 * u) := mul_nonneg (sq_nonneg u) h1
    have hdiff : (1 + u) * (1 + 4 * u ^ 2) - (1 + u / 2) ^ 2 =
        u ^ 2 * ((15 / 4 : ℝ) + 4 * u) := by ring
    linarith
  have hexp_bound : 1 + 4 * u ^ 2 ≤ Real.exp (4 * u ^ 2) := by
    have h := Real.add_one_le_exp (4 * u ^ 2)
    linarith
  have hstep : (1 + u / 2) ^ 2 ≤ (1 + u) * Real.exp (4 * u ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_bound h1u_nonneg)
  calc
    Real.exp (-4 * u ^ 2) * (1 + u / 2) ^ 2
      ≤ Real.exp (-4 * u ^ 2) * ((1 + u) * Real.exp (4 * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
    _ = (1 + u) * (Real.exp (-4 * u ^ 2) * Real.exp (4 * u ^ 2)) := by ring
    _ = (1 + u) * Real.exp (-4 * u ^ 2 + 4 * u ^ 2) := by rw [← Real.exp_add]
    _ = (1 + u) * Real.exp 0 := by
        have hz : -4 * u ^ 2 + 4 * u ^ 2 = 0 := by ring
        rw [hz]
    _ = 1 + u := by rw [Real.exp_zero, mul_one]

/-- Proposition 2.1 matrix (possibly nonnormal) operator-norm contraction:
for ANY complex matrix `K : Matrix ι ι ℂ` whose Hermitian part satisfies
`Re ⟨v, K v⟩ ≤ (3 / 4) ‖v‖²` for all `v : ι → ℂ`, the matrix `A = 1 - (3 / 4) K` satisfies
the coercive lower bound `‖A v‖₂ ≥ (7 / 16) ‖v‖₂`, hence is invertible (`IsUnit A.det`) and
satisfies `‖(1 / 4) • K * A⁻¹ *ᵥ w‖₂ ≤ (4 / 7) * C_K * ‖w‖₂` whenever `‖K v‖₂ ≤ C_K ‖v‖₂`
(manuscript lines 421–424). -/
theorem prop_2_1_matrix_kernel_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (C_K : ℝ) (hCK : 0 ≤ C_K)
    (hHerm : ∀ v : ι → ℂ,
      (∑ i : ι, star (v i) * (K *ᵥ v) i).re ≤ (3 / 4 : ℝ) * ∑ i : ι, ‖v i‖ ^ 2)
    (hNorm : ∀ v : ι → ℂ,
      Real.sqrt (∑ i : ι, ‖(K *ᵥ v) i‖ ^ 2) ≤ C_K * Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)) :
    let A : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) - ((3 / 4 : ℝ) : ℂ) • K
    (∀ v : ι → ℂ,
      (7 / 16 : ℝ) * Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) ≤ Real.sqrt (∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2)) ∧
    IsUnit A.det ∧
    (∀ w : ι → ℂ,
      Real.sqrt (∑ i : ι, ‖((((1 / 4 : ℝ) : ℂ) • (K * A⁻¹)) *ᵥ w) i‖ ^ 2) ≤
        (4 / 7 : ℝ) * C_K * Real.sqrt (∑ i : ι, ‖w i‖ ^ 2)) := by
  intro A
  have hcoerc : ∀ v : ι → ℂ,
      (7 / 16 : ℝ) * Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) ≤ Real.sqrt (∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2) := by
    intro v
    set nv : ℝ := Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)
    set nAv : ℝ := Real.sqrt (∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2)
    have hnv_nn : 0 ≤ nv := Real.sqrt_nonneg _
    have hnAv_nn : 0 ≤ nAv := Real.sqrt_nonneg _
    have hsum_v_nn : 0 ≤ ∑ i : ι, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsum_Av_nn : 0 ≤ ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    by_cases hv0 : nv = 0
    · rw [hv0, mul_zero]; exact hnAv_nn
    · have hnv_pos : 0 < nv := lt_of_le_of_ne hnv_nn (Ne.symm hv0)
      have hre_ge : (7 / 16 : ℝ) * (∑ i : ι, ‖v i‖ ^ 2) ≤
          (∑ i : ι, star (v i) * (A *ᵥ v) i).re := by
        have hAv : ∀ i : ι, (A *ᵥ v) i = v i - ((3 / 4 : ℝ) : ℂ) * (K *ᵥ v) i := by
          intro i
          simp [A, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        have hsplit : (∑ i : ι, star (v i) * (A *ᵥ v) i) =
            (∑ i : ι, star (v i) * v i) - ((3 / 4 : ℝ) : ℂ) * (∑ i : ι, star (v i) * (K *ᵥ v) i) := by
          simp_rw [hAv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, Complex.sub_re, Complex.re_ofReal_mul]
        have hdiag : (∑ i : ι, star (v i) * v i).re = ∑ i : ι, ‖v i‖ ^ 2 := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hdiag]
        linarith [hHerm v]
      have hcs_sq : (∑ i : ι, ‖v i‖ * ‖(A *ᵥ v) i‖) ^ 2 ≤
          (∑ i : ι, ‖v i‖ ^ 2) * (∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖(A *ᵥ v) i‖)
      have hcs : ∑ i : ι, ‖v i‖ * ‖(A *ᵥ v) i‖ ≤ nv * nAv := by
        have hprod_nn : 0 ≤ nv * nAv := mul_nonneg hnv_nn hnAv_nn
        have hsq : (∑ i : ι, ‖v i‖ * ‖(A *ᵥ v) i‖) ^ 2 ≤ (nv * nAv) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsum_v_nn, Real.sq_sqrt hsum_Av_nn]
          exact hcs_sq
        nlinarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun i => ‖v i‖ * ‖(A *ᵥ v) i‖) (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hre_le : (∑ i : ι, star (v i) * (A *ᵥ v) i).re ≤ ∑ i : ι, ‖v i‖ * ‖(A *ᵥ v) i‖ := by
        calc (∑ i : ι, star (v i) * (A *ᵥ v) i).re
            ≤ ‖∑ i : ι, star (v i) * (A *ᵥ v) i‖ := Complex.re_le_norm _
          _ ≤ ∑ i : ι, ‖star (v i) * (A *ᵥ v) i‖ := norm_sum_le _ _
          _ = ∑ i : ι, ‖v i‖ * ‖(A *ᵥ v) i‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_mul, norm_star]
      have hnv_sq : ∑ i : ι, ‖v i‖ ^ 2 = nv * nv := by
        rw [← sq, Real.sq_sqrt hsum_v_nn]
      rw [hnv_sq] at hre_ge
      nlinarith
  have hunit : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hAv0 : Real.sqrt (∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2) = 0 := by
      simp [hv_ker]
    have hv_le := hcoerc v
    rw [hAv0] at hv_le
    have hsqrt_le : Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) ≤ 0 := by linarith
    have hsqrt_eq : Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) = 0 := le_antisymm hsqrt_le (Real.sqrt_nonneg _)
    have hsum0 : ∑ i : ι, ‖v i‖ ^ 2 = 0 := by
      have hsq := congrArg (· ^ 2) hsqrt_eq
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), zero_pow (by norm_num)] at hsq
      exact hsq
    have hv0 : v = 0 := by
      funext i
      have hi : ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact hv_ne hv0
  refine ⟨hcoerc, hunit, ?_⟩
  intro w
  let v : ι → ℂ := A⁻¹ *ᵥ w
  have hAv : A *ᵥ v = w := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hv_le : Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) ≤ (16 / 7 : ℝ) * Real.sqrt (∑ i : ι, ‖w i‖ ^ 2) := by
    have hc := hcoerc v
    rw [hAv] at hc
    linarith
  have hsmul : ((((1 / 4 : ℝ) : ℂ) • (K * A⁻¹)) *ᵥ w) = ((1 / 4 : ℝ) : ℂ) • (K *ᵥ v) := by
    dsimp [v]
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hsmul]
  have hscale : Real.sqrt (∑ i : ι, ‖(((1 / 4 : ℝ) : ℂ) • (K *ᵥ v)) i‖ ^ 2) =
      (1 / 4 : ℝ) * Real.sqrt (∑ i : ι, ‖(K *ᵥ v) i‖ ^ 2) := by
    have hterm : ∀ i : ι, ‖(((1 / 4 : ℝ) : ℂ) • (K *ᵥ v)) i‖ ^ 2 =
        (1 / 4 : ℝ) ^ 2 * ‖(K *ᵥ v) i‖ ^ 2 := by
      intro i
      simp [Pi.smul_apply, norm_smul, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg (1 / 4 : ℝ)),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [hscale]
  calc (1 / 4 : ℝ) * Real.sqrt (∑ i : ι, ‖(K *ᵥ v) i‖ ^ 2)
      ≤ (1 / 4 : ℝ) * (C_K * Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hNorm v) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * (C_K * ((16 / 7 : ℝ) * Real.sqrt (∑ i : ι, ‖w i‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_le hCK) (by norm_num)
    _ = (4 / 7 : ℝ) * C_K * Real.sqrt (∑ i : ι, ‖w i‖ ^ 2) := by ring

end AndersonRandomWaves
