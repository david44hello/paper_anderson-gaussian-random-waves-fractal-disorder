-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import AndersonRandomWaves.Defs.InfiniteModel
public import AndersonRandomWaves.Proofs.FrostmanAndDisintegration
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 1: Almost-Sure Simplicity of Principal Spectra for Atomless / Fractal Disorder

Proves Section 1 (almost-sure simple spectrum) of the paper:
1. `ae_eval_mvPolynomial_ne_zero_of_noAtoms`: any nonzero multivariate polynomial
   `P : MvPolynomial (Fin n) ℝ` vanishes with probability `0` under any product `Measure.pi μ`
   of atomless probability measures on `ℝ`.
2. `eigenspace_dim_one_of_charpoly_separable`: a real symmetric matrix with separable
   characteristic polynomial has 1-dimensional eigenspaces.
3. `ae_simple_spectrum_torusHamiltonian`: for any `FractalDisorderLaw μ S` and `lam ≠ 0`,
   almost surely under `torusDisorderMeasure L d μ`, `torusHamiltonian L d lam ω` has separable
   characteristic polynomial and 1-dimensional eigenspaces (simple spectrum).
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Matrix BigOperators Finset
open scoped ENNReal Polynomial

private lemma measure_finset_zero_of_noAtoms {μ : Measure ℝ} (hno : ∀ a : ℝ, μ {a} = 0)
    (s : Finset ℝ) : μ (s : Set ℝ) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq]
      exact measure_union_null (hno a) ih

private lemma measure_poly_roots_zero_of_noAtoms {μ : Measure ℝ} (hno : ∀ a : ℝ, μ {a} = 0)
    {p : ℝ[X]} (hp : p ≠ 0) : μ {x : ℝ | p.eval x = 0} = 0 := by
  have hsub : {x : ℝ | p.eval x = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp] at hx ⊢
    exact hx
  exact measure_mono_null hsub (measure_finset_zero_of_noAtoms hno _)

private lemma measurable_mvPoly_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Measurable (fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have : (fun x : Fin n → ℝ => MvPolynomial.eval x (MvPolynomial.C a)) = fun _ => a := by
        ext x; exact MvPolynomial.eval_C a
      rw [this]; exact measurable_const
  | add p q hp hq =>
      have : (fun x : Fin n → ℝ => MvPolynomial.eval x (p + q)) =
          fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by
        ext x; exact map_add _ _ _
      rw [this]; exact hp.add hq
  | mul_X p i hp =>
      have : (fun x : Fin n → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
          fun x => MvPolynomial.eval x p * x i := by
        ext x; rw [map_mul, MvPolynomial.eval_X]
      rw [this]; exact hp.mul (measurable_pi_apply i)

/-- **Vanishing of a nonzero multivariate polynomial under a product of atomless laws**
(Section 1 of the paper). -/
theorem ae_eval_mvPolynomial_ne_zero_of_noAtoms :
    ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
      (hno : ∀ i a, μ i {a} = 0) (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0),
      (Measure.pi μ) {x : Fin n → ℝ | MvPolynomial.eval x P = 0} = 0
  | 0, μ, _, _, P, hP => by
      have hconst : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
        ext m
        have hm : m = 0 := by ext i; exact Fin.elim0 i
        subst hm
        rw [MvPolynomial.coeff_C, if_pos rfl]
        rfl
      have hc0 : MvPolynomial.constantCoeff P ≠ 0 := by
        intro hc; apply hP; rw [hconst, hc, map_zero]
      have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rw [hconst, MvPolynomial.eval_C]
        exact hc0
      rw [hempty, measure_empty]
  | n + 1, μ, hprob, hno, P, hP => by
      let Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
      have hQ_ne : Q ≠ 0 := fun h0 => hP ((MvPolynomial.finSuccEquiv ℝ n).map_eq_zero_iff.mp h0)
      let lc : MvPolynomial (Fin n) ℝ := Q.leadingCoeff
      have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      let μ' : Fin n → Measure ℝ := fun i => μ i.succ
      have hlc_zero : (Measure.pi μ') {y : Fin n → ℝ | MvPolynomial.eval y lc = 0} = 0 :=
        ae_eval_mvPolynomial_ne_zero_of_noAtoms μ' (fun i a => hno i.succ a) lc hlc_ne
      let Z : Set (Fin (n + 1) → ℝ) := {x | MvPolynomial.eval x P = 0}
      have hZ_meas : MeasurableSet Z :=
        (measurable_mvPoly_eval P) (measurableSet_singleton 0)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove μ 0
      have hZ_eq : (Measure.pi μ) Z = ((μ 0).prod (Measure.pi μ')) (e '' Z) := by
        have hpre : e ⁻¹' (e '' Z) = Z := e.preimage_image Z
        have hmap : (Measure.pi μ).map e = (μ 0).prod (Measure.pi μ') := hmp.map_eq
        rw [← hmap, Measure.map_apply e.measurable (e.measurableSet_image.mpr hZ_meas), hpre]
      rw [hZ_eq, Measure.prod_apply_symm (e.measurableSet_image.mpr hZ_meas)]
      have hae_slice : ∀ᵐ y ∂(Measure.pi μ'),
          (μ 0) ((fun t : ℝ => (t, y)) ⁻¹' (e '' Z)) = 0 := by
        have hae_lc : ∀ᵐ y ∂(Measure.pi μ'), MvPolynomial.eval y lc ≠ 0 := by
          rw [ae_iff]; simpa only [Classical.not_not] using hlc_zero
        filter_upwards [hae_lc] with y hy
        let qy : ℝ[X] := Q.map (MvPolynomial.eval y)
        have hqy_ne : qy ≠ 0 := by
          intro h0
          have hcoeff := congrArg (fun f : ℝ[X] => f.coeff Q.natDegree) h0
          simp only [qy, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hcoeff
          exact hy hcoeff
        have heval_cons : ∀ t : ℝ, MvPolynomial.eval (Fin.cons t y) P = qy.eval t := by
          intro t
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' y t P
          simpa only [qy, Q, Polynomial.eval_map, Polynomial.eval₂_at_apply, Fin.cons_zero, Fin.cons_succ]
            using h1
        have hslice_eq : ((fun t : ℝ => (t, y)) ⁻¹' (e '' Z)) = {t : ℝ | qy.eval t = 0} := by
          ext t
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_setOf_eq, Z]
          constructor
          · rintro ⟨x, hx, hxe⟩
            have hx_eq : x = Fin.cons t y := by
              funext i
              refine Fin.cases ?_ ?_ i
              · exact congrArg Prod.fst hxe
              · intro j; exact congrFun (congrArg Prod.snd hxe) j
            rw [hx_eq, heval_cons] at hx
            exact hx
          · intro ht
            refine ⟨Fin.cons t y, ?_, ?_⟩
            · rw [heval_cons]; exact ht
            · ext <;> simp [e]
        rw [hslice_eq]
        exact measure_poly_roots_zero_of_noAtoms (hno 0) hqy_ne
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right (e.measurableSet_image.mpr hZ_meas))).mpr hae_slice

lemma discr_ne_zero_iff_separable {f : ℝ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    f.discr ≠ 0 ↔ f.Separable := by
  have hdeg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  have hderiv_deg : f.derivative.natDegree = f.natDegree - 1 := by
    apply le_antisymm (Polynomial.natDegree_derivative_le f)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, Polynomial.coeff_natDegree,
      hf.leadingCoeff, one_mul]
    positivity
  have hres := Polynomial.resultant_deriv hdeg_pos
  rw [hf.leadingCoeff, mul_one] at hres
  have hres_eq : Polynomial.resultant f f.derivative =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
    simpa only [hderiv_deg] using hres
  have hiff : Polynomial.resultant f f.derivative = 0 ↔ ¬ f.Separable := by
    rw [Polynomial.resultant_eq_zero_iff]
    simp [hf.ne_zero, Polynomial.Separable]
  rw [hres_eq] at hiff
  have hsign : ((-1 : ℝ) ^ (f.natDegree * (f.natDegree - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_eq_zero, or_iff_right hsign] at hiff
  tauto

private lemma map_discr_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (f : R[X]) (hf : f.Monic) :
    φ f.discr = (f.map φ).discr := by
  have hdeg_eq : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  by_cases h0 : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf h0
    rw [hf1, Polynomial.map_one]
    simp [Polynomial.discr, Polynomial.sylvesterDeriv, Polynomial.sylvester]
  · have h0' : (f.map φ).natDegree ≠ 0 := by rw [hdeg_eq]; exact h0
    unfold Polynomial.discr
    rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
    congr 1
    · let e : Fin (f.natDegree - 1 + f.natDegree) ≃
          Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) := finCongr (by rw [hdeg_eq])
      rw [← Matrix.det_reindex_self e]
      congr 1
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Polynomial.sylvesterDeriv, h0, h0', ↓reduceDIte,
        Matrix.updateRow_apply, e, finCongr_symm, finCongr_apply, Fin.ext_iff, Fin.val_cast]
      by_cases hr : r.val = 2 * (f.map φ).natDegree - 2
      · have hr' : r.val = 2 * f.natDegree - 2 := by rw [← hdeg_eq]; exact hr
        rw [if_pos hr', if_pos hr]
        simp only [hdeg_eq]
        split_ifs <;> simp
      · have hr' : r.val ≠ 2 * f.natDegree - 2 := by rw [← hdeg_eq]; exact hr
        rw [if_neg hr', if_neg hr]
        simp only [Matrix.of_apply, Polynomial.sylvester, Polynomial.coeff_map,
          Polynomial.coeff_derivative, Fin.addCases, Fin.val_cast, Fin.val_castLT,
          Fin.val_subNat, hdeg_eq]
        split_ifs <;> simp [map_mul, map_add, map_natCast, map_one, map_zero]
    · rw [hdeg_eq]

/-- For a real symmetric matrix with separable characteristic polynomial, every eigenspace is
at most 1-dimensional (simple spectrum). -/
theorem eigenspace_dim_one_of_charpoly_separable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (hsep : H.charpoly.Separable)
    (E : ℝ) (ψ₁ ψ₂ : ι → ℝ)
    (h1 : H *ᵥ ψ₁ = E • ψ₁) (h2 : H *ᵥ ψ₂ = E • ψ₂) (hne : ψ₁ ≠ 0) :
    ∃ c : ℝ, ψ₂ = c • ψ₁ := by
  have hHerm : H.IsHermitian := hH
  let eigs : ι → ℝ := hHerm.eigenvalues
  let B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hHerm.eigenvectorBasis
  have hchar : H.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (eigs i)) :=
    hHerm.charpoly_eq
  have hinj : Function.Injective eigs := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨g, hg⟩ : (Polynomial.X - Polynomial.C (eigs i)) ^ 2 ∣ H.charpoly := by
      rw [hchar, sq]
      have hmem1 : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
      have hmem2 : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne_ij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ _ hmem1,
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem2, hij]
      exact ⟨∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (eigs k)), by ring⟩
    obtain ⟨u, v, huv⟩ := hsep
    have hev := congrArg (Polynomial.eval (eigs i)) huv
    have hfa : H.charpoly.eval (eigs i) = 0 := by rw [hg]; simp
    have hdfa : H.charpoly.derivative.eval (eigs i) = 0 := by
      rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hfa, hdfa,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev
  let toL2 : (ι → ℝ) → EuclideanSpace ℝ ι := fun v => (WithLp.equiv 2 (ι → ℝ)).symm v
  have horth : ∀ (ψ : ι → ℝ), H *ᵥ ψ = E • ψ →
      ∀ k : ι, eigs k ≠ E → inner ℝ (B k) (toL2 ψ) = 0 := by
    intro ψ hψ k hk
    have hBk : H *ᵥ (B k) = eigs k • (B k) := hHerm.mulVec_eigenvectorBasis k
    have hsym : inner ℝ (toL2 (H *ᵥ (B k))) (toL2 ψ) = inner ℝ (B k) (toL2 (H *ᵥ ψ)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, toL2]
      change ∑ x : ι, ψ x * (∑ y : ι, H x y * (B k) y) =
        ∑ y : ι, (∑ x : ι, H y x * ψ x) * (B k) y
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [hH.apply y x]; ring
    rw [hBk, hψ] at hsym
    have h1' : eigs k * inner ℝ (B k) (toL2 ψ) = E * inner ℝ (B k) (toL2 ψ) := by
      simpa [inner_smul_left, inner_smul_right, toL2] using hsym
    have hdiff : (eigs k - E) * inner ℝ (B k) (toL2 ψ) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hk)
  have hrepr : ∀ (ψ : ι → ℝ), toL2 ψ = ∑ k : ι, inner ℝ (B k) (toL2 ψ) • (B k) := fun ψ =>
    (B.sum_repr' (toL2 ψ)).symm
  have hex : ∃ k₀ : ι, eigs k₀ = E ∧ inner ℝ (B k₀) (toL2 ψ₁) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : toL2 ψ₁ = 0 := by
      rw [hrepr ψ₁]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : eigs k = E
      · rw [hall k hk, zero_smul]
      · rw [horth ψ₁ h1 k hk, zero_smul]
    exact hne ((WithLp.equiv 2 (ι → ℝ)).symm.injective (by simpa [toL2] using hzero))
  obtain ⟨k₀, hk₀_eq, hk₀_ne⟩ := hex
  have honly : ∀ (ψ : ι → ℝ), H *ᵥ ψ = E • ψ →
      toL2 ψ = inner ℝ (B k₀) (toL2 ψ) • (B k₀) := by
    intro ψ hψ
    calc toL2 ψ = ∑ k : ι, inner ℝ (B k) (toL2 ψ) • (B k) := hrepr ψ
      _ = inner ℝ (B k₀) (toL2 ψ) • (B k₀) := by
          refine Finset.sum_eq_single k₀ ?_ (fun hnot => absurd (Finset.mem_univ k₀) hnot)
          intro k _ hkne
          have hne_E : eigs k ≠ E := fun heq => hkne (hinj (heq.trans hk₀_eq.symm))
          rw [horth ψ hψ k hne_E, zero_smul]
  set c : ℝ := inner ℝ (B k₀) (toL2 ψ₂) / inner ℝ (B k₀) (toL2 ψ₁)
  refine ⟨c, ?_⟩
  apply (WithLp.equiv 2 (ι → ℝ)).symm.injective
  change toL2 ψ₂ = toL2 (c • ψ₁)
  have hsmul_toL2 : toL2 (c • ψ₁) = c • toL2 ψ₁ := rfl
  rw [hsmul_toL2, honly ψ₂ h2, honly ψ₁ h1, smul_smul, div_mul_cancel₀ _ hk₀_ne]

/-- For any real matrix `H₀` on `Fin N` (`N > 0`) and `lam ≠ 0`, there exists a diagonal shift
`x₀ : Fin N → ℝ` such that `(H₀ + diag(lam * x₀)).discr ≠ 0`. -/
private lemma exists_separated_diag_discr_ne_zero {N : ℕ} (hN_pos : 0 < N)
    (H₀ : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ x₀ : Fin N → ℝ, (H₀ + Matrix.diagonal (fun i => lam * x₀ i)).discr ≠ 0 := by
  let ω₀ : Fin N → ℝ := fun i => (i.val : ℝ)
  let M_s : Matrix (Fin N) (Fin N) ℝ[X] :=
    Matrix.of fun i j => Polynomial.C (H₀ i j) * Polynomial.X +
      if i = j then Polynomial.C (ω₀ i) else 0
  let Q : ℝ[X] := M_s.discr
  have hQ_eval : ∀ s : ℝ, Q.eval s = (s • H₀ + Matrix.diagonal ω₀).discr := by
    intro s
    let ψ : ℝ[X] →+* ℝ := Polynomial.evalRingHom s
    have hmap : M_s.map ψ = s • H₀ + Matrix.diagonal ω₀ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul, Polynomial.coe_evalRingHom,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          ↓reduceIte, M_s, ψ]
        ring
      · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_ne _ hij, smul_eq_mul, Polynomial.coe_evalRingHom,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_zero, hij, ↓reduceIte, add_zero, M_s, ψ]
        ring
    have hchar : M_s.charpoly.map ψ = (M_s.map ψ).charpoly :=
      (Matrix.charpoly_map M_s ψ).symm
    change ψ M_s.charpoly.discr = (s • H₀ + Matrix.diagonal ω₀).charpoly.discr
    rw [map_discr_of_monic ψ M_s.charpoly (Matrix.charpoly_monic M_s), hchar, hmap]
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hQ_eval 0, zero_smul, zero_add]
    have hdeg : (Matrix.diagonal ω₀).charpoly.natDegree = N := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdeg_pos : 0 < (Matrix.diagonal ω₀).charpoly.natDegree := by omega
    rw [Matrix.discr, discr_ne_zero_iff_separable (Matrix.charpoly_monic _) hdeg_pos]
    rw [Matrix.charpoly_diagonal]
    refine Polynomial.separable_prod' ?_ (fun i _ => Polynomial.separable_X_sub_C)
    intro i _ j _ hij
    have hne_val : ω₀ i ≠ ω₀ j := fun heq => hij (Fin.ext (Nat.cast_injective heq))
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_val))
  have hQ_ne : Q ≠ 0 := fun h0 => hQ0 (by simp [h0])
  obtain ⟨s, hs⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ))
    (insert (0 : ℝ) Q.roots.toFinset)
  have hs_ne : s ≠ 0 := fun h0 => hs.2 (by simp [h0])
  have hQs : (s • H₀ + Matrix.diagonal ω₀).discr ≠ 0 := by
    rw [← hQ_eval s]
    intro h0; exact hs.2 (by simp [Polynomial.mem_roots hQ_ne, h0])
  refine ⟨fun i => ω₀ i / (lam * s), ?_⟩
  have hscale : H₀ + Matrix.diagonal (fun i => lam * (ω₀ i / (lam * s))) =
      s⁻¹ • (s • H₀ + Matrix.diagonal ω₀) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      field_simp [hlam, hs_ne]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul,
        add_zero]
      field_simp [hs_ne]
  rw [hscale]
  set A := s • H₀ + Matrix.diagonal ω₀
  have hdegA : A.charpoly.natDegree = N := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdegS : (s⁻¹ • A).charpoly.natDegree = N := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdegA_pos : 0 < A.charpoly.natDegree := by omega
  have hdegS_pos : 0 < (s⁻¹ • A).charpoly.natDegree := by omega
  have hsepA : A.charpoly.Separable :=
    (discr_ne_zero_iff_separable (Matrix.charpoly_monic A) hdegA_pos).mp hQs
  rw [Matrix.discr, discr_ne_zero_iff_separable (Matrix.charpoly_monic _) hdegS_pos]
  have hchar_smul : (s⁻¹ • A).charpoly =
      Polynomial.C (s⁻¹ ^ N) * A.charpoly.comp (Polynomial.C s * Polynomial.X) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hm : Matrix.scalar (Fin N) t - s⁻¹ • A = s⁻¹ • (Matrix.scalar (Fin N) (s * t) - A) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.scalar_apply]; field_simp [hs_ne]
      · simp [Matrix.scalar_apply, hij]
    rw [hm, Matrix.det_smul, Fintype.card_fin]
  rw [hchar_smul]
  have hunitC : IsUnit (Polynomial.C (s⁻¹ ^ N)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hs_ne)))
  have hcomp_sep : (A.charpoly.comp (Polynomial.C s * Polynomial.X)).Separable := by
    obtain ⟨u, v, huv⟩ := hsepA
    refine ⟨u.comp (Polynomial.C s * Polynomial.X),
      Polynomial.C s⁻¹ * v.comp (Polynomial.C s * Polynomial.X), ?_⟩
    have hderiv : (A.charpoly.comp (Polynomial.C s * Polynomial.X)).derivative =
        Polynomial.C s * A.charpoly.derivative.comp (Polynomial.C s * Polynomial.X) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, mul_comm]
    rw [hderiv]
    have h1 := congrArg (fun f => f.comp (Polynomial.C s * Polynomial.X)) huv
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] at h1
    calc u.comp (Polynomial.C s * Polynomial.X) * A.charpoly.comp (Polynomial.C s * Polynomial.X) +
          Polynomial.C s⁻¹ * v.comp (Polynomial.C s * Polynomial.X) *
            (Polynomial.C s * A.charpoly.derivative.comp (Polynomial.C s * Polynomial.X))
        = u.comp (Polynomial.C s * Polynomial.X) * A.charpoly.comp (Polynomial.C s * Polynomial.X) +
          (Polynomial.C s⁻¹ * Polynomial.C s) *
            (v.comp (Polynomial.C s * Polynomial.X) *
              A.charpoly.derivative.comp (Polynomial.C s * Polynomial.X)) := by ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hs_ne, map_one, one_mul]; exact h1
  obtain ⟨u, v, huv⟩ := hcomp_sep
  refine ⟨Polynomial.C (s ^ N) * u, Polynomial.C (s ^ N) * v, ?_⟩
  rw [Polynomial.derivative_C_mul]
  have hcc : Polynomial.C (s ^ N) * Polynomial.C (s⁻¹ ^ N) = 1 := by
    rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hs_ne, one_pow, map_one]
  calc Polynomial.C (s ^ N) * u * (Polynomial.C (s⁻¹ ^ N) * A.charpoly.comp (Polynomial.C s * Polynomial.X)) +
        Polynomial.C (s ^ N) * v * (Polynomial.C (s⁻¹ ^ N) * (A.charpoly.comp (Polynomial.C s * Polynomial.X)).derivative)
      = (Polynomial.C (s ^ N) * Polynomial.C (s⁻¹ ^ N)) *
          (u * A.charpoly.comp (Polynomial.C s * Polynomial.X) +
            v * (A.charpoly.comp (Polynomial.C s * Polynomial.X)).derivative) := by ring
    _ = 1 := by rw [hcc, one_mul, huv]

/-- **Almost-sure simplicity of finite-volume Anderson spectra** (Section 1 of the paper):
for any `FractalDisorderLaw μ S`, `L ≥ 1`, `d : ℕ`, and `lam ≠ 0`, almost surely under
`torusDisorderMeasure L d μ`, `torusHamiltonian L d lam ω` has separable characteristic
polynomial and 1-dimensional eigenspaces. -/
theorem ae_simple_spectrum_torusHamiltonian (L d : ℕ) [NeZero L]
    {μ : Measure ℝ} {S : Set ℝ} (h : FractalDisorderLaw μ S) {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ᵐ ω ∂(torusDisorderMeasure L d μ),
      (torusHamiltonian L d lam ω).charpoly.Separable ∧
      (∀ (E : ℝ) (ψ₁ ψ₂ : Torus L d → ℝ),
        torusHamiltonian L d lam ω *ᵥ ψ₁ = E • ψ₁ →
        torusHamiltonian L d lam ω *ᵥ ψ₂ = E • ψ₂ →
        ψ₁ ≠ 0 → ∃ c : ℝ, ψ₂ = c • ψ₁) := by
  have _ : IsProbabilityMeasure μ := h.prob
  obtain ⟨C_F, α_F, hF⟩ := frostman_of_fractalDisorderLaw h
  have hno : ∀ a : ℝ, μ {a} = 0 := noAtoms_of_hasFrostmanBound hF
  let N : ℕ := Fintype.card (Torus L d)
  let e : Fin N ≃ Torus L d := (Fintype.equivFin (Torus L d)).symm
  have hN_pos : 0 < N := Fintype.card_pos
  let H₀ : Matrix (Fin N) (Fin N) ℝ := (torusHopping L d).reindex e.symm e.symm
  let M_poly : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℝ) :=
    Matrix.of fun i j => MvPolynomial.C (H₀ i j) +
      if i = j then MvPolynomial.C lam * MvPolynomial.X i else 0
  let P : MvPolynomial (Fin N) ℝ := M_poly.discr
  have heval_discr : ∀ x : Fin N → ℝ,
      MvPolynomial.eval x P = (H₀ + Matrix.diagonal (fun i => lam * x i)).discr := by
    intro x
    let φ : MvPolynomial (Fin N) ℝ →+* ℝ := MvPolynomial.eval x
    have hmapM : M_poly.map φ = H₀ + Matrix.diagonal (fun i => lam * x i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [M_poly, φ]
      · simp [M_poly, φ, hij]
    have hchar : M_poly.charpoly.map φ = (M_poly.map φ).charpoly :=
      (Matrix.charpoly_map M_poly φ).symm
    change φ M_poly.charpoly.discr = (H₀ + Matrix.diagonal (fun i => lam * x i)).charpoly.discr
    rw [map_discr_of_monic φ M_poly.charpoly (Matrix.charpoly_monic M_poly), hchar, hmapM]
  have hP_ne : P ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_separated_diag_discr_ne_zero hN_pos H₀ hlam
    intro hP0
    apply hx₀
    rw [← heval_discr x₀, hP0, map_zero]
  have hpi_zero : (Measure.pi (fun _ : Fin N => μ)) {x | MvPolynomial.eval x P = 0} = 0 :=
    ae_eval_mvPolynomial_ne_zero_of_noAtoms (fun _ => μ) (fun _ => hno) P hP_ne
  let pe : (Fin N → ℝ) ≃ᵐ (Torus L d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Torus L d => ℝ) e
  have hmp_e : MeasurePreserving pe.symm (torusDisorderMeasure L d μ) (Measure.pi (fun _ : Fin N => μ)) := by
    unfold torusDisorderMeasure
    exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Torus L d => μ) e).symm
  have hzero_tor : (torusDisorderMeasure L d μ) {ω | MvPolynomial.eval (fun i => ω (e i)) P = 0} = 0 := by
    have hpre : pe.symm ⁻¹' {x | MvPolynomial.eval x P = 0} =
        {ω | MvPolynomial.eval (fun i => ω (e i)) P = 0} := by
      ext ω
      have hpe : pe.symm ω = fun i => ω (e i) := by
        funext i
        change (Equiv.piCongrLeft (fun _ : Torus L d => ℝ) e).symm ω i = ω (e i)
        rfl
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hpe]
    have hmeas_set : MeasurableSet {x : Fin N → ℝ | MvPolynomial.eval x P = 0} :=
      (measurable_mvPoly_eval P) (measurableSet_singleton 0)
    rw [← hpre, hmp_e.measure_preimage hmeas_set.nullMeasurableSet]
    exact hpi_zero
  have hae_ne : ∀ᵐ ω ∂(torusDisorderMeasure L d μ),
      MvPolynomial.eval (fun i => ω (e i)) P ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using hzero_tor
  filter_upwards [hae_ne] with ω hω
  rw [heval_discr] at hω
  have hreindex : (torusHamiltonian L d lam ω).reindex e.symm e.symm =
      H₀ + Matrix.diagonal (fun i => lam * ω (e i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [torusHamiltonian, H₀]
    · simp [torusHamiltonian, H₀, hij, e.injective.ne hij]
  have hchar_eq : (torusHamiltonian L d lam ω).charpoly =
      (H₀ + Matrix.diagonal (fun i => lam * ω (e i))).charpoly := by
    rw [← hreindex, Matrix.charpoly_reindex]
  have hdeg : (H₀ + Matrix.diagonal (fun i => lam * ω (e i))).charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg_pos : 0 < (H₀ + Matrix.diagonal (fun i => lam * ω (e i))).charpoly.natDegree := by
    rw [hdeg]; exact hN_pos
  have hsep : (torusHamiltonian L d lam ω).charpoly.Separable := by
    rw [hchar_eq]
    exact (discr_ne_zero_iff_separable (Matrix.charpoly_monic _) hdeg_pos).mp hω
  exact ⟨hsep, eigenspace_dim_one_of_charpoly_separable (torusHamiltonian_isSymm L d lam ω) hsep⟩

end AndersonRandomWaves
