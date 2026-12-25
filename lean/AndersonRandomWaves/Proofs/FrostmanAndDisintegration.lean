-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frostman Power Bound and Variance-Level Disintegration (Lemma 1.2)

Proves the Frostman and splitting components of Lemma 1.2 of the paper:
1. `frostman_of_fractalDisorderLaw`: doubling + uniform perfection on compact `S` of positive
   diameter implies a uniform Frostman interval-mass bound `μ(closedBall a u) ≤ C u^{α_F}` with
   `0 < α_F < 1`, and hence `μ` has no atoms (`noAtoms_of_hasFrostmanBound`).
2. `finite_mixture_variance` and `barycenter_variance_split`: exact law of total variance for a
   finite probability mixture and barycenter line-splitting step hitting a target variance `v'`.
3. `variance_level_increment_moments`: from any `VarianceLevelDisintegration μV lam C`, the
   increment `U_{k+1} - U_k` has conditional mean `0`, conditional variance `(3/4) σ_k`, and
   uniform bound `|U_{k+1} - U_k| ≤ 2 C √σ_k` on positive-weight branches.
4. `scale_varianceLevelDisintegration`: scaling a unit-scale disintegration to arbitrary `lam > 0`
   (combined with `exists_unit_variance_disintegration_full` in `UnitVarianceDisintegration.lean`
   to prove the full unconditional `lemma_1_2_variance_levels`).
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Set BigOperators Filter Topology
open scoped ENNReal

/-- Any probability measure satisfying a Frostman interval-mass bound has no atoms. -/
theorem noAtoms_of_hasFrostmanBound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C_F α_F : ℝ} (hF : HasFrostmanBound μ C_F α_F) (a : ℝ) : μ {a} = 0 := by
  rcases hF with ⟨hC, hα, _, hbound⟩
  have hle : ∀ n : ℕ, (μ {a}).toReal ≤ C_F * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α_F := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hu_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsub : ({a} : Set ℝ) ⊆ Metric.closedBall a (1 / ((n : ℝ) + 1)) := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      exact Metric.mem_closedBall_self (le_of_lt hu_pos)
    have hmono : μ {a} ≤ μ (Metric.closedBall a (1 / ((n : ℝ) + 1))) := measure_mono hsub
    have hfin : ENNReal.ofReal (C_F * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α_F) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hle_enn : μ {a} ≤ ENNReal.ofReal (C_F * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α_F) :=
      le_trans hmono (hbound a _ hu_pos)
    have htr := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have htend_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_rpow : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ α_F) atTop (𝓝 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 α_F (Or.inr (le_of_lt hα))).tendsto
    rw [Real.zero_rpow (ne_of_gt hα)] at hcont
    exact hcont.comp htend_inv
  have htend : Tendsto (fun n : ℕ => C_F * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α_F) atTop (𝓝 0) := by
    simpa using htend_rpow.const_mul C_F
  have htoReal_le : (μ {a}).toReal ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hle)
  have htoReal_eq : (μ {a}).toReal = 0 :=
    le_antisymm htoReal_le ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (μ {a})).mp htoReal_eq |>.resolve_right (measure_ne_top μ {a})

private lemma preimage_mul_closedBall {lam : ℝ} (hlam : 0 < lam) (a u : ℝ) :
    (fun x : ℝ => lam * x) ⁻¹' Metric.closedBall a u = Metric.closedBall (a / lam) (u / lam) := by
  ext x
  simp only [mem_preimage, Metric.mem_closedBall, Real.dist_eq]
  have h1 : lam * x - a = lam * (x - a / lam) := by
    field_simp [ne_of_gt hlam]
  rw [h1, abs_mul, abs_of_pos hlam, le_div_iff₀' hlam]

/-- Scaling a measure by `lam > 0` preserves a Frostman interval-mass bound. -/
theorem hasFrostmanBound_map_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C_F α_F lam : ℝ} (hF : HasFrostmanBound μ C_F α_F) (hlam : 0 < lam) :
    HasFrostmanBound (μ.map (fun x : ℝ => lam * x)) (C_F / lam ^ α_F) α_F := by
  rcases hF with ⟨hC, hα, hα1, hbound⟩
  refine ⟨div_pos hC (Real.rpow_pos_of_pos hlam α_F), hα, hα1, ?_⟩
  intro a u hu
  have hmeas : Measurable (fun x : ℝ => lam * x) := measurable_const.mul measurable_id
  rw [Measure.map_apply hmeas measurableSet_closedBall, preimage_mul_closedBall hlam a u]
  calc
    μ (Metric.closedBall (a / lam) (u / lam))
        ≤ ENNReal.ofReal (C_F * (u / lam) ^ α_F) := hbound (a / lam) (u / lam) (div_pos hu hlam)
    _ = ENNReal.ofReal ((C_F / lam ^ α_F) * u ^ α_F) := by
        congr 1
        rw [Real.div_rpow (le_of_lt hu) (le_of_lt hlam)]
        ring

private lemma doubling_iter {μ : Measure ℝ} {S : Set ℝ} {C : ℝ}
    (hC : IsDoublingOn μ S C) {y : ℝ} (hy : y ∈ S) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ k : ℕ, μ (Metric.ball y ((2 : ℝ) ^ k * ρ)) ≤ (ENNReal.ofReal C) ^ k * μ (Metric.ball y ρ)
  | 0 => by simp
  | k + 1 => by
      have hpos : 0 < (2 : ℝ) ^ k * ρ := mul_pos (pow_pos (by norm_num) k) hρ
      have h1 : (2 : ℝ) ^ (k + 1) * ρ = 2 * ((2 : ℝ) ^ k * ρ) := by ring
      rw [h1, pow_succ']
      calc
        μ (Metric.ball y (2 * ((2 : ℝ) ^ k * ρ)))
            ≤ ENNReal.ofReal C * μ (Metric.ball y ((2 : ℝ) ^ k * ρ)) := hC.2 y hy _ hpos
        _ ≤ ENNReal.ofReal C * ((ENNReal.ofReal C) ^ k * μ (Metric.ball y ρ)) :=
            mul_le_mul_of_nonneg_left (doubling_iter hC hy hρ k) zero_le'
        _ = (ENNReal.ofReal C * (ENNReal.ofReal C) ^ k) * μ (Metric.ball y ρ) := by
            rw [mul_assoc]

private lemma frostman_step_decay {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) :
    ∃ (s θ : ℝ), 0 < s ∧ s < 1 ∧ 0 < θ ∧ θ < 1 ∧
      ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < Metric.diam S →
        (μ (Metric.ball x (s * r))).toReal ≤ θ * (μ (Metric.ball x r)).toReal := by
  haveI := h.prob
  rcases h.doubling with ⟨C, hC⟩
  rcases h.uniformly_perfect with ⟨ε, hε0, hε1, hperf⟩
  let s : ℝ := ε / 4
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by dsimp [s]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (8 / ε : ℝ) ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (8 / ε)
    refine ⟨k, le_trans (le_of_lt hk) ?_⟩
    exact mod_cast Nat.lt_two_pow_self.le
  have hCk_pos : 0 < C ^ k := pow_pos hC.1 k
  have hC_ge1 : 1 ≤ C := by
    obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have := h.diam_pos
      rw [hempty, Metric.diam_empty] at this
      exact lt_irrefl 0 this
    have hball_pos : 0 < μ (Metric.ball x₀ 1) := h.pos_on_supp x₀ hx₀ 1 zero_lt_one
    have hball_fin : μ (Metric.ball x₀ 1) ≠ ⊤ := measure_ne_top μ _
    have hsub : Metric.ball x₀ 1 ⊆ Metric.ball x₀ (2 * 1) :=
      Metric.ball_subset_ball (by norm_num)
    have hle : μ (Metric.ball x₀ 1) ≤ ENNReal.ofReal C * μ (Metric.ball x₀ 1) :=
      le_trans (measure_mono hsub) (hC.2 x₀ hx₀ 1 zero_lt_one)
    have hpos_real : 0 < (μ (Metric.ball x₀ 1)).toReal :=
      ENNReal.toReal_pos (ne_of_gt hball_pos) hball_fin
    have hfin_rhs : ENNReal.ofReal C * μ (Metric.ball x₀ 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_fin
    have htr := ENNReal.toReal_mono hfin_rhs hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hC.1)] at htr
    nlinarith
  have hCk_ge : (2 : ℝ) ≤ 2 * C ^ k := by
    have : (1 : ℝ) ≤ C ^ k := one_le_pow₀ hC_ge1
    linarith
  let θ : ℝ := 1 - 1 / (2 * C ^ k)
  have hθ0 : 0 < θ := by
    dsimp [θ]
    have : 1 / (2 * C ^ k) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hθ1 : θ < 1 := by
    dsimp [θ]
    have : 0 < 1 / (2 * C ^ k) := by positivity
    linarith
  refine ⟨s, θ, hs0, hs1, hθ0, hθ1, ?_⟩
  intro x hx r hr hr_diam
  have hr2 : 0 < r / 2 := half_pos hr
  have hr2_lt : r / 2 < Metric.diam S := by linarith
  obtain ⟨y, ⟨hy_in, hy_out⟩, hyS⟩ := hperf x hx (r / 2) hr2 hr2_lt
  rw [Metric.mem_ball] at hy_in hy_out
  push_neg at hy_out
  have hρ : 0 < s * r := mul_pos hs0 hr
  have hsub1 : Metric.ball x (s * r) ⊆ Metric.ball x r :=
    Metric.ball_subset_ball (by nlinarith)
  have hsub2 : Metric.ball y (s * r) ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hzy : dist z x ≤ dist z y + dist y x := dist_triangle z y x
    have : s * r + r / 2 < r := by
      dsimp [s]
      linarith
    linarith
  have hdisj : Disjoint (Metric.ball x (s * r)) (Metric.ball y (s * r)) := by
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball] at hzx hzy
    have hxy : dist y x ≤ dist y z + dist z x := dist_triangle y z x
    rw [dist_comm y z] at hxy
    dsimp [s] at hzx hzy
    linarith
  have hsum_le :
      μ (Metric.ball x (s * r)) + μ (Metric.ball y (s * r)) ≤ μ (Metric.ball x r) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (union_subset hsub1 hsub2)
  have hbx_sub : Metric.ball x r ⊆ Metric.ball y ((2 : ℝ) ^ k * (s * r)) := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hzy : dist z y ≤ dist z x + dist x y := dist_triangle z x y
    rw [dist_comm x y] at hzy
    have h2r : r + r / 2 ≤ 2 * r := by linarith
    have hk' : 2 * r ≤ (2 : ℝ) ^ k * (s * r) := by
      dsimp [s]
      have h1 : (8 / ε) * (ε / 4 * r) = 2 * r := by
        field_simp [ne_of_gt hε0]
        ring
      calc
        2 * r = (8 / ε) * (ε / 4 * r) := h1.symm
        _ ≤ (2 : ℝ) ^ k * (ε / 4 * r) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
    linarith
  have hdoub : μ (Metric.ball x r) ≤ (ENNReal.ofReal C) ^ k * μ (Metric.ball y (s * r)) :=
    le_trans (measure_mono hbx_sub) (doubling_iter hC hyS hρ k)
  have hfin_r : μ (Metric.ball x r) ≠ ⊤ := measure_ne_top μ _
  have hfin_x : μ (Metric.ball x (s * r)) ≠ ⊤ := measure_ne_top μ _
  have hfin_y : μ (Metric.ball y (s * r)) ≠ ⊤ := measure_ne_top μ _
  have hsum_real :
      (μ (Metric.ball x (s * r))).toReal + (μ (Metric.ball y (s * r))).toReal ≤
        (μ (Metric.ball x r)).toReal := by
    rw [← ENNReal.toReal_add hfin_x hfin_y]
    exact ENNReal.toReal_mono hfin_r hsum_le
  have hdoub_real :
      (μ (Metric.ball x r)).toReal ≤ C ^ k * (μ (Metric.ball y (s * r))).toReal := by
    have hfin_rhs : (ENNReal.ofReal C) ^ k * μ (Metric.ball y (s * r)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin_y
    have htr := ENNReal.toReal_mono hfin_rhs hdoub
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hC.1)] at htr
    exact htr
  have hy_lb : (1 / (2 * C ^ k)) * (μ (Metric.ball x r)).toReal ≤
      (μ (Metric.ball y (s * r))).toReal := by
    have h1 : (μ (Metric.ball x r)).toReal / C ^ k ≤ (μ (Metric.ball y (s * r))).toReal :=
      (div_le_iff₀' hCk_pos).mpr hdoub_real
    have h2 : (1 / (2 * C ^ k)) * (μ (Metric.ball x r)).toReal ≤
        (μ (Metric.ball x r)).toReal / C ^ k := by
      have hnn : 0 ≤ (μ (Metric.ball x r)).toReal := ENNReal.toReal_nonneg
      have hinv : 1 / (2 * C ^ k) ≤ 1 / C ^ k := by
        rw [one_div, one_div]
        exact inv_anti₀ hCk_pos (by linarith)
      calc
        (1 / (2 * C ^ k)) * (μ (Metric.ball x r)).toReal
            ≤ (1 / C ^ k) * (μ (Metric.ball x r)).toReal :=
              mul_le_mul_of_nonneg_right hinv hnn
        _ = (μ (Metric.ball x r)).toReal / C ^ k := by ring
    exact le_trans h2 h1
  dsimp [θ]
  linarith

/-- Lemma 1.2 (Frostman part): every `FractalDisorderLaw μ S` satisfies a uniform Frostman
interval-mass power bound `Pr(|ω - a| ≤ u) ≤ C_F u^{α_F}` with `0 < α_F < 1`. -/
theorem frostman_of_fractalDisorderLaw {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) :
    ∃ C_F α_F : ℝ, HasFrostmanBound μ C_F α_F := by
  haveI := h.prob
  obtain ⟨s, θ, hs0, hs1, hθ0, hθ1, hstep⟩ := frostman_step_decay h
  have hlogs : Real.log s < 0 := Real.log_neg hs0 hs1
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  let β : ℝ := Real.log θ / Real.log s
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hlogθ hlogs
  let α_F : ℝ := min (β / 2) (1 / 2)
  have hα_pos : 0 < α_F := lt_min (half_pos hβ_pos) (by norm_num)
  have hα_lt1 : α_F < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hα_le_β : α_F ≤ β := le_trans (min_le_left _ _) (by linarith)
  have hiter : ∀ (n : ℕ) {x : ℝ}, x ∈ S → ∀ {R : ℝ}, 0 < R → R < Metric.diam S →
      (μ (Metric.ball x (s ^ n * R))).toReal ≤ θ ^ n * (μ (Metric.ball x R)).toReal := by
    intro n
    induction n with
    | zero => intros; simp
    | succ n ih =>
        intro x hx R hR hRd
        have hsn_pos : 0 < s ^ n * R := mul_pos (pow_pos hs0 n) hR
        have hsn_lt : s ^ n * R < Metric.diam S := by
          have hsn_le : s ^ n ≤ 1 := pow_le_one₀ (le_of_lt hs0) (le_of_lt hs1)
          calc s ^ n * R ≤ 1 * R := mul_le_mul_of_nonneg_right hsn_le (le_of_lt hR)
            _ = R := one_mul R
            _ < Metric.diam S := hRd
        have heq : s ^ (n + 1) * R = s * (s ^ n * R) := by ring
        rw [heq, pow_succ']
        calc
          (μ (Metric.ball x (s * (s ^ n * R)))).toReal
              ≤ θ * (μ (Metric.ball x (s ^ n * R))).toReal := hstep x hx _ hsn_pos hsn_lt
          _ ≤ θ * (θ ^ n * (μ (Metric.ball x R)).toReal) :=
              mul_le_mul_of_nonneg_left (ih hx hR hRd) (le_of_lt hθ0)
          _ = (θ * θ ^ n) * (μ (Metric.ball x R)).toReal := by ring
  let D : ℝ := Metric.diam S
  have hD : 0 < D := h.diam_pos
  let R₀ : ℝ := D / 2
  have hR₀ : 0 < R₀ := half_pos hD
  have hR₀_lt : R₀ < D := half_lt_self hD
  let C₀ : ℝ := (1 / θ) * (R₀ ^ (-α_F))
  have hC₀_pos : 0 < C₀ := mul_pos (div_pos zero_lt_one hθ0) (Real.rpow_pos_of_pos hR₀ _)
  have hball_bound : ∀ x ∈ S, ∀ r : ℝ, 0 < r →
      (μ (Metric.ball x r)).toReal ≤ C₀ * r ^ α_F := by
    intro x hx r hr
    have hprob_le : (μ (Metric.ball x r)).toReal ≤ 1 := by
      have h1 : μ (Metric.ball x r) ≤ μ univ := measure_mono (subset_univ _)
      rw [measure_univ] at h1
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    by_cases hrR : R₀ ≤ r
    · have hr_pow : R₀ ^ α_F ≤ r ^ α_F :=
        Real.rpow_le_rpow (le_of_lt hR₀) hrR (le_of_lt hα_pos)
      have h1_le_invθ : (1 : ℝ) ≤ 1 / θ := by
        rw [le_div_iff₀ hθ0]
        linarith
      calc
        (μ (Metric.ball x r)).toReal ≤ 1 := hprob_le
        _ = R₀ ^ (-α_F) * R₀ ^ α_F := by
            rw [← Real.rpow_add hR₀, neg_add_cancel, Real.rpow_zero]
        _ ≤ (1 / θ) * R₀ ^ (-α_F) * r ^ α_F := by
            have hA : R₀ ^ (-α_F) ≤ (1 / θ) * R₀ ^ (-α_F) := by
              have hp : 0 ≤ R₀ ^ (-α_F) := Real.rpow_nonneg (le_of_lt hR₀) _
              nlinarith
            exact mul_le_mul hA hr_pow (Real.rpow_nonneg (le_of_lt hR₀) _)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hR₀) _))
    · push_neg at hrR
      -- Choose n = ⌊log(r / R₀) / log s⌋₊ so s^(n+1) * R₀ < r ≤ s^n * R₀
      let t : ℝ := Real.log (r / R₀) / Real.log s
      have ht_pos : 0 < t := by
        have hdiv_lt1 : r / R₀ < 1 := (div_lt_one hR₀).mpr hrR
        have hdiv_pos : 0 < r / R₀ := div_pos hr hR₀
        exact div_pos_of_neg_of_neg (Real.log_neg hdiv_pos hdiv_lt1) hlogs
      let n : ℕ := ⌊t⌋₊
      have hn_le : (n : ℝ) ≤ t := Nat.floor_le (le_of_lt ht_pos)
      have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      have hr_le_sn : r ≤ s ^ n * R₀ := by
        have h1 : Real.log (r / R₀) ≤ (n : ℝ) * Real.log s := by
          have := (le_div_iff_of_neg hlogs).mp hn_le
          linarith
        have h2 : r / R₀ ≤ s ^ n := by
          rw [← Real.exp_log (div_pos hr hR₀)]
          have hsn_eq : s ^ n = Real.exp ((n : ℝ) * Real.log s) := by
            rw [← Real.rpow_natCast s n, Real.rpow_def_of_pos hs0]
            ring_nf
          rw [hsn_eq]
          exact Real.exp_le_exp.mpr h1
        exact (div_le_iff₀ hR₀).mp h2
      have hsn1_lt_r : s ^ (n + 1) * R₀ < r := by
        have h1 : ((n : ℝ) + 1) * Real.log s < Real.log (r / R₀) :=
          (div_lt_iff_of_neg hlogs).mp ht_lt
        have h2 : s ^ (n + 1) < r / R₀ := by
          rw [← Real.exp_log (div_pos hr hR₀)]
          have hsn_eq : s ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log s) := by
            rw [← Real.rpow_natCast s (n + 1), Nat.cast_add, Nat.cast_one,
              Real.rpow_def_of_pos hs0]
            ring_nf
          rw [hsn_eq]
          exact Real.exp_lt_exp.mpr h1
        exact (lt_div_iff₀ hR₀).mp h2
      have hmono_ball :
          (μ (Metric.ball x r)).toReal ≤ (μ (Metric.ball x (s ^ n * R₀))).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Metric.ball_subset_ball hr_le_sn))
      have hR₀_prob : (μ (Metric.ball x R₀)).toReal ≤ 1 := by
        have h1 : μ (Metric.ball x R₀) ≤ μ univ := measure_mono (subset_univ _)
        rw [measure_univ] at h1
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
      have hθn_le : θ ^ (n + 1) ≤ (s ^ (n + 1)) ^ α_F := by
        have hlog_le : Real.log θ ≤ α_F * Real.log s := by
          have hmul : β * Real.log s ≤ α_F * Real.log s :=
            mul_le_mul_of_nonpos_right hα_le_β (le_of_lt hlogs)
          have hβeq : β * Real.log s = Real.log θ := div_mul_cancel₀ _ (ne_of_lt hlogs)
          linarith
        have h1 : ((n : ℝ) + 1) * Real.log θ ≤ ((n : ℝ) + 1) * (α_F * Real.log s) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have lhs_eq : θ ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log θ) := by
          rw [← Real.rpow_natCast θ (n + 1), Nat.cast_add, Nat.cast_one,
            Real.rpow_def_of_pos hθ0]
          ring_nf
        have rhs_eq : (s ^ (n + 1)) ^ α_F = Real.exp (((n : ℝ) + 1) * (α_F * Real.log s)) := by
          rw [← Real.rpow_natCast s (n + 1), ← Real.rpow_mul (le_of_lt hs0),
            Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos hs0]
          ring_nf
        rw [lhs_eq, rhs_eq]
        exact Real.exp_le_exp.mpr h1
      calc
        (μ (Metric.ball x r)).toReal
            ≤ (μ (Metric.ball x (s ^ n * R₀))).toReal := hmono_ball
        _ ≤ θ ^ n * (μ (Metric.ball x R₀)).toReal := hiter n hx hR₀ hR₀_lt
        _ ≤ θ ^ n * 1 := mul_le_mul_of_nonneg_left hR₀_prob (pow_nonneg (le_of_lt hθ0) n)
        _ = (1 / θ) * θ ^ (n + 1) := by
            rw [pow_succ']
            field_simp [ne_of_gt hθ0]
        _ ≤ (1 / θ) * (s ^ (n + 1)) ^ α_F :=
            mul_le_mul_of_nonneg_left hθn_le (by positivity)
        _ = C₀ * (s ^ (n + 1) * R₀) ^ α_F := by
            dsimp [C₀]
            rw [Real.mul_rpow (pow_nonneg (le_of_lt hs0) _) (le_of_lt hR₀)]
            have hcancel : R₀ ^ (-α_F) * R₀ ^ α_F = 1 := by
              rw [← Real.rpow_add hR₀, neg_add_cancel, Real.rpow_zero]
            calc
              (1 / θ) * (s ^ (n + 1)) ^ α_F
                  = (1 / θ) * (R₀ ^ (-α_F) * R₀ ^ α_F) * (s ^ (n + 1)) ^ α_F := by
                      rw [hcancel, mul_one]
              _ = (1 / θ) * R₀ ^ (-α_F) * ((s ^ (n + 1)) ^ α_F * R₀ ^ α_F) := by ring
        _ ≤ C₀ * r ^ α_F := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
            exact Real.rpow_le_rpow (by positivity) (le_of_lt hsn1_lt_r) (le_of_lt hα_pos)
  let C_F : ℝ := C₀ * (3 : ℝ) ^ α_F
  have hCF_pos : 0 < C_F := mul_pos hC₀_pos (Real.rpow_pos_of_pos (by norm_num) α_F)
  refine ⟨C_F, α_F, hCF_pos, hα_pos, le_of_lt hα_lt1, ?_⟩
  intro a u hu
  by_cases hmeet : (Metric.closedBall a u ∩ S).Nonempty
  · obtain ⟨x, ⟨hxa, hxS⟩⟩ := hmeet
    have hsub : Metric.closedBall a u ⊆ Metric.ball x (3 * u) := by
      intro y hy
      rw [Metric.mem_closedBall] at hxa hy
      rw [Metric.mem_ball]
      have hyx : dist y x ≤ dist y a + dist a x := dist_triangle y a x
      rw [dist_comm a x] at hyx
      linarith
    have htr : (μ (Metric.closedBall a u)).toReal ≤ C_F * u ^ α_F := by
      calc
        (μ (Metric.closedBall a u)).toReal
            ≤ (μ (Metric.ball x (3 * u))).toReal :=
              ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        _ ≤ C₀ * (3 * u) ^ α_F := hball_bound x hxS (3 * u) (by positivity)
        _ = C_F * u ^ α_F := by
            dsimp [C_F]
            rw [Real.mul_rpow (by norm_num) (le_of_lt hu)]
            ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal htr
  · rw [Set.not_nonempty_iff_eq_empty] at hmeet
    have hsub : Metric.closedBall a u ⊆ Sᶜ :=
      Set.disjoint_iff_inter_eq_empty.mpr hmeet |>.subset_compl_right
    have hzero : μ (Metric.closedBall a u) = 0 :=
      le_antisymm (le_trans (measure_mono hsub) (le_of_eq h.ae_mem)) zero_le'
    rw [hzero]
    exact zero_le

/-- Genuine law of total variance for a finite probability mixture with component means `m_i`
and component variances `v_i`: the second central moment `∑ p_i (v_i + m_i^2) - u^2` equals
the mean of component variances plus the variance of component means. -/
theorem finite_mixture_variance {m : ℕ} (p : Fin m → ℝ) (m_i v_i : Fin m → ℝ)
    (_hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : (∑ i, p i) = 1) :
    let u := ∑ i, p i * m_i i
    (∑ i, p i * (v_i i + m_i i ^ 2)) - u ^ 2 =
      (∑ i, p i * v_i i) + (∑ i, p i * (m_i i - u) ^ 2) := by
  dsimp only
  set u := ∑ i, p i * m_i i
  have h1 : (∑ i, p i * (m_i i - u) ^ 2) =
      (∑ i, p i * m_i i ^ 2) - 2 * u * (∑ i, p i * m_i i) + u ^ 2 * (∑ i, p i) := by
    have hterm : ∀ i, p i * (m_i i - u) ^ 2 =
        p i * m_i i ^ 2 - 2 * u * (p i * m_i i) + u ^ 2 * p i := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : (∑ i, p i * (v_i i + m_i i ^ 2)) =
      (∑ i, p i * v_i i) + (∑ i, p i * m_i i ^ 2) := by
    simp_rw [mul_add]
    exact Finset.sum_add_distrib
  rw [h2, h1, hp_sum]
  ring

private def mixVar {m : ℕ} (m_i v_i : Fin m → ℝ) (q : Fin m → ℝ) : ℝ :=
  ∑ i, q i * (v_i i + (m_i i - ∑ j, q j * m_i j) ^ 2)

private lemma continuous_mixVar_line {m : ℕ} (m_i v_i p : Fin m → ℝ) (i₀ i₁ : Fin m) :
    Continuous (fun t : ℝ =>
      mixVar m_i v_i (fun i => p i + t * ((if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0)))) := by
  unfold mixVar
  fun_prop

/-- Barycenter variance-splitting step (Lemma 1.2 proof core): given a finite probability vector
`p` on `Fin m` with mixture variance `V(p) > v'`, where `p` has at least two positive weights,
there exist `θ ∈ (0, 1)` and two probability vectors `p₁, p₂` supported inside `supp p` with
`p = θ • p₁ + (1 - θ) • p₂` such that for each `q ∈ {p₁, p₂}`, either `V(q) = v'` or `q` has
strictly fewer positive weights than `p` (with `V(q) ≥ v'`). -/
theorem barycenter_variance_split {m : ℕ} (m_i v_i : Fin m → ℝ)
    (hv_nonneg : ∀ i, 0 ≤ v_i i)
    (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : (∑ i, p i) = 1)
    (v' : ℝ)
    (hvar_gt : v' < (∑ i, p i * (v_i i + (m_i i - ∑ j, p j * m_i j) ^ 2)))
    (hsupp_ge_two : 2 ≤ (Finset.univ.filter (fun i => 0 < p i)).card) :
    ∃ (θ : ℝ) (p₁ p₂ : Fin m → ℝ),
      0 < θ ∧ θ < 1 ∧
      (∀ i, 0 ≤ p₁ i) ∧ (∑ i, p₁ i) = 1 ∧
      (∀ i, 0 ≤ p₂ i) ∧ (∑ i, p₂ i) = 1 ∧
      (∀ i, p i = 0 → p₁ i = 0 ∧ p₂ i = 0) ∧
      (∀ i, p i = θ * p₁ i + (1 - θ) * p₂ i) ∧
      ((∑ i, p₁ i * (v_i i + (m_i i - ∑ j, p₁ j * m_i j) ^ 2)) = v' ∨
        (v' ≤ (∑ i, p₁ i * (v_i i + (m_i i - ∑ j, p₁ j * m_i j) ^ 2)) ∧
         (Finset.univ.filter (fun i => 0 < p₁ i)).card <
           (Finset.univ.filter (fun i => 0 < p i)).card)) ∧
      ((∑ i, p₂ i * (v_i i + (m_i i - ∑ j, p₂ j * m_i j) ^ 2)) = v' ∨
        (v' ≤ (∑ i, p₂ i * (v_i i + (m_i i - ∑ j, p₂ j * m_i j) ^ 2)) ∧
         (Finset.univ.filter (fun i => 0 < p₂ i)).card <
           (Finset.univ.filter (fun i => 0 < p i)).card)) := by
  have hgt_one : 1 < (Finset.univ.filter (fun i => 0 < p i)).card := by omega
  obtain ⟨i₀, hi₀_mem, i₁, hi₁_mem, hne⟩ := Finset.one_lt_card.mp hgt_one
  have hi₀ := Finset.mem_filter.mp hi₀_mem
  have hi₁ := Finset.mem_filter.mp hi₁_mem
  have hpi₀ : 0 < p i₀ := hi₀.2
  have hpi₁ : 0 < p i₁ := hi₁.2
  let δ : Fin m → ℝ := fun i => (if i = i₀ then (1 : ℝ) else 0) - (if i = i₁ then (1 : ℝ) else 0)
  have hδ_sum : (∑ i : Fin m, δ i) = 0 := by
    dsimp [δ]
    rw [Finset.sum_sub_distrib]
    simp
  have hδ_i₀ : δ i₀ = 1 := by simp [δ, hne]
  have hδ_i₁ : δ i₁ = -1 := by simp [δ, Ne.symm hne]
  have hδ_other : ∀ i, i ≠ i₀ → i ≠ i₁ → δ i = 0 := by
    intro i h0 h1
    simp [δ, h0, h1]
  let q : ℝ → Fin m → ℝ := fun t i => p i + t * δ i
  let f : ℝ → ℝ := fun t => mixVar m_i v_i (q t)
  have hf_cont : Continuous f := continuous_mixVar_line m_i v_i p i₀ i₁
  have hf0 : v' < f 0 := by
    have hq0 : q 0 = p := by ext i; simp [q]
    dsimp [f]
    rw [hq0]
    exact hvar_gt
  have hq_nonneg : ∀ {t : ℝ}, -p i₀ ≤ t → t ≤ p i₁ → ∀ i, 0 ≤ q t i := by
    intro t htl htr i
    by_cases h0 : i = i₀
    · subst h0; dsimp [q]; rw [hδ_i₀]; linarith
    · by_cases h1 : i = i₁
      · subst h1; dsimp [q]; rw [hδ_i₁]; linarith
      · dsimp [q]; rw [hδ_other i h0 h1, mul_zero, add_zero]; exact hp_nonneg i
  have hq_sum : ∀ t : ℝ, (∑ i, q t i) = 1 := by
    intro t
    dsimp [q]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hδ_sum, mul_zero, add_zero, hp_sum]
  have hq_supp_sub : ∀ {t : ℝ}, -p i₀ ≤ t → t ≤ p i₁ → ∀ i, p i = 0 → q t i = 0 := by
    intro t _ _ i hpi
    have h0 : i ≠ i₀ := by intro heq; subst heq; linarith
    have h1 : i ≠ i₁ := by intro heq; subst heq; linarith
    dsimp [q]
    rw [hpi, hδ_other i h0 h1, mul_zero, add_zero]
  have hq_left_card :
      (Finset.univ.filter (fun i => 0 < q (-p i₀) i)).card <
        (Finset.univ.filter (fun i => 0 < p i)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, hi₀_mem, ?_⟩
      rw [Finset.mem_filter]
      intro hmem
      have : q (-p i₀) i₀ = 0 := by dsimp [q]; rw [hδ_i₀]; ring
      linarith [hmem.2]
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      have hpi_eq : p i = 0 := le_antisymm (not_lt.mp hle) (hp_nonneg i)
      have := hq_supp_sub (le_refl _) (by linarith) i hpi_eq
      linarith [hi.2]
  have hq_right_card :
      (Finset.univ.filter (fun i => 0 < q (p i₁) i)).card <
        (Finset.univ.filter (fun i => 0 < p i)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₁, hi₁_mem, ?_⟩
      rw [Finset.mem_filter]
      intro hmem
      have : q (p i₁) i₁ = 0 := by dsimp [q]; rw [hδ_i₁]; ring
      linarith [hmem.2]
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      have hpi_eq : p i = 0 := le_antisymm (not_lt.mp hle) (hp_nonneg i)
      have := hq_supp_sub (by linarith) (le_refl _) i hpi_eq
      linarith [hi.2]
  -- Left endpoint selection in [-p i₀, 0]
  have hleft : ∃ tL : ℝ, -p i₀ ≤ tL ∧ tL < 0 ∧
      (f tL = v' ∨ (v' ≤ f tL ∧
        (Finset.univ.filter (fun i => 0 < q tL i)).card <
          (Finset.univ.filter (fun i => 0 < p i)).card)) := by
    let SL : Set ℝ := {t ∈ Icc (-p i₀) 0 | f t ≤ v'}
    by_cases hSL : SL.Nonempty
    · have hSL_closed : IsClosed SL :=
        isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
      have hSL_bdd : BddAbove SL := ⟨0, fun t ht => ht.1.2⟩
      let tL := sSup SL
      have htL_mem : tL ∈ SL := hSL_closed.csSup_mem hSL hSL_bdd
      have htL_ge : -p i₀ ≤ tL := htL_mem.1.1
      have htL_le0 : tL ≤ 0 := htL_mem.1.2
      have hftL_le : f tL ≤ v' := htL_mem.2
      have htL_lt0 : tL < 0 := lt_of_le_of_ne htL_le0 (by intro heq; rw [heq] at hftL_le; linarith)
      have hftL_eq : f tL = v' := by
        by_contra hneq
        have hlt : f tL < v' := lt_of_le_of_ne hftL_le hneq
        have hivr : v' ∈ f '' Icc tL 0 := by
          apply intermediate_value_Icc (le_of_lt htL_lt0) hf_cont.continuousOn
          exact ⟨le_of_lt hlt, le_of_lt hf0⟩
        obtain ⟨s, ⟨hs1, hs2⟩, hfs⟩ := hivr
        have hs_mem : s ∈ SL := ⟨⟨le_trans htL_ge hs1, hs2⟩, le_of_eq hfs⟩
        have hs_le : s ≤ tL := le_csSup hSL_bdd hs_mem
        have hs_eq : s = tL := le_antisymm hs_le hs1
        rw [hs_eq] at hfs
        exact hneq hfs
      exact ⟨tL, htL_ge, htL_lt0, Or.inl hftL_eq⟩
    · refine ⟨-p i₀, le_refl _, by linarith, Or.inr ⟨?_, hq_left_card⟩⟩
      by_contra hlt
      push_neg at hlt
      exact hSL ⟨-p i₀, ⟨le_refl _, by linarith⟩, le_of_lt hlt⟩
  -- Right endpoint selection in [0, p i₁]
  have hright : ∃ tR : ℝ, 0 < tR ∧ tR ≤ p i₁ ∧
      (f tR = v' ∨ (v' ≤ f tR ∧
        (Finset.univ.filter (fun i => 0 < q tR i)).card <
          (Finset.univ.filter (fun i => 0 < p i)).card)) := by
    let SR : Set ℝ := {t ∈ Icc 0 (p i₁) | f t ≤ v'}
    by_cases hSR : SR.Nonempty
    · have hSR_closed : IsClosed SR :=
        isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
      have hSR_bdd : BddBelow SR := ⟨0, fun t ht => ht.1.1⟩
      let tR := sInf SR
      have htR_mem : tR ∈ SR := hSR_closed.csInf_mem hSR hSR_bdd
      have htR_ge0 : 0 ≤ tR := htR_mem.1.1
      have htR_le : tR ≤ p i₁ := htR_mem.1.2
      have hftR_le : f tR ≤ v' := htR_mem.2
      have htR_gt0 : 0 < tR := lt_of_le_of_ne htR_ge0 (by intro heq; rw [← heq] at hftR_le; linarith)
      have hftR_eq : f tR = v' := by
        by_contra hneq
        have hlt : f tR < v' := lt_of_le_of_ne hftR_le hneq
        have hivr : v' ∈ f '' Icc 0 tR := by
          apply intermediate_value_Icc' (le_of_lt htR_gt0) hf_cont.continuousOn
          exact ⟨le_of_lt hlt, le_of_lt hf0⟩
        obtain ⟨s, ⟨hs1, hs2⟩, hfs⟩ := hivr
        have hs_mem : s ∈ SR := ⟨⟨hs1, le_trans hs2 htR_le⟩, le_of_eq hfs⟩
        have hs_ge : tR ≤ s := csInf_le hSR_bdd hs_mem
        have hs_eq : s = tR := le_antisymm hs2 hs_ge
        rw [hs_eq] at hfs
        exact hneq hfs
      exact ⟨tR, htR_gt0, htR_le, Or.inl hftR_eq⟩
    · refine ⟨p i₁, hpi₁, le_refl _, Or.inr ⟨?_, hq_right_card⟩⟩
      by_contra hlt
      push_neg at hlt
      exact hSR ⟨p i₁, ⟨le_of_lt hpi₁, le_refl _⟩, le_of_lt hlt⟩
  obtain ⟨tL, htL_ge, htL_lt0, htL_cond⟩ := hleft
  obtain ⟨tR, htR_gt0, htR_le, htR_cond⟩ := hright
  let θ : ℝ := tR / (tR - tL)
  have hdenom : 0 < tR - tL := by linarith
  have hθ0 : 0 < θ := div_pos htR_gt0 hdenom
  have hθ1 : θ < 1 := (div_lt_one hdenom).mpr (by linarith)
  refine ⟨θ, q tL, q tR, hθ0, hθ1,
    hq_nonneg htL_ge (le_trans (le_of_lt htL_lt0) (le_of_lt hpi₁)), hq_sum tL,
    hq_nonneg (le_trans (by linarith) (le_of_lt htR_gt0)) htR_le, hq_sum tR,
    fun i hpi => ⟨hq_supp_sub htL_ge (by linarith) i hpi,
                  hq_supp_sub (by linarith) htR_le i hpi⟩,
    ?_, htL_cond, htR_cond⟩
  intro i
  dsimp [q, θ]
  have hne_d : tR - tL ≠ 0 := ne_of_gt hdenom
  field_simp [hne_d]
  ring

private lemma integrableOn_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ x ∂μ, |x| ≤ R) :
    Integrable (fun x : ℝ => x) μ ∧ Integrable (fun x : ℝ => x ^ 2) μ := by
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have h1 : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.mono' (integrable_const (max R 0)) measurable_id.aestronglyMeasurable ?_
    filter_upwards [hR] with x hx
    rw [Real.norm_eq_abs]
    exact le_trans hx (le_max_left R 0)
  have h2 : Integrable (fun x : ℝ => x ^ 2) μ := by
    refine Integrable.mono' (integrable_const ((max R 0) ^ 2))
      (measurable_id.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hR] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (le_trans hx (le_max_left R 0)) 2
  exact ⟨h1, h2⟩

private lemma integral_finset_sum_smul_measure {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (ν : ι → Measure ℝ)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    (∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (a i) • ν i)) =
      ∑ i ∈ s, a i * ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have hj_nn : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
      have hs_nn : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have hfj : Integrable f (ν j) := hf j (Finset.mem_insert_self j s)
      have hfs : ∀ i ∈ s, Integrable f (ν i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h_int_j : Integrable f (ENNReal.ofReal (a j) • ν j) :=
        hfj.smul_measure ENNReal.ofReal_ne_top
      have h_int_s : Integrable f (∑ i ∈ s, ENNReal.ofReal (a i) • ν i) := by
        clear hj hfj hj_nn ha hf ih
        induction s using Finset.induction_on with
        | empty => simp [integrable_zero_measure]
        | @insert i t hi iht =>
            rw [Finset.sum_insert hi]
            exact ((hfs i (Finset.mem_insert_self i t)).smul_measure ENNReal.ofReal_ne_top).add_measure
              (iht (fun k hk => hs_nn k (Finset.mem_insert_of_mem hk))
                   (fun k hk => hfs k (Finset.mem_insert_of_mem hk)))
      rw [integral_add_measure h_int_j h_int_s, integral_smul_measure,
        ENNReal.toReal_ofReal hj_nn, smul_eq_mul, ih hs_nn hfs]

/-- Lemma 1.2 (increment properties): for any `VarianceLevelDisintegration μV lam C` with
`0 < lam`, `0 ≤ C`, and compactly supported `μV`, at every level `k` and positive-weight parent
history `p`, the next conditional mean increment `U_{k+1} - U_k` has conditional mean `0`,
conditional variance `(3/4) * lam^2 * 4^{-k}`, and magnitude at most `2 * C * √(lam^2 * 4^{-k})`. -/
theorem variance_level_increment_moments {μV : Measure ℝ} {lam C : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C)
    (D : VarianceLevelDisintegration μV lam C)
    (hsupp : ∃ R : ℝ, ∀ k i, 0 < D.weight k i → ∀ᵐ x ∂(D.condLaw k i), |x| ≤ R)
    (k : ℕ) (p : Fin (D.m k)) (hp : 0 < D.weight k p) :
    let children := Finset.univ.filter (fun c : Fin (D.m (k + 1)) => D.parent k c = p)
    let σk := lam ^ 2 * ((4 : ℝ)⁻¹) ^ k
    (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
        (D.condMean (k + 1) c - D.condMean k p)) = 0 ∧
    (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
        (D.condMean (k + 1) c - D.condMean k p) ^ 2) = (3 / 4 : ℝ) * σk ∧
    (∀ c ∈ children, 0 < D.weight (k + 1) c →
      |D.condMean (k + 1) c - D.condMean k p| ≤ 2 * C * Real.sqrt σk) := by
  classical
  dsimp only
  set children := Finset.univ.filter (fun c : Fin (D.m (k + 1)) => D.parent k c = p)
  set σk := lam ^ 2 * ((4 : ℝ)⁻¹) ^ k
  obtain ⟨R, hR⟩ := hsupp
  haveI hprob_p : IsProbabilityMeasure (D.condLaw k p) := D.condLaw_prob k p
  haveI hprob_c : ∀ c, IsProbabilityMeasure (D.condLaw (k + 1) c) := D.condLaw_prob (k + 1)
  have hpos_sub : children.filter (fun c => 0 < D.weight (k + 1) c) ⊆ children :=
    Finset.filter_subset _ _
  let posC := children.filter (fun c => 0 < D.weight (k + 1) c)
  have hchildren_eq : Finset.univ.filter (fun c => D.parent k c = p) = children := rfl
  have hsum_posC_measure :
      (∑ c ∈ posC, ENNReal.ofReal (D.weight (k + 1) c) • D.condLaw (k + 1) c) =
        ENNReal.ofReal (D.weight k p) • D.condLaw k p := by
    rw [← D.disint_refine k p, hchildren_eq]
    apply Finset.sum_subset hpos_sub
    intro c hc hnot
    rw [Finset.mem_filter] at hnot
    have hle : D.weight (k + 1) c ≤ 0 := not_lt.mp (fun hlt => hnot ⟨hc, hlt⟩)
    have heq0 : D.weight (k + 1) c = 0 := le_antisymm hle (D.weight_nonneg (k + 1) c)
    simp [heq0]
  have hsum_posC_weight :
      (∑ c ∈ posC, D.weight (k + 1) c) = D.weight k p := by
    rw [← D.weight_refine k p, hchildren_eq]
    apply Finset.sum_subset hpos_sub
    intro c hc hnot
    rw [Finset.mem_filter] at hnot
    have hle : D.weight (k + 1) c ≤ 0 := not_lt.mp (fun hlt => hnot ⟨hc, hlt⟩)
    exact le_antisymm hle (D.weight_nonneg (k + 1) c)
  -- First moment identity: ∑_{c ∈ posC} w_{k+1,c} * U_{k+1,c} = w_{k,p} * U_{k,p}
  have hmean_sum :
      (∑ c ∈ posC, D.weight (k + 1) c * D.condMean (k + 1) c) =
        D.weight k p * D.condMean k p := by
    have hint_c : ∀ c ∈ posC, Integrable (fun x : ℝ => x) (D.condLaw (k + 1) c) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      exact (integrableOn_of_ae_abs_le (hR (k + 1) c hc.2)).1
    have lhs_eq :=
      integral_finset_sum_smul_measure posC (D.weight (k + 1))
        (fun c _ => D.weight_nonneg (k + 1) c) (D.condLaw (k + 1)) hint_c
    rw [hsum_posC_measure, integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hp),
      smul_eq_mul, ← D.condMean_eq k p] at lhs_eq
    rw [lhs_eq]
    apply Finset.sum_congr rfl
    intro c _
    rw [D.condMean_eq (k + 1) c]
  -- Conditional mean of increment = 0
  have hpart1 :
      (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
          (D.condMean (k + 1) c - D.condMean k p)) = 0 := by
    have hsub_eq :
        (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
            (D.condMean (k + 1) c - D.condMean k p)) =
        (∑ c ∈ posC, (D.weight (k + 1) c / D.weight k p) *
            (D.condMean (k + 1) c - D.condMean k p)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnot
      rw [Finset.mem_filter] at hnot
      have hle : D.weight (k + 1) c ≤ 0 := not_lt.mp (fun hlt => hnot ⟨hc, hlt⟩)
      have heq0 : D.weight (k + 1) c = 0 := le_antisymm hle (D.weight_nonneg (k + 1) c)
      simp [heq0]
    rw [hsub_eq]
    have hne : D.weight k p ≠ 0 := ne_of_gt hp
    calc
      (∑ c ∈ posC, (D.weight (k + 1) c / D.weight k p) *
          (D.condMean (k + 1) c - D.condMean k p))
          = (1 / D.weight k p) *
              ((∑ c ∈ posC, D.weight (k + 1) c * D.condMean (k + 1) c) -
                (∑ c ∈ posC, D.weight (k + 1) c) * D.condMean k p) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro c _
              ring
      _ = (1 / D.weight k p) * (D.weight k p * D.condMean k p - D.weight k p * D.condMean k p) := by
              rw [hmean_sum, hsum_posC_weight]
      _ = 0 := by ring
  -- Second moment / variance decomposition for (x - U_{k,p})^2
  have hpart2 :
      (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
          (D.condMean (k + 1) c - D.condMean k p) ^ 2) = (3 / 4 : ℝ) * σk := by
    let g : ℝ → ℝ := fun x => (x - D.condMean k p) ^ 2
    have hint_g : ∀ c ∈ posC, Integrable g (D.condLaw (k + 1) c) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hi1, hi2⟩ := integrableOn_of_ae_abs_le (hR (k + 1) c hc.2)
      have heq_g : g = fun x => x ^ 2 - 2 * D.condMean k p * x + (D.condMean k p) ^ 2 := by
        ext x; dsimp [g]; ring
      rw [heq_g]
      exact (hi2.sub (hi1.const_mul _)).add (integrable_const _)
    have hg_child : ∀ c ∈ posC,
        (∫ x, g x ∂(D.condLaw (k + 1) c)) =
          lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1) + (D.condMean (k + 1) c - D.condMean k p) ^ 2 := by
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hi1, hi2⟩ := integrableOn_of_ae_abs_le (hR (k + 1) c hc.2)
      have hlin : Integrable (fun x : ℝ => x - D.condMean (k + 1) c) (D.condLaw (k + 1) c) :=
        hi1.sub (integrable_const _)
      have hsq : Integrable (fun x : ℝ => (x - D.condMean (k + 1) c) ^ 2) (D.condLaw (k + 1) c) := by
        have heq_sq : (fun x : ℝ => (x - D.condMean (k + 1) c) ^ 2) =
            fun x => x ^ 2 - 2 * D.condMean (k + 1) c * x + (D.condMean (k + 1) c) ^ 2 := by
          ext x; ring
        rw [heq_sq]
        exact (hi2.sub (hi1.const_mul _)).add (integrable_const _)
      let Δ := D.condMean (k + 1) c - D.condMean k p
      have hdecomp : ∀ x : ℝ, g x =
          ((x - D.condMean (k + 1) c) ^ 2 + 2 * Δ * (x - D.condMean (k + 1) c)) + Δ ^ 2 := by
        intro x; dsimp [g, Δ]; ring
      have hlin_zero : (∫ x, (x - D.condMean (k + 1) c) ∂(D.condLaw (k + 1) c)) = 0 := by
        rw [integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul,
          ← D.condMean_eq (k + 1) c, sub_self]
      have hmid : Integrable (fun x : ℝ => 2 * Δ * (x - D.condMean (k + 1) c))
          (D.condLaw (k + 1) c) := hlin.const_mul (2 * Δ)
      have hleft_int : Integrable (fun x : ℝ =>
          (x - D.condMean (k + 1) c) ^ 2 + 2 * Δ * (x - D.condMean (k + 1) c))
          (D.condLaw (k + 1) c) := hsq.add hmid
      calc
        (∫ x, g x ∂(D.condLaw (k + 1) c))
            = ∫ x, (((x - D.condMean (k + 1) c) ^ 2 + 2 * Δ * (x - D.condMean (k + 1) c)) + Δ ^ 2)
                ∂(D.condLaw (k + 1) c) := by
              congr 1; ext x; exact hdecomp x
        _ = (∫ x, ((x - D.condMean (k + 1) c) ^ 2 + 2 * Δ * (x - D.condMean (k + 1) c))
              ∂(D.condLaw (k + 1) c)) +
            (∫ _, Δ ^ 2 ∂(D.condLaw (k + 1) c)) :=
              integral_add hleft_int (integrable_const _)
        _ = (∫ x, (x - D.condMean (k + 1) c) ^ 2 ∂(D.condLaw (k + 1) c)) +
            (∫ x, 2 * Δ * (x - D.condMean (k + 1) c) ∂(D.condLaw (k + 1) c)) +
            (∫ _, Δ ^ 2 ∂(D.condLaw (k + 1) c)) := by
              rw [integral_add hsq hmid]
        _ = lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1) + (D.condMean (k + 1) c - D.condMean k p) ^ 2 := by
              rw [integral_const_mul, hlin_zero, mul_zero, add_zero, integral_const,
                probReal_univ, one_smul, D.condVar_eq (k + 1) c hc.2]
    have htotal_var :=
      integral_finset_sum_smul_measure posC (D.weight (k + 1))
        (fun c _ => D.weight_nonneg (k + 1) c) (D.condLaw (k + 1)) hint_g
    rw [hsum_posC_measure, integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hp),
      smul_eq_mul, D.condVar_eq k p hp] at htotal_var
    have hrhs_eq :
        (∑ c ∈ posC, D.weight (k + 1) c * ∫ x, g x ∂(D.condLaw (k + 1) c)) =
          D.weight k p * (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) +
            ∑ c ∈ posC, D.weight (k + 1) c * (D.condMean (k + 1) c - D.condMean k p) ^ 2 := by
      calc
        (∑ c ∈ posC, D.weight (k + 1) c * ∫ x, g x ∂(D.condLaw (k + 1) c))
            = ∑ c ∈ posC, (D.weight (k + 1) c * (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) +
                D.weight (k + 1) c * (D.condMean (k + 1) c - D.condMean k p) ^ 2) := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [hg_child c hc, mul_add]
        _ = (∑ c ∈ posC, D.weight (k + 1) c) * (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) +
              ∑ c ∈ posC, D.weight (k + 1) c * (D.condMean (k + 1) c - D.condMean k p) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = D.weight k p * (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) +
              ∑ c ∈ posC, D.weight (k + 1) c * (D.condMean (k + 1) c - D.condMean k p) ^ 2 := by
              rw [hsum_posC_weight]
    rw [hrhs_eq] at htotal_var
    have hsub_eq :
        (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
            (D.condMean (k + 1) c - D.condMean k p) ^ 2) =
        (∑ c ∈ posC, (D.weight (k + 1) c / D.weight k p) *
            (D.condMean (k + 1) c - D.condMean k p) ^ 2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnot
      rw [Finset.mem_filter] at hnot
      have hle : D.weight (k + 1) c ≤ 0 := not_lt.mp (fun hlt => hnot ⟨hc, hlt⟩)
      have heq0 : D.weight (k + 1) c = 0 := le_antisymm hle (D.weight_nonneg (k + 1) c)
      simp [heq0]
    rw [hsub_eq]
    have hdiv_pull :
        (∑ c ∈ posC, (D.weight (k + 1) c / D.weight k p) *
            (D.condMean (k + 1) c - D.condMean k p) ^ 2) =
          (∑ c ∈ posC, D.weight (k + 1) c *
            (D.condMean (k + 1) c - D.condMean k p) ^ 2) / D.weight k p := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [hdiv_pull]
    have hsum_val :
        (∑ c ∈ posC, D.weight (k + 1) c * (D.condMean (k + 1) c - D.condMean k p) ^ 2) =
          D.weight k p * ((3 / 4 : ℝ) * σk) := by
      have htv : D.weight k p * (lam ^ 2 * ((4 : ℝ)⁻¹) ^ k) =
          D.weight k p * (lam ^ 2 * (((4 : ℝ)⁻¹) * ((4 : ℝ)⁻¹) ^ k)) +
            ∑ c ∈ posC, D.weight (k + 1) c * (D.condMean (k + 1) c - D.condMean k p) ^ 2 := by
        simpa [pow_succ'] using htotal_var
      dsimp [σk]
      linarith
    rw [hsum_val, mul_div_cancel_left₀ _ (ne_of_gt hp)]
  -- Uniform increment bound: |U_{k+1,c} - U_{k,p}| ≤ 2 * C * √σk
  have hpart3 : ∀ c ∈ children, 0 < D.weight (k + 1) c →
      |D.condMean (k + 1) c - D.condMean k p| ≤ 2 * C * Real.sqrt σk := by
    intro c hc hwc
    have hc_pos : c ∈ posC := Finset.mem_filter.mpr ⟨hc, hwc⟩
    have hae_p : ∀ᵐ x ∂(D.condLaw k p), |x - D.condMean k p| ≤ C * Real.sqrt σk :=
      D.residual_bound k p hp
    have hae_p_on_c : ∀ᵐ x ∂(D.condLaw (k + 1) c), |x - D.condMean k p| ≤ C * Real.sqrt σk := by
      rw [ae_iff] at hae_p ⊢
      let E : Set ℝ := {x | ¬ |x - D.condMean k p| ≤ C * Real.sqrt σk}
      have hle_meas :
          (ENNReal.ofReal (D.weight (k + 1) c) • D.condLaw (k + 1) c) E ≤
            (ENNReal.ofReal (D.weight k p) • D.condLaw k p) E := by
        rw [← hsum_posC_measure, Measure.finset_sum_apply]
        exact Finset.single_le_sum
          (f := fun c' => (ENNReal.ofReal (D.weight (k + 1) c') • D.condLaw (k + 1) c') E)
          (fun _ _ => zero_le') hc_pos
      have hEp : (ENNReal.ofReal (D.weight k p) • D.condLaw k p) E = 0 := by
        rw [Measure.smul_apply, smul_eq_mul]
        have hE0 : (D.condLaw k p) E = 0 := hae_p
        rw [hE0, mul_zero]
      have hEc : (ENNReal.ofReal (D.weight (k + 1) c) • D.condLaw (k + 1) c) E = 0 :=
        le_antisymm (le_trans hle_meas (le_of_eq hEp)) zero_le'
      simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hEc
      have hofReal_ne : ENNReal.ofReal (D.weight (k + 1) c) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr hwc)
      exact hEc.resolve_left hofReal_ne
    have hae_c : ∀ᵐ x ∂(D.condLaw (k + 1) c),
        |x - D.condMean (k + 1) c| ≤ C * Real.sqrt (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) :=
      D.residual_bound (k + 1) c hwc
    have hae_both : ∀ᵐ x ∂(D.condLaw (k + 1) c),
        |x - D.condMean k p| ≤ C * Real.sqrt σk ∧
        |x - D.condMean (k + 1) c| ≤ C * Real.sqrt (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) :=
      hae_p_on_c.and hae_c
    have hne_zero : (D.condLaw (k + 1) c) ≠ 0 := IsProbabilityMeasure.ne_zero (D.condLaw (k + 1) c)
    obtain ⟨x, hx1, hx2⟩ := hae_both.exists
    have hσ_le : Real.sqrt (lam ^ 2 * ((4 : ℝ)⁻¹) ^ (k + 1)) ≤ Real.sqrt σk := by
      apply Real.sqrt_le_sqrt
      have hpow : ((4 : ℝ)⁻¹) ^ (k + 1) ≤ ((4 : ℝ)⁻¹) ^ k := by
        rw [pow_succ']
        have hnn : 0 ≤ ((4 : ℝ)⁻¹) ^ k := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg lam)
    have hx2' : |x - D.condMean (k + 1) c| ≤ C * Real.sqrt σk :=
      le_trans hx2 (mul_le_mul_of_nonneg_left hσ_le hC)
    calc
      |D.condMean (k + 1) c - D.condMean k p|
          = |(x - D.condMean k p) - (x - D.condMean (k + 1) c)| := by ring_nf
      _ ≤ |x - D.condMean k p| + |x - D.condMean (k + 1) c| := abs_sub _ _
      _ ≤ C * Real.sqrt σk + C * Real.sqrt σk := add_le_add hx1 hx2'
      _ = 2 * C * Real.sqrt σk := by ring
  exact ⟨hpart1, hpart2, hpart3⟩

private lemma map_finset_sum_smul {ι : Type*} (s : Finset ι)
    (a : ι → ℝ≥0∞) (ν : ι → Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∑ i ∈ s, a i • ν i).map f = ∑ i ∈ s, a i • (ν i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, ih]

private lemma condLaw_le_root {μ : Measure ℝ} {lam C : ℝ}
    (D : VarianceLevelDisintegration μ lam C) :
    ∀ k (i : Fin (D.m k)),
      ENNReal.ofReal (D.weight k i) • D.condLaw k i ≤ μ := by
  intro k
  induction k with
  | zero =>
      intro i
      rw [D.disint_zero i]
      have hw : D.weight 0 i ≤ 1 := by
        rw [← D.weight_sum_one 0]
        exact Finset.single_le_sum (fun j _ => D.weight_nonneg 0 j) (Finset.mem_univ i)
      calc
        ENNReal.ofReal (D.weight 0 i) • μ
            ≤ (1 : ℝ≥0∞) • μ := by
              intro s
              simp only [Measure.smul_apply, smul_eq_mul, one_mul]
              have h1 : ENNReal.ofReal (D.weight 0 i) ≤ 1 := by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal hw
              calc
                ENNReal.ofReal (D.weight 0 i) * μ s ≤ 1 * μ s :=
                  mul_le_mul_of_nonneg_right h1 zero_le'
                _ = μ s := one_mul _
        _ = μ := one_smul _ _
  | succ k ih =>
      intro c
      let p := D.parent k c
      have hmem : c ∈ Finset.univ.filter (fun c' => D.parent k c' = p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩
      have hle_parent :
          ENNReal.ofReal (D.weight (k + 1) c) • D.condLaw (k + 1) c ≤
            ENNReal.ofReal (D.weight k p) • D.condLaw k p := by
        intro s
        rw [← D.disint_refine k p, Measure.finset_sum_apply]
        exact Finset.single_le_sum
          (f := fun c' => (ENNReal.ofReal (D.weight (k + 1) c') • D.condLaw (k + 1) c') s)
          (fun _ _ => zero_le') hmem
      exact le_trans hle_parent (ih p)

private lemma ae_condLaw_of_ae_root {μ : Measure ℝ} {lam C : ℝ}
    (D : VarianceLevelDisintegration μ lam C) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂μ, P x) {k : ℕ} {i : Fin (D.m k)} (hi : 0 < D.weight k i) :
    ∀ᵐ x ∂(D.condLaw k i), P x := by
  rw [ae_iff] at hP ⊢
  let E : Set ℝ := {x | ¬ P x}
  have hle := condLaw_le_root D k i E
  have hμE : μ E = 0 := hP
  rw [hμE] at hle
  have h0 : (ENNReal.ofReal (D.weight k i) • D.condLaw k i) E = 0 :=
    le_antisymm hle zero_le'
  simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (ne_of_gt (ENNReal.ofReal_pos.mpr hi))

lemma scale_varianceLevelDisintegration {μ : Measure ℝ} {C lam : ℝ}
    [IsProbabilityMeasure μ]
    (hlam : 0 < lam)
    (D : VarianceLevelDisintegration μ 1 C) :
    Nonempty (VarianceLevelDisintegration (μ.map (fun x : ℝ => lam * x)) lam C) := by
  have hf_meas : Measurable (fun x : ℝ => lam * x) := measurable_const.mul measurable_id
  refine ⟨{
    m := D.m
    m_zero := D.m_zero
    parent := D.parent
    weight := D.weight
    weight_nonneg := D.weight_nonneg
    weight_sum_one := D.weight_sum_one
    weight_refine := D.weight_refine
    condLaw := fun k i => (D.condLaw k i).map (fun x : ℝ => lam * x)
    condLaw_prob := fun k i => by
      haveI := D.condLaw_prob k i
      exact ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    disint_zero := fun i => by
      rw [D.disint_zero i]
    disint_refine := fun k p => by
      rw [← map_finset_sum_smul _ _ _ hf_meas, D.disint_refine k p,
        Measure.map_smul _ hf_meas.aemeasurable]
    condMean := fun k i => ∫ x : ℝ, x ∂((D.condLaw k i).map (fun x : ℝ => lam * x))
    condMean_eq := fun _ _ => rfl
    condVar_eq := fun k i hi => by
      haveI := D.condLaw_prob k i
      have hmean_scale :
          (∫ x : ℝ, x ∂((D.condLaw k i).map (fun x : ℝ => lam * x))) =
            lam * D.condMean k i := by
        have hmap := integral_map (μ := D.condLaw k i) (φ := fun x : ℝ => lam * x)
          hf_meas.aemeasurable (f := fun y : ℝ => y) measurable_id.aestronglyMeasurable
        rw [hmap, integral_const_mul, ← D.condMean_eq k i]
      rw [hmean_scale]
      have hmeas_g : Measurable (fun y : ℝ => (y - lam * D.condMean k i) ^ 2) :=
        (measurable_id.sub measurable_const).pow_const 2
      have hmap_g := integral_map (μ := D.condLaw k i) (φ := fun x : ℝ => lam * x)
        hf_meas.aemeasurable (f := fun y : ℝ => (y - lam * D.condMean k i) ^ 2)
        hmeas_g.aestronglyMeasurable
      rw [hmap_g]
      have hpull : (fun x : ℝ => (lam * x - lam * D.condMean k i) ^ 2) =
          fun x : ℝ => lam ^ 2 * (x - D.condMean k i) ^ 2 := by
        ext x; ring
      rw [hpull, integral_const_mul, D.condVar_eq k i hi]
      ring
    residual_bound := fun k i hi => by
      haveI := D.condLaw_prob k i
      have hmean_scale :
          (∫ x : ℝ, x ∂((D.condLaw k i).map (fun x : ℝ => lam * x))) =
            lam * D.condMean k i := by
        have hmap := integral_map (μ := D.condLaw k i) (φ := fun x : ℝ => lam * x)
          hf_meas.aemeasurable (f := fun y : ℝ => y) measurable_id.aestronglyMeasurable
        rw [hmap, integral_const_mul, ← D.condMean_eq k i]
      rw [hmean_scale]
      have hmeas_set : MeasurableSet
          {y : ℝ | |y - lam * D.condMean k i| ≤ C * Real.sqrt (lam ^ 2 * ((4 : ℝ)⁻¹) ^ k)} := by
        apply isClosed_le _ continuous_const |>.measurableSet
        exact (continuous_id.sub continuous_const).abs
      rw [ae_map_iff hf_meas.aemeasurable hmeas_set]
      have hae1 := D.residual_bound k i hi
      filter_upwards [hae1] with x hx
      have h1 : |lam * x - lam * D.condMean k i| = lam * |x - D.condMean k i| := by
        rw [← mul_sub, abs_mul, abs_of_pos hlam]
      have h2 : Real.sqrt (lam ^ 2 * ((4 : ℝ)⁻¹) ^ k) =
          lam * Real.sqrt (1 ^ 2 * ((4 : ℝ)⁻¹) ^ k) := by
        rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam), one_pow, one_mul]
      rw [h1, h2]
      calc
        lam * |x - D.condMean k i|
            ≤ lam * (C * Real.sqrt (1 ^ 2 * ((4 : ℝ)⁻¹) ^ k)) :=
              mul_le_mul_of_nonneg_left hx (le_of_lt hlam)
        _ = C * (lam * Real.sqrt (1 ^ 2 * ((4 : ℝ)⁻¹) ^ k)) := by ring
  }⟩

end AndersonRandomWaves
