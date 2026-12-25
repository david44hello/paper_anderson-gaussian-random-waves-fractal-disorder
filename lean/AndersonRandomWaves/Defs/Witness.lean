-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concrete Non-Vacuity Witnesses

Proves that `FractalDisorderLaw` and `HasFrostmanBound` are non-vacuous on explicit concrete
probability measures on `ℝ` (the standardized uniform law on `[-√3, √3]`, which has compact
uniformly perfect support, is doubling, has mean 0, variance 1, and satisfies a Frostman bound).
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Set
open scoped ENNReal

/-- Standardized uniform probability measure on `[-√3, √3]`. -/
noncomputable def uniformStdMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.sqrt 3)) •
    volume.restrict (Icc (-Real.sqrt 3) (Real.sqrt 3))

lemma uniformStdMeasure_isProb : IsProbabilityMeasure uniformStdMeasure := by
  constructor
  rw [uniformStdMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsub : Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 := by ring
  rw [hsub, ← ENNReal.ofReal_mul (by positivity)]
  have hmul : 1 / (2 * Real.sqrt 3) * (2 * Real.sqrt 3) = 1 := by
    field_simp [hsq.ne']
  rw [hmul, ENNReal.ofReal_one]

lemma uniformStd_isUniformlyPerfect :
    IsUniformlyPerfect (Icc (-Real.sqrt 3) (Real.sqrt 3)) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x hx r hr hdiam
  have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd : Metric.diam (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 2 * Real.sqrt 3 := by
    rw [Real.diam_Icc (by linarith)]
    ring
  rw [hd] at hdiam
  have hx1 : -Real.sqrt 3 ≤ x := hx.1
  have hx2 : x ≤ Real.sqrt 3 := hx.2
  by_cases hpos : x + (1 / 2 : ℝ) * r ≤ Real.sqrt 3
  · refine ⟨x + (1 / 2 : ℝ) * r, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      rw [show x + (1 / 2 : ℝ) * r - x = (1 / 2 : ℝ) * r by ring, abs_of_pos (by linarith)]
      linarith
    · rw [Metric.mem_ball, Real.dist_eq]
      rw [show x + (1 / 2 : ℝ) * r - x = (1 / 2 : ℝ) * r by ring, abs_of_pos (by linarith)]
      linarith
    · linarith
    · exact hpos
  · push Not at hpos
    refine ⟨x - (1 / 2 : ℝ) * r, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      rw [show x - (1 / 2 : ℝ) * r - x = -((1 / 2 : ℝ) * r) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · rw [Metric.mem_ball, Real.dist_eq]
      rw [show x - (1 / 2 : ℝ) * r - x = -((1 / 2 : ℝ) * r) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · linarith
    · linarith

lemma uniformStd_isDoubling :
    IsDoublingOn uniformStdMeasure (Icc (-Real.sqrt 3) (Real.sqrt 3)) 4 := by
  refine ⟨by norm_num, ?_⟩
  intro x hx r hr
  have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [uniformStdMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal 4), mul_assoc]
  gcongr
  -- Show volume(B(x, 2r) ∩ S) ≤ 4 * volume(B(x, r) ∩ S)
  -- Since B(x, 2r) has measure 4r, and S ∩ B(x, r) contains an interval of length ≥ min(r, √3):
  have hleft : volume (Metric.ball x (2 * r) ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) ≤
      ENNReal.ofReal (min (4 * r) (2 * Real.sqrt 3)) := by
    rcases le_total (4 * r) (2 * Real.sqrt 3) with hmin | hmin
    · rw [min_eq_left hmin]
      calc volume (Metric.ball x (2 * r) ∩ Icc (-Real.sqrt 3) (Real.sqrt 3))
          ≤ volume (Metric.ball x (2 * r)) := measure_mono inter_subset_left
        _ = ENNReal.ofReal (2 * (2 * r)) := by rw [Real.volume_ball]
        _ = ENNReal.ofReal (4 * r) := by ring_nf
    · rw [min_eq_right hmin]
      calc volume (Metric.ball x (2 * r) ∩ Icc (-Real.sqrt 3) (Real.sqrt 3))
          ≤ volume (Icc (-Real.sqrt 3) (Real.sqrt 3)) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (2 * Real.sqrt 3) := by rw [Real.volume_Icc]; ring_nf
  have hright : ENNReal.ofReal (min r (Real.sqrt 3)) ≤
      volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) := by
    by_cases hx0 : 0 ≤ x
    · have hsub : Ioo (x - min r (Real.sqrt 3)) x ⊆
          Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
        intro y hy
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · have := min_le_left r (Real.sqrt 3); linarith [hy.1]
          · linarith [hy.2]
        · have := min_le_right r (Real.sqrt 3); linarith [hy.1]
        · linarith [hy.2, hx.2]
      calc ENNReal.ofReal (min r (Real.sqrt 3))
          = volume (Ioo (x - min r (Real.sqrt 3)) x) := by
              rw [Real.volume_Ioo]; ring_nf
        _ ≤ volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) :=
              measure_mono hsub
    · push Not at hx0
      have hsub : Ioo x (x + min r (Real.sqrt 3)) ⊆
          Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
        intro y hy
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith [hy.1]
          · have := min_le_left r (Real.sqrt 3); linarith [hy.2]
        · linarith [hy.1, hx.1]
        · have := min_le_right r (Real.sqrt 3); linarith [hy.2]
      calc ENNReal.ofReal (min r (Real.sqrt 3))
          = volume (Ioo x (x + min r (Real.sqrt 3))) := by
              rw [Real.volume_Ioo]; ring_nf
        _ ≤ volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) :=
              measure_mono hsub
  calc volume (Metric.ball x (2 * r) ∩ Icc (-Real.sqrt 3) (Real.sqrt 3))
      ≤ ENNReal.ofReal (min (4 * r) (2 * Real.sqrt 3)) := hleft
    _ ≤ ENNReal.ofReal (4 * min r (Real.sqrt 3)) := by
        apply ENNReal.ofReal_le_ofReal
        rcases le_total r (Real.sqrt 3) with h | h
        · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by linarith)
        · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by linarith)
    _ = ENNReal.ofReal 4 * ENNReal.ofReal (min r (Real.sqrt 3)) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal 4 * volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) := by
        gcongr

/-- Concrete witness that `FractalDisorderLaw` is satisfiable (non-vacuous). -/
theorem uniformStd_fractalDisorderLaw :
    FractalDisorderLaw uniformStdMeasure (Icc (-Real.sqrt 3) (Real.sqrt 3)) := by
  have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine
    { prob := uniformStdMeasure_isProb
      compact_supp := isCompact_Icc
      diam_pos := by rw [Real.diam_Icc (by linarith)]; linarith
      ae_mem := by
        simp only [uniformStdMeasure, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]
      pos_on_supp := by
        intro x hx r hr
        simp only [uniformStdMeasure, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply measurableSet_ball]
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
        have hpos : (0 : ℝ) < min r (Real.sqrt 3) := lt_min hr hsq
        have hle : ENNReal.ofReal (min r (Real.sqrt 3)) ≤
            volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) := by
          by_cases hx0 : 0 ≤ x
          · have hsub : Ioo (x - min r (Real.sqrt 3)) x ⊆
                Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
              intro y hy
              refine ⟨?_, ?_, ?_⟩
              · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hy.1, min_le_left r (Real.sqrt 3)], by linarith [hy.2]⟩
              · linarith [hy.1, min_le_right r (Real.sqrt 3)]
              · linarith [hy.2, hx.2]
            calc ENNReal.ofReal (min r (Real.sqrt 3))
                = volume (Ioo (x - min r (Real.sqrt 3)) x) := by rw [Real.volume_Ioo]; ring_nf
              _ ≤ volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) := measure_mono hsub
          · push Not at hx0
            have hsub : Ioo x (x + min r (Real.sqrt 3)) ⊆
                Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
              intro y hy
              refine ⟨?_, ?_, ?_⟩
              · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_left r (Real.sqrt 3)]⟩
              · linarith [hy.1, hx.1]
              · linarith [hy.2, min_le_right r (Real.sqrt 3)]
            calc ENNReal.ofReal (min r (Real.sqrt 3))
                = volume (Ioo x (x + min r (Real.sqrt 3))) := by rw [Real.volume_Ioo]; ring_nf
              _ ≤ volume (Metric.ball x r ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) := measure_mono hsub
        exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hle).ne'
      doubling := ⟨4, uniformStd_isDoubling⟩
      uniformly_perfect := ⟨1 / 4, uniformStd_isUniformlyPerfect⟩
      mean_zero := by
        rw [uniformStdMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        have h1 : ∫ x in (-Real.sqrt 3)..Real.sqrt 3, x = 0 := by
          rw [integral_id]
          ring
        rw [h1, mul_zero]
      var_one := by
        rw [uniformStdMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        have h2 : ∫ x in (-Real.sqrt 3)..Real.sqrt 3, x ^ 2 = 2 * Real.sqrt 3 := by
          rw [integral_pow]
          have hcube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
            calc (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
              _ = 3 * Real.sqrt 3 := by rw [hsq_sq]
          have hncube : (-Real.sqrt 3) ^ 3 = -(3 * Real.sqrt 3) := by
            calc (-Real.sqrt 3) ^ 3 = -((Real.sqrt 3) ^ 3) := by ring
              _ = -(3 * Real.sqrt 3) := by rw [hcube]
          rw [show (2 : ℕ) + 1 = 3 by rfl, hcube, hncube]
          norm_num
          ring
        rw [h2]
        field_simp [hsq.ne'] }

/-- Concrete Frostman regularity witness for the standardized uniform measure on `[-√3, √3]`
with `C_F = 1` and `α_F = 1 / 2`: `μ(closedBall a u) ≤ min(1, u / √3) ≤ √u`. -/
theorem uniformStd_hasFrostmanBound :
    HasFrostmanBound uniformStdMeasure 1 (1 / 2) := by
  haveI := uniformStdMeasure_isProb
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro a u hu
  rw [one_mul]
  by_cases hu1 : 1 ≤ u
  · have hle1 : uniformStdMeasure (Metric.closedBall a u) ≤ 1 := by
      calc uniformStdMeasure (Metric.closedBall a u) ≤ uniformStdMeasure Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have h1r : (1 : ℝ) ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    exact le_trans hle1 (by simpa using ENNReal.ofReal_le_ofReal h1r)
  · push_neg at hu1
    have hball : Metric.closedBall a u = Set.Icc (a - u) (a + u) := Real.closedBall_eq_Icc
    rw [uniformStdMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_closedBall]
    have hsub : Metric.closedBall a u ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ Icc (a - u) (a + u) := by
      rw [hball]
      exact Set.inter_subset_left
    have hvol : volume (Metric.closedBall a u ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) ≤
        ENNReal.ofReal (2 * u) := by
      calc volume (Metric.closedBall a u ∩ Icc (-Real.sqrt 3) (Real.sqrt 3))
          ≤ volume (Icc (a - u) (a + u)) := measure_mono hsub
        _ = ENNReal.ofReal ((a + u) - (a - u)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * u) := by ring_nf
    calc ENNReal.ofReal (1 / (2 * Real.sqrt 3)) *
          volume (Metric.closedBall a u ∩ Icc (-Real.sqrt 3) (Real.sqrt 3))
        ≤ ENNReal.ofReal (1 / (2 * Real.sqrt 3)) * ENNReal.ofReal (2 * u) :=
          mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (1 / (2 * Real.sqrt 3) * (2 * u)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (u ^ (1 / 2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 / (2 * Real.sqrt 3) * (2 * u) = u / Real.sqrt 3 := by
            field_simp [hsq.ne']
          rw [h1]
          have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by norm_num)
          have hu_le_rpow : u ≤ u ^ (1 / 2 : ℝ) := by
            calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
              _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu hu1.le (by norm_num)
          have hdiv_le : u / Real.sqrt 3 ≤ u := div_le_self hu.le hsq_ge1
          linarith

end AndersonRandomWaves
