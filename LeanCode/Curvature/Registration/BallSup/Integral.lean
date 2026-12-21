import Curvature.Registration.BallSup.Affine
import Curvature.Angular.Segment
import Curvature.Analysis.PositivePowers
import Curvature.Wave.Background.Integration

/-!
# Integrating the line increment

Lemma 32.16 (`st:fm034-2:ball-sup`). The closed segment is inside
the open spatial ball. Its parameter integral may omit the endpoints,
and the singular bound in the averaging argument uses the open interval.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Real
noncomputable section

namespace Curvature.Registration.BallSup
open Harmonic (X)

abbrev ν : Measure ℝ := volume.restrict (Ioo 0 1)

def along (u : X → ℝ) (x : X) (p : ℝ × X) : ℝ :=
  ‖fderiv ℝ u (segment x p.1 p.2)‖

variable {x y : X} {r : ℝ} {u : X → ℝ}

theorem line (hu : ContDiffOn ℝ 1 u (ball 0 r)) (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    |u x| ≤ ‖u y‖ + 2*r * ∫ t, along u x (t,y) ∂ν := by
  have he (t : ℝ) : x + t • (y-x) = segment x t y := by
    rw [segment,smul_sub,sub_smul,one_smul]
    abel
  obtain ⟨hi,h⟩ := Angular.segment_integral (v := y-x) (y := x) isOpen_ball
    (fun t ht => by rw [he]; exact mem_segment hx ht hy) hu
  rw [show x + (y-x) = y by abel,intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc] at h
  have hn : ‖y-x‖ ≤ 2*r := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (le_of_lt (by simpa using hy)) (le_of_lt (by simpa using hx)))
  have hc : ContinuousOn (fun t => along u x (t,y)) (Icc 0 1) :=
    ((hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm).comp
      (show Continuous (fun t => segment x t y) by unfold segment; fun_prop).continuousOn
      (fun _ ht => mem_segment hx ht hy)
  have hk : Integrable (fun t => along u x (t,y)) ν :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hj : Integrable (fun t => fderiv ℝ u (x+t • (y-x)) (y-x)) ν := by
    rw [ν,restrict_Ioo_eq_restrict_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  rw [← Real.norm_eq_abs]
  calc
    ‖u x‖ ≤ ‖u y‖ + ‖u y - u x‖ := by simpa using norm_sub_le (u y) (u y - u x)
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [h,← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono hj.norm
        (hk.const_mul _) fun t => ?_)
      rw [he,mul_comm]
      exact ((fderiv ℝ u _).le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

theorem average_gradient (hr : 0 < r) (hu : ContDiffOn ℝ 1 u (ball 0 r))
    (hf : MemLp (fderiv ℝ u) 4 (μ r)) (hx : x ∈ ball 0 r) :
    Integrable (fun y => ∫ t, along u x (t,y) ∂ν) (μ r) ∧
    (∫ y, ∫ t, along u x (t,y) ∂ν ∂μ r) ≤
      (volume (ball (0:X) r)).toReal ^ ((3:ℝ)/4) * 4 * lpNorm (fderiv ℝ u) 4 (μ r) := by
  let V := (volume (ball (0:X) r)).toReal ^ ((3:ℝ)/4)
  let N := lpNorm (fderiv ℝ u) 4 (μ r)
  have hM : AEStronglyMeasurable (along u x) (ν.prod (μ r)) := by
    have hc : ContinuousOn (along u x) (Ioo (0:ℝ) 1 ×ˢ ball 0 r) :=
      (hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.comp
        (show Continuous (fun p : ℝ × X => segment x p.1 p.2) by unfold segment; fun_prop).continuousOn
        (fun _ h => mem_segment hx (Ioo_subset_Icc_self h.1) h.2)
    rw [ν,μ,Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
  have hh (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      Integrable (fun y => along u x (t,y)) (μ r) ∧
      (∫ y, along u x (t,y) ∂μ r) ≤ V * t ^ (-(3:ℝ)/4) * N := by
    obtain ⟨hm,hb⟩ := contract hf hx ht
    obtain ⟨hi,hl⟩ := mean hr hm
    exact ⟨hi.norm,hl.trans ((mul_le_mul_of_nonneg_left hb
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
  obtain ⟨hi,ht,_⟩ := PositivePowers.bounded zero_lt_one (by norm_num : -1 < -(3:ℝ)/4)
  change Integrable (fun t => t ^ (-(3:ℝ)/4)) ν at hi
  have hk : Integrable (fun t => V * t ^ (-(3:ℝ)/4) * N) ν := (hi.const_mul V).mul_const N
  have hb : ∀ᵐ t ∂ν, (∫ y, along u x (t,y) ∂μ r) ≤ V * t ^ (-(3:ℝ)/4) * N :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hh t ht).2
  have hg : Integrable (along u x) (ν.prod (μ r)) := by
    apply (integrable_prod_iff hM).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hh t ht).1,
      hk.mono' hM.norm.integral_prod_right' ?_⟩
    filter_upwards [hb] with t ht
    have h₀ : 0 ≤ ∫ y, ‖along u x (t,y)‖ ∂μ r := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg h₀]
    simpa only [along,Real.norm_of_nonneg (norm_nonneg _)] using ht
  refine ⟨hg.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hg,integral_prod _ hg]
  refine (integral_mono_ae hg.integral_prod_left hk hb).trans_eq ?_
  rw [integral_mul_const,integral_const_mul,ν,ht]
  norm_num [V,N]

end Curvature.Registration.BallSup
