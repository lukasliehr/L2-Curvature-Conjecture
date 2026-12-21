import Curvature.Registration.BallSup.Integral

/-!
# Uniform scalar supremum estimate on three-dimensional balls

Lemma 32.16 (`st:fm034-2:ball-sup`). First integrate the segment
increment over the variable endpoint and divide by the volume. The
half-radius volume and the upper radius then give a single constant
throughout the full closed interval of permitted radii.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Real
noncomputable section

namespace Curvature.Registration.BallSup
open Harmonic (X)

variable {R r : ℝ} {u : X → ℝ} {x : X}

theorem pointwise (hr : 0 < r)
    (hu : ContDiffOn ℝ 1 u (ball 0 r)) (h₀ : MemLp u 4 (μ r))
    (h₁ : MemLp (fderiv ℝ u) 4 (μ r)) (hx : x ∈ ball 0 r) :
    |u x| ≤ (volume (ball (0:X) r)).toReal ^ (-(1:ℝ)/4) *
      (lpNorm u 4 (μ r) + 8*r * lpNorm (fderiv ℝ u) 4 (μ r)) := by
  let V := (volume (ball (0:X) r)).toReal
  let A := lpNorm u 4 (μ r)
  let B := lpNorm (fderiv ℝ u) 4 (μ r)
  have hv : 0 < V := volume_pos hr
  letI : IsFiniteMeasure (μ r) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hi,hb⟩ := mean hr h₀
  obtain ⟨hj,hc⟩ := average_gradient hr hu h₁ hx
  have he : (∫ _ : X, |u x| ∂μ r) ≤ ∫ y, ‖u y‖ + 2*r * ∫ t, along u x (t,y) ∂ν ∂μ r :=
    integral_mono_ae (integrable_const _) (hi.norm.add (hj.const_mul _))
      ((ae_restrict_mem measurableSet_ball).mono fun _ hy => line hu hx hy)
  rw [integral_const,measureReal_def,μ,Measure.restrict_apply_univ,smul_eq_mul,
    integral_add hi.norm (hj.const_mul _),integral_const_mul] at he
  have hpow : V ^ ((3:ℝ)/4) = V * V ^ (-(1:ℝ)/4) := by
    rw [show (3:ℝ)/4 = 1 + -(1:ℝ)/4 by norm_num,Real.rpow_add hv,Real.rpow_one]
  apply le_of_mul_le_mul_left _ hv
  calc
    V * |u x| ≤ V ^ ((3:ℝ)/4) * A + 2*r * (V ^ ((3:ℝ)/4) * 4 * B) :=
      he.trans (add_le_add hb (mul_le_mul_of_nonneg_left hc (by positivity)))
    _ = V * (V ^ (-(1:ℝ)/4) * (A + 8*r * B)) := by rw [hpow]; ring

theorem bound (hR : 0 < R) (hr : r ∈ Icc (R/2) R)
    (hu : ContDiffOn ℝ 1 u (ball 0 r)) (h₀ : MemLp u 4 (μ r))
    (h₁ : MemLp (fderiv ℝ u) 4 (μ r)) (hx : x ∈ ball 0 r) :
    |u x| ≤ H R * (lpNorm u 4 (μ r) + lpNorm (fderiv ℝ u) 4 (μ r)) := by
  have h := (half_pos hR).trans_le hr.1
  have hv := Real.rpow_le_rpow_of_nonpos (volume_pos (half_pos hR))
    (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono (ball_subset_ball hr.1))) (by norm_num : -(1:ℝ)/4 ≤ 0)
  refine (pointwise h hu h₀ h₁ hx).trans ?_
  rw [H,mul_assoc _ (max 1 (8*R)),mul_add (max 1 (8*R))]
  refine mul_le_mul hv (add_le_add ?_ ?_)
    (add_nonneg lpNorm_nonneg (mul_nonneg (by positivity) lpNorm_nonneg))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · exact le_mul_of_one_le_left lpNorm_nonneg (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 8)).trans (le_max_right _ _))
      lpNorm_nonneg

theorem supremum (hR : 0 < R) (hr : r ∈ Icc (R/2) R)
    (hu : ContDiffOn ℝ 1 u (ball 0 r)) (h₀ : MemLp u 4 (μ r))
    (h₁ : MemLp (fderiv ℝ u) 4 (μ r)) :
    (⨆ x : ball (0:X) r, |u x.val|) ≤
      H R * (lpNorm u 4 (μ r) + lpNorm (fderiv ℝ u) 4 (μ r)) := by
  letI : Nonempty (ball (0:X) r) := ⟨⟨0,mem_ball_self ((half_pos hR).trans_le hr.1)⟩⟩
  exact ciSup_le fun x => bound hR hr hu h₀ h₁ x.property

end Curvature.Registration.BallSup
