import Curvature.SpatialCap.Setting
import Curvature.Bel.Cutoff

/-!
# Smooth regularization of the positive part

For `st:a2-spatial-cap:cut`, delay the start of the transition by
one transition width. Each fill agrees with the slice on a neighbourhood
of every point of the cut, even on a level set of positive measure.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

namespace Transition

def ramp (w : ℝ) := w * Real.smoothTransition (w - 1)

theorem smooth : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem zero {w : ℝ} (hw : w ≤ 1) : ramp w = 0 := by
  rw [ramp,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw),mul_zero]

theorem identity {w : ℝ} (hw : 2 ≤ w) : ramp w = w := by
  rw [ramp,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ w - 1),mul_one]

theorem bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ w, ‖deriv ramp w‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 K,zero_le_one.trans (le_max_left _ _),fun w => ?_⟩
  rcases lt_or_ge w 1 with hw | hw
  · have h : ramp =ᶠ[𝓝 w] fun _ => 0 :=
      eventually_of_mem (gt_mem_nhds hw) (fun _ hx => zero hx.le)
    rw [h.deriv_eq,deriv_const,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt w 2 with he | he
  · exact (hK w ⟨hw,he⟩).trans (le_max_right _ _)
  · have h : ramp =ᶠ[𝓝 w] id :=
      eventually_of_mem (lt_mem_nhds he) (fun _ hx => identity hx.le)
    rw [h.deriv_eq,deriv_id,norm_one]
    exact le_max_left _ _

def offset (n : ℕ) (w : ℝ) := ((n:ℝ)+1)⁻¹ * ramp (((n:ℝ)+1)*w)

theorem offset_smooth (n : ℕ) : ContDiff ℝ ∞ (offset n) :=
  contDiff_const.mul (smooth.comp (contDiff_const.mul contDiff_id))

theorem offset_zero {n : ℕ} {w : ℝ} (hw : ((n:ℝ)+1)*w ≤ 1) :
    offset n w = 0 := by rw [offset,zero hw,mul_zero]

theorem offset_id {n : ℕ} {w : ℝ} (hw : 2 ≤ ((n:ℝ)+1)*w) :
    offset n w = w := by
  rw [offset,identity hw,inv_mul_cancel_left₀ (by positivity)]

theorem offset_bounds (n : ℕ) (w : ℝ) : offset n w ∈ Icc 0 (max 0 w) := by
  rcases le_or_gt w 0 with hw | hw
  · rw [offset_zero ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hw).trans zero_le_one)]
    exact ⟨le_rfl,le_max_left _ _⟩
  · rw [offset,ramp,← mul_assoc,inv_mul_cancel_left₀ (by positivity),max_eq_right hw.le]
    exact ⟨mul_nonneg hw.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hw.le (Real.smoothTransition.le_one _)⟩

theorem derivative (n : ℕ) (w : ℝ) :
    deriv (offset n) w = deriv ramp (((n:ℝ)+1)*w) := by
  have hh := (smooth.differentiable (by simp) (((n:ℝ)+1)*w)).hasDerivAt
  have hd := (hh.comp w ((hasDerivAt_id' w).const_mul ((n:ℝ)+1))).const_mul ((n:ℝ)+1)⁻¹
  rw [show deriv (offset n) w = _ from hd.deriv,mul_one,mul_comm (deriv ramp _),
    inv_mul_cancel_left₀ (by positivity)]

theorem large {w : ℝ} (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, 2 < ((n:ℝ)+1)*w := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/w))] with n hn
  exact (div_lt_iff₀ hw).mp (hn.trans (lt_add_one _))

end Transition
end Curvature.SpatialCap
