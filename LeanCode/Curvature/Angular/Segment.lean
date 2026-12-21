import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the derivative on a Cartesian segment

Part 9, `st:xb-077:segment`. Only the stated closed segment has to
lie in the open set. The increment vector may be zero.
-/

open MeasureTheory Set

namespace Curvature.Angular

theorem segment_integral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {y v : E} {U : Set E} {w : E → F} (ho : IsOpen U)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, y + t • v ∈ U) (hw : ContDiffOn ℝ 1 w U) :
    IntervalIntegrable (fun t : ℝ => fderiv ℝ w (y + t • v) v) volume 0 1 ∧
    w (y + v) - w y = ∫ t in (0:ℝ)..1, fderiv ℝ w (y + t • v) v := by
  letI := FiniteDimensional.complete ℝ F
  let γ (t : ℝ) := y + t • v
  have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have he : MapsTo γ (uIcc 0 1) U := by rw [uIcc_of_le zero_le_one]; exact hs
  have hi : IntervalIntegrable (fun t => fderiv ℝ w (γ t) v) volume 0 1 :=
    (((hw.continuousOn_fderiv_of_isOpen ho le_rfl).comp hc.continuousOn he).clm_apply
      continuousOn_const).intervalIntegrable
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (w ∘ γ) (fderiv ℝ w (γ t) v) t := by
    have hg : HasDerivAt γ v t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add y
    exact ((hw.differentiableOn one_ne_zero).hasFDerivAt (ho.mem_nhds (he ht))).comp_hasDerivAt t hg
  refine ⟨hi, ?_⟩
  simpa only [Function.comp_def, γ, one_smul, zero_smul, add_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm

end Curvature.Angular
