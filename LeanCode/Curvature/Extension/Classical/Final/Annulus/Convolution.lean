import Curvature.Extension.Classical.Boundary.Assembly.Fields
import Curvature.Extension.Classical.Interior.System
import Curvature.Extension.Classical.Interior.Kernels.Bounds
import Curvature.Extension.Radial.RightInverse

/-!
# The selected correction is the paired convolution

The abstract inverse on Hilbert classes and the concrete paired
convolution have the same Cartesian entries. The source is integrable
on the entire space and smooth near every point, so the component
projections commute with all the integrals.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Final
open Boundary Interior Residual
open scoped Radial.RightInverse

private theorem input_integrable {f : X → SourceValue} (hf : ContDiff ℝ ∞ f)
    (hi : Integrable f) (χ : Radial.Transition) (a : Radial.Dir) (x : X) :
    Integrable (fun y => pairedKernel a (x-y) (coneInput χ 1 f a y)) := by
  have hc (d) : ContDiff ℝ ∞ (coneInput χ 1 f d) := by
    unfold coneInput
    simp only [one_smul]
    exact (Radial.theta_smooth χ d).smul hf
  have ht (d) : Integrable (coneInput χ 1 f d) := by
    refine hi.mono (hc d).continuous.aestronglyMeasurable (.of_forall fun y => ?_)
    have hb := Radial.theta_range χ d y
    rw [coneInput, one_smul, norm_smul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  exact kernel_local_integrable _ hc ht a x

private theorem paired_raw {f : X → SourceValue} (hf : ContDiff ℝ ∞ f)
    (hi : Integrable f) (χ : Radial.Transition) (x : X) :
    entries (shellConvolve (coneInput χ 1 f) x).fst.val =
      Radial.raw Radial.K₂ χ 0 (fun y => (f y).fst) x ∧
    entries (shellConvolve (coneInput χ 1 f) x).snd.val =
      Radial.raw Radial.K₁ χ 0 (fun y => (f y).snd) x := by
  constructor
  · apply Matrix.ext
    intro i j
    let L := (entry i j).comp firstL
    change L (shellConvolve _ x) = _
    rw [shellConvolve, map_sum, Radial.raw, Radial.kernelSum, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [← L.integral_comp_comm (input_integrable hf hi χ a x)]
    apply integral_congr_ae
    filter_upwards with y
    change Radial.K₂ a (x-y) (coneInput χ 1 f a y).fst i j = _
    rw [coneInput, one_smul, WithLp.smul_fst, Radial.shifted_apply, add_zero]
  · apply Matrix.ext
    intro i j
    let L := (entry i j).comp secondL
    change L (shellConvolve _ x) = _
    rw [shellConvolve, map_sum, Radial.raw, Radial.kernelSum, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [← L.integral_comp_comm (input_integrable hf hi χ a x)]
    apply integral_congr_ae
    filter_upwards with y
    change Radial.K₁ a (x-y) (coneInput χ 1 f a y).snd i j = _
    rw [coneInput, one_smul, WithLp.smul_snd, Radial.shifted_apply, add_zero]

theorem field_convolve {c : Choices} {d : Data} {s : Low.Param → Correction}
    (w : Fields c d s) (hi : Integrable w.f) :
    w.v =ᵐ[volume] shellConvolve (coneInput c.transition 1 w.f) := by
  obtain ⟨hl, hk⟩ := Radial.Q_repr c.transition 0 (F w.y)
  have he : w.z = Radial.Q c.transition 0 (F w.y) := w.equation
  rw [← he, Radial.raw, Radial.kernelSum_congr _ _ w.f_rep.1] at hl
  rw [← he, Radial.raw, Radial.kernelSum_congr _ _ w.f_rep.2] at hk
  filter_upwards [hl, hk, w.v_rep.1, w.v_rep.2] with x hx hy hx' hy'
  obtain ⟨ha, hb⟩ := paired_raw w.f_smooth hi c.transition x
  apply Kernels.pair_ext
  · change entries (Interior.first w.v x).val = _
    exact (congrArg (fun u : Sym => entries u.val) hx'.symm).trans (hx.trans ha.symm)
  · change entries (second w.v x).val = _
    exact (congrArg (fun u : Sym => entries u.val) hy'.symm).trans (hy.trans hb.symm)

end Curvature.Extension.Classical.Final
