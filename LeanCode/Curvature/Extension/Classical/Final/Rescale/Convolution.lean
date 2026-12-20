import Curvature.Extension.Classical.Interior.System

/-!
# Rescaling the two slots of the convolution

The kernels have degrees −1 and −2. The correction dilation multiplies
only the second slot by the radius. Thus the joint kernel scales by the
inverse radius, leaving exactly two factors of the radius from the
three-dimensional volume substitution.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Final
open Interior Interior.Kernels
attribute [local instance] kernelENorm

def outScale (R : ℝ) : CorrectionValue →L[ℝ] CorrectionValue :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Sym Sym0).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ Sym Sym0).prod (R • WithLp.sndL 2 ℝ Sym Sym0))

theorem outScale_apply (R : ℝ) (v : CorrectionValue) :
    outScale R v = WithLp.toLp 2 (v.fst, R • v.snd) := rfl

theorem outScale_high (R : ℝ) (a : Radial.Dir) (z : X) (v : SourceValue) :
    outScale R (high a z v) = high a z v := by
  have he : (high a z v).snd = 0 := Subtype.ext (entries.injective
    ((high_second a z v).trans (map_zero entries).symm))
  rw [outScale_apply,he,smul_zero]
  exact (WithLp.equiv 2 (Sym × Sym0)).injective (Prod.ext rfl he.symm)

theorem outScale_low (R : ℝ) (a : Radial.Dir) (z : X) (v : SourceValue) :
    outScale R (low a z v) = R • low a z v := by
  have he : (low a z v).fst = 0 := Subtype.ext (entries.injective
    ((low_first a z v).trans (map_zero entries).symm))
  apply (WithLp.equiv 2 (Sym × Sym0)).injective
  change ((low a z v).fst, R • (low a z v).snd) =
    (R • (low a z v).fst, R • (low a z v).snd)
  rw [he,smul_zero]

theorem scale_kernel {R : ℝ} (hR : 0 < R) (a : Radial.Dir) (z : X) (v : SourceValue) :
    outScale R (pairedKernel a (R • z) v) = R⁻¹ • pairedKernel a z v := by
  rw [Kernels.split]
  by_cases hz : z = 0
  · simp [hz,high_zero,low_zero]
  simp only [Pi.add_apply,_root_.add_apply,map_add,
    high_homogeneous a R hR z hz, low_homogeneous a R hR z hz,
    _root_.smul_apply,map_smul,outScale_high,outScale_low,smul_add]
  rw [smul_smul,show R ^ (-(1:ℤ)) = R⁻¹ by simp,
    show R ^ (-(2:ℤ)) * R = R⁻¹ by rw [zpow_neg]; field_simp]

theorem rescaleCorrection_smooth {v : X → CorrectionValue} (hv : ContDiff ℝ ∞ v) (R : ℝ) :
    ContDiff ℝ ∞ (rescaleCorrection R v) := by
  have hs : ContDiff ℝ ∞ (fun x : X => R • x) := by fun_prop
  exact (outScale R).contDiff.comp (hv.comp hs)

theorem rescaleSource_smooth {f : X → SourceValue} (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ContDiff ℝ ∞ (rescaleSource R f) := by
  have hs : ContDiff ℝ ∞ (fun x : X => R • x) := by fun_prop
  exact (hf.comp hs).const_smul (R ^ 2)

private theorem rescale_integral {χ : Radial.Transition} {R : ℝ} (hR : 0 < R)
    {f : X → SourceValue} (hf : ContDiff ℝ ∞ f) (hi : Integrable f) (a : Radial.Dir) (x : X) :
    outScale R (∫ y, pairedKernel a (R • x-y) (coneInput χ 1 f a y)) =
      ∫ y, pairedKernel a (x-y) (coneInput χ R (rescaleSource R f) a y) := by
  have hw (d : Radial.Dir) : ContDiff ℝ ∞ (coneInput χ 1 f d) := by
    convert! (Radial.theta_smooth χ d).smul hf using 1
    funext y
    simp [coneInput]
  have hj (d : Radial.Dir) : Integrable (coneInput χ 1 f d) := by
    refine hi.mono (hw d).continuous.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    obtain ⟨hl,hu⟩ := Radial.theta_range χ d y
    rw [coneInput,one_smul,norm_smul,Real.norm_of_nonneg hl]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  rw [← (outScale R).integral_comp_comm (kernel_local_integrable _ hw hj a (R • x))]
  let G := fun y => outScale R (pairedKernel a (R • x - y) (coneInput χ 1 f a y))
  have hdim : Module.finrank ℝ X = 3 := by simp [X,Weighted.X,Sobolev.Domain]
  have hsub := Measure.integral_comp_smul_of_nonneg volume G R (hR := hR.le)
  rw [hdim] at hsub
  change (∫ y, G y) = _
  rw [← smul_inv_smul₀ (pow_pos hR 3).ne' (∫ y, G y), ← hsub, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change R ^ 3 • outScale R (pairedKernel a (R • x - R • y) _) = _
  rw [← smul_sub,scale_kernel hR,smul_smul,
    show R ^ 3 * R⁻¹ = R ^ 2 by field_simp]
  simp only [coneInput,one_smul,rescaleSource,map_smul,smul_comm (R^2)]

theorem rescale_Q {χ : Radial.Transition} {R : ℝ} (hR : 0 < R)
    {f : X → SourceValue} {v : X → CorrectionValue}
    (hf : ContDiff ℝ ∞ f) (hi : Integrable f)
    (he : v =ᵐ[volume] shellConvolve (coneInput χ 1 f)) :
    rescaleCorrection R v =ᵐ[volume] shellConvolve (coneInput χ R (rescaleSource R f)) := by
  filter_upwards [(volume.quasiMeasurePreserving_smul hR.ne').ae he] with x hx
  change outScale R (v (R • x)) = _
  rw [hx,shellConvolve,map_sum,shellConvolve]
  exact Finset.sum_congr rfl fun a _ => rescale_integral hR hf hi a x

end Curvature.Extension.Classical.Final
