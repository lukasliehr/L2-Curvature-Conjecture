import Curvature.Measure.CoordinateDensity.Differential
import Curvature.Measure.CoordinateDensity.Scalar

/-!
# Continuity of the length of a differential

In a global chart the squared covector length is the inverse metric matrix applied to the
coordinate differential. Both factors are continuous for a `C¹` function, so the length is
continuous and in particular Borel. This is used for the integrals of the short null slabs.
-/

open Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.CoordinateDensity

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (X d) H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {g : BilinearField I P}

/-- The length of the differential of a real or complex `C¹` function is continuous on every
Riemannian manifold with a global chart. -/
theorem differentialLength_continuous (hg : IsRiemannian I g)
    (Φ : Diffeomorph (𝓡 d) I (X d) P ∞) {f : P → 𝕜} (hf : ContMDiff I 𝓘(ℝ,𝕜) 1 f) :
    Continuous (differentialLength g f) := by
  have hm := metric_on (pullback_riemannian hg Φ)
  have hi : Continuous fun y => (form (pullback g Φ) y).inverse :=
    (contDiffOn_univ.mp hm.smooth_inverse).continuous
  have hF : ContDiff ℝ 1 (f ∘ Φ) := (hf.comp (Φ.contMDiff.of_le (by simp))).contDiff
  have hd : Continuous (fderiv ℝ (f ∘ Φ)) := hF.continuous_fderiv one_ne_zero
  have hc : Continuous fun y => covectorSq (form (pullback g Φ) y) (fderiv ℝ (f ∘ Φ) y) := by
    have hr : Continuous fun y => (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).comp (fderiv ℝ (f ∘ Φ) y) :=
      continuous_const.clm_comp hd
    have hj : Continuous fun y => (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).comp (fderiv ℝ (f ∘ Φ) y) :=
      continuous_const.clm_comp hd
    exact (hr.clm_apply (hi.clm_apply hr)).add (hj.clm_apply (hi.clm_apply hj))
  have he : differentialLength g f =
      (fun y => √(covectorSq (form (pullback g Φ) y) (fderiv ℝ (f ∘ Φ) y))) ∘ Φ.symm := by
    funext p
    have h := differentialLength_sq hg Φ (hf.mdifferentiable one_ne_zero (Φ (Φ.symm p)))
    rw [Φ.apply_symm_apply] at h
    exact (congrArg Real.sqrt h).symm
  rw [he]
  exact hc.sqrt.comp Φ.symm.continuous

end Curvature.CoordinateDensity
