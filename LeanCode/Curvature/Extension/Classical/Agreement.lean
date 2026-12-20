import Curvature.Extension.Classical.Agreement.Sign
import Curvature.Extension.Classical.Agreement.Local
import Curvature.Extension.Classical.Agreement.Linear
import Curvature.Extension.Radial.RightInverse.Exterior

/-!
# Agreement and vanishing of the residual in the prescribed ball

For `st:classical-extension:low-properties`, let the correction vanish
on the inner ball. The metric and second form then agree there with the
smooth input. By restriction of the test action both parts of the
coupled residual vanish there as well.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem innerBall_eq : Radial.innerBall = (B 1 : Set X) := by
  ext x
  simp [Radial.innerBall, Metric.mem_ball, B, Weighted.ball]

theorem vol_innerBall : volume.restrict Radial.innerBall = vol (B 1) := by
  rw [innerBall_eq, vol]

theorem matrixField_smooth {Ω : Region} {f : X → Sym} (hs : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (matrixField f) Ω :=
  entries.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (Sym.subtypeL.contDiff.comp_contDiffOn hs)

theorem matrixField_congr {f g : X → Sym} {μ : Measure X} (he : f =ᵐ[μ] g) :
    matrixField f =ᵐ[μ] matrixField g :=
  he.fun_comp fun a : Sym => entries a.val

theorem matrixField_zero {f : X → Sym} {μ : Measure X} (he : f =ᵐ[μ] 0) :
    matrixField f =ᵐ[μ] 0 := by
  filter_upwards [he] with x hx
  rw [matrixField, hx]
  exact map_zero entries

theorem outside_L0Raw {z : Correction} (hz : Radial.ExteriorCorrection z) :
    Radial.Outside (L0Raw z) := by
  have h₁ := matrixField_zero hz.1
  have h₂ := matrixField_zero hz.2
  rw [vol_innerBall] at h₁ h₂
  unfold Radial.Outside
  rw [vol_innerBall]
  have he := L0Raw_agrees (z := z) h₁ h₂ contDiffOn_const contDiffOn_const
  refine he.trans (.of_forall fun x => ?_)
  have hzero (i : Spatial) : Radial.partial₁ i (fun _ => 0) = fun _ => 0 := by
    funext y
    simp [Radial.partial₁]
  simp only [localLinear, Radial.partial₂, Pi.zero_apply, Matrix.zero_apply,
    hzero, sub_self, Finset.sum_const_zero]
  rfl

namespace Data

variable (d : Data) (c : Choices) {z : Correction}

theorem agreement (hz : Radial.ExteriorCorrection z) :
    d.joinedMetric c z =ᵐ[volume.restrict Radial.innerBall] d.g ∧
    d.joinedSecond c z =ᵐ[volume.restrict Radial.innerBall] matrixField d.k := by
  have hmem : ∀ᵐ x ∂volume.restrict Radial.innerBall, x ∈ (B 1 : Set X) := by
    rw [innerBall_eq]
    exact ae_restrict_mem (B 1).isOpen.measurableSet
  have hg : d.joinedMetric c z =ᵐ[volume.restrict Radial.innerBall] d.g := by
    filter_upwards [hmem, hz.1, ae_restrict_of_ae z.val.fst.representative_ae] with x hx hv hr
    rw [joinedMetric_eq, (d.free_agrees c (unitBall_subset hx)).1, hr, hv, Pi.zero_apply, add_zero]
  refine ⟨hg, ?_⟩
  filter_upwards [hmem, matrixField_congr hg, matrixField_zero hz.2,
    ae_restrict_of_ae (d.joinedSecond_eq c z)] with x hx he hu hs
  have hk : matrixField (d.kFree c) x = matrixField d.k x :=
    congrArg (fun a : Sym => entries a.val) (d.free_agrees c (unitBall_subset hx)).2
  rw [hs, he, hk, hu, Pi.zero_apply, add_zero, project]
  have htrace := d.trace_zero x hx
  unfold metricTrace at htrace
  rw [htrace, mul_zero, zero_smul, sub_zero]

theorem outside_PhiRaw (hz : Radial.ExteriorCorrection z)
    (hd : WeakConstraintData z (d.seedClass c)) :
    Radial.Outside (PhiRaw z (d.seedClass c)) := by
  obtain ⟨hg, hk⟩ := d.agreement c hz
  rw [vol_innerBall] at hg hk
  have hs := unitBall_subset.trans d.contains
  have he := PhiRaw_agrees hd (matrixField_congr hg) hk
    (matrixField_smooth (d.g_smooth.mono hs)) (matrixField_smooth (d.k_smooth.mono hs))
    (fun x hx => d.positive x (hs hx))
  unfold Radial.Outside
  rw [vol_innerBall]
  apply he.trans
  filter_upwards [ae_restrict_mem (B 1).isOpen.measurableSet (μ := volume)] with x hx
  rw [d.scalar x hx, d.div_zero x hx, sub_self]
  rfl

theorem outside_FRaw (hz : Radial.ExteriorCorrection z)
    (hd : WeakConstraintData z (d.seedClass c)) :
    Radial.Outside (FRaw z (d.seedClass c)) := by
  filter_upwards [outside_L0Raw hz, d.outside_PhiRaw c hz hd] with x hx hy
  rw [FRaw, Pi.sub_apply, hx, hy, Pi.zero_apply, sub_self]

end Data

end Curvature.Extension.Classical
