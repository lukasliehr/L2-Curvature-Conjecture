import Curvature.Optical.Lapse.Pairing
import Curvature.Optical.Lapse.Interval
import Curvature.Optical.Lapse.Interpolation
import Curvature.Heat.Background.Integration
import Curvature.LinearAlgebra.Determinant
import Curvature.Measure.Substitution
import Curvature.Wave.Background.Integration
import Curvature.Tensor.Derivative

/-!
# Background results for the lapse trace estimates

Remark 75.1 (`st:first-optical:connection-lapse:background`).

* Item (1) uses `holder`, `holder_finset_prod` and `interpolation`.
* Items (2) and (3) use `Heat.Background.tonelli`, `Heat.Background.tonelli_both`,
  `finite_slices`, `interval_ftc`, `Heat.Background.limits` and
  `Heat.Background.dominated`.
* Items (4) and (5) use the metric pairing module, `SmoothMetric.cov_torsion`,
  `Tensor.hessian_apply`, `Tensor.covariantDerivative_twice` and the
  `Tensor.covAlong_product`, `covAlong_contract`, `covAlong_raiseSlot`,
  `covAlong_lowerSlot` theorems. Use `caps` for component identities at either end.
* Item (6) uses `hasDerivAt_det`, `Wave.jacobian_substitution`,
  `chart_pullback_ae` and `completed_substitution`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Lapse

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem holder {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q r : ℝ≥0∞} (he : p⁻¹ + q⁻¹ = r⁻¹)
    {φ : X → 𝕜} {f : X → E} (hφ : AEStronglyMeasurable φ μ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (φ • f) r μ ≤ eLpNorm φ p μ * eLpNorm f q μ := by
  letI : ENNReal.HolderTriple p q r := ⟨he⟩
  exact eLpNorm_smul_le_mul_eLpNorm hf hφ

theorem finite_slices [SFinite ν] {h : X × Y → ℝ≥0∞}
    (hm : Measurable h) (hf : (∫⁻ z, h z ∂μ.prod ν) < ⊤) :
    Measurable (fun x => ∫⁻ y, h (x,y) ∂ν) ∧ (∀ᵐ x ∂μ, (∫⁻ y, h (x,y) ∂ν) < ⊤) := by
  rw [lintegral_prod _ hm.aemeasurable] at hf
  exact ⟨hm.lintegral_prod_right',ae_lt_top hm.lintegral_prod_right' hf.ne⟩

theorem finite_slices_symm [SFinite μ] [SFinite ν] {h : X × Y → ℝ≥0∞}
    (hm : Measurable h) (hf : (∫⁻ z, h z ∂μ.prod ν) < ⊤) :
    Measurable (fun y => ∫⁻ x, h (x,y) ∂μ) ∧ (∀ᵐ y ∂ν, (∫⁻ x, h (x,y) ∂μ) < ⊤) := by
  rw [lintegral_prod_symm _ hm.aemeasurable] at hf
  exact ⟨hm.lintegral_prod_left',ae_lt_top hm.lintegral_prod_left' hf.ne⟩

theorem euclidean (d : ℕ) (s : Set ℝ) :
    SigmaFinite (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
    SigmaFinite (volume.restrict s) :=
  ⟨inferInstance,inferInstance⟩

theorem caps {T E : Type*} [TopologicalSpace T] [TopologicalSpace E] [T2Space E]
    {a b : ℝ} (hab : a < b) {V : Set T}
    {f g : ℝ × T → E} (hf : ContinuousOn f (Icc a b ×ˢ V)) (hg : ContinuousOn g (Icc a b ×ˢ V))
    (he : EqOn f g (Ioo a b ×ˢ V)) : EqOn f g (Icc a b ×ˢ V) := by
  rintro ⟨s,x⟩ ⟨hs,hx⟩
  let i := fun t : ℝ => (t,x)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hm : MapsTo i (Icc a b) (Icc a b ×ˢ V) := fun _ h => ⟨h,hx⟩
  have hc := isClosed_Icc.isClosed_eq (hf.comp hi.continuousOn hm) (hg.comp hi.continuousOn hm)
  have hsub : Ioo a b ⊆ {t ∈ Icc a b | (f ∘ i) t = (g ∘ i) t} := by
    intro t h
    exact ⟨Ioo_subset_Icc_self h,he (x := (t,x)) ⟨h,hx⟩⟩
  have hd := closure_minimal hsub hc
  rw [closure_Ioo hab.ne] at hd
  exact (hd hs).2

end Curvature.Optical.Lapse
