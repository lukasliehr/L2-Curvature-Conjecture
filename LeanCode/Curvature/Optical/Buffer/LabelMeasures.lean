import Curvature.Geometry.GlobalChart.Tensors
import Curvature.Optical.Buffer.LabelDensity

/-!
# Volume and face measures in optical labels

For the face measure in `st:fm093-2:buffer-input` and for `st:fd093-1:optical-density`. In the
transported chart `(t,v,y) ↦ (t,X(t;v,y))` the slice volume is `ρ dv dy`, the area of a section is
`J dy` and the measure of the face `{u_ω = v}` is the product `dt dy` times the area density J.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem map_change {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    (he : MeasurableEmbedding φ) (w : β → ℝ≥0∞) {z : β → γ} (hz : Measurable z) :
    (ν.withDensity w).map z = (μ.withDensity (w ∘ φ)).map (z ∘ φ) := by
  ext T hT
  rw [Measure.map_apply hz hT,Measure.map_apply (hz.comp hφ.measurable) hT,
    withDensity_apply _ (hz hT),withDensity_apply _ (hz.comp hφ.measurable hT)]
  exact (hφ.setLIntegral_comp_preimage_emb he w (z ⁻¹' T)).symm

/-- Integrals against the push-forward of a measure with a density. -/
theorem lintegral_push {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {J : α → ℝ≥0∞} {Y : α → β} (hJ : AEMeasurable J μ) (hY : AEMeasurable Y μ) {f : β → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂(μ.withDensity J).map Y = ∫⁻ y, J y * f (Y y) ∂μ := by
  rw [lintegral_map' hf.aemeasurable (hY.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hJ (hf.comp_aemeasurable hY)

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)

/-- The transported chart `(t,y) ↦ (t,X(t;v,y))` of the face `{u_ω = v}`. -/
def faceChart (v : ℝ) (p : ℝ × R₂) : ℝ × Space := (p.1,B.chart a (p.1,(v,p.2)))

namespace Charts

variable {B} (h : B.Charts A) {t : ℝ}
include h

/-- The slice volume in the transported chart is `ρ(t,v,y) dv dy`. -/
theorem slice_volume (ht : t ∈ Icc 0 S) : PhaseSlab.sliceVolume B.slab t =
    ((volume : Measure (ℝ × R₂)).withDensity fun z =>
      ENNReal.ofReal (B.volumeDensity a (t,z))).map fun z => B.chart a (t,z) := by
  obtain ⟨e,he,-⟩ := NormalizedPhase.cut_slice a (h.slices θ) ht
  have hg := B.slab.riemannian t ht
  let z : Space ≃ₘ[ℝ] Space := e.symm.trans NormalizedPhase.join.toDiffeomorph
  have hm := GlobalChart.measurePreserving z hg
  have hv : hg.volumeMeasure b₃ = (volume.withDensity fun y =>
      ENNReal.ofReal (MetricWeights.weight (GlobalChart.metric (B.slab.h t) z) y)).map z.symm := by
    rw [← hm.map_eq,Measure.map_map z.symm.continuous.measurable z.continuous.measurable]
    have hi : z.symm ∘ z = id := funext z.symm_apply_apply
    rw [hi,Measure.map_id]
  rw [PhaseSlab.sliceVolume_eq B.slab b₃ ht]
  refine hv.trans ((map_change join_preserving
    NormalizedPhase.join.toHomeomorph.measurableEmbedding _ z.symm.continuous.measurable).trans ?_)
  have hY : z.symm ∘ NormalizedPhase.join = fun z => B.chart a (t,z) := funext fun w => by
    change e (NormalizedPhase.join.symm (NormalizedPhase.join w)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact he w
  rw [hY]
  refine congrArg (fun J => ((volume : Measure (ℝ × R₂)).withDensity J).map fun z =>
    B.chart a (t,z)) ?_
  funext w
  refine congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => ENNReal.ofReal √M.det) ?_
  have hd (v : Space) : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) z.symm (NormalizedPhase.join w) v : Space) =
      spatialDeriv (B.chart a) (t,w) (NormalizedPhase.join.symm v) := by
    have h₁ := (((h.chart_smooth a).spatial ht).differentiable (by simp) w).hasFDerivAt
    rw [← NormalizedPhase.join.symm_apply_apply w] at h₁
    have h₂ := h₁.comp (NormalizedPhase.join w) NormalizedPhase.join.symm.hasFDerivAt
    have hs : ⇑z.symm = (fun z => B.chart a (t,z)) ∘ NormalizedPhase.join.symm :=
      funext fun x => he _
    rw [mfderiv_eq_fderiv,hs,h₂.fderiv,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  ext i k
  refine (Chart.gram_apply _ _ i k).trans ?_
  rw [OrthonormalBasis.coe_toBasis]
  change B.slab.slice (t,z.symm (NormalizedPhase.join w))
    (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) z.symm (NormalizedPhase.join w) (b₃ i) : Space)
    (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) z.symm (NormalizedPhase.join w) (b₃ k) : Space) = _
  rw [hd,hd]
  exact congrArg (fun x => B.slab.slice (t,x) _ _) (congrFun hY w)

theorem lintegral_slice (ht : t ∈ Icc 0 S) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂PhaseSlab.sliceVolume B.slab t =
      ∫⁻ z, ENNReal.ofReal (B.volumeDensity a (t,z)) * f (B.chart a (t,z)) := by
  have hY := ((h.chart_smooth a).spatial ht).continuous.measurable
  have hJ := ((h.volumeDensity_smooth a).spatial ht).continuous.measurable.ennreal_ofReal
  rw [h.slice_volume a ht]
  exact lintegral_push hJ.aemeasurable hY.aemeasurable hf

theorem lintegral_section (ht : t ∈ Icc 0 S) (v : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂PhaseSlab.sectionArea B.phase t v θ =
      ∫⁻ y, ENNReal.ofReal (B.areaDensity a (t,(v,y))) * f (B.chart a (t,(v,y))) := by
  have hp : Measurable (Prod.mk v : R₂ → ℝ × R₂) := measurable_prodMk_left
  have hY := ((h.chart_smooth a).spatial ht).continuous.measurable.comp hp
  have hJ := (((h.areaDensity_smooth a).spatial ht).continuous.measurable.comp hp).ennreal_ofReal
  rw [h.section_area a ht v]
  exact lintegral_push hJ.aemeasurable hY.aemeasurable hf

/-- Integrals over a face in the transported chart. -/
theorem lintegral_face (v : ℝ) {f : ℝ × Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂PhaseSlab.face B.phase v θ = ∫⁻ t in Icc 0 S, ∫⁻ y,
      ENNReal.ofReal (B.areaDensity a (t,(v,y))) * f (t,B.chart a (t,(v,y))) := by
  rw [PhaseSlab.lintegral_face B.phase hf]
  exact setLIntegral_congr_fun measurableSet_Icc fun t ht =>
    h.lintegral_section a ht v (hf.comp measurable_prodMk_left)

theorem face_aemeasurable (v : ℝ) :
    AEMeasurable (B.faceChart a v) ((volume.restrict (Icc 0 S)).prod volume) ∧
      AEMeasurable (fun p : ℝ × R₂ => ENNReal.ofReal (B.areaDensity a (p.1,(v,p.2))))
        ((volume.restrict (Icc 0 S)).prod volume) := by
  have hm : MeasurableSet (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := measurableSet_Icc.prod .univ
  have hr : (volume.restrict (Icc 0 S)).prod (volume : Measure R₂) =
      volume.restrict (Icc 0 S ×ˢ univ) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  have hi : Continuous fun p : ℝ × R₂ => (p.1,(v,p.2)) := by fun_prop
  have hs : MapsTo (fun p : ℝ × R₂ => (p.1,(v,p.2))) (Icc 0 S ×ˢ univ)
      (Slab.side (Icc 0 S) (ℝ × R₂)) := fun p hp => ⟨hp.1,mem_univ _⟩
  rw [hr]
  exact ⟨(continuousOn_fst.prodMk ((h.chart_smooth a).smooth.continuousOn.comp hi.continuousOn
    hs)).aemeasurable hm,(((h.areaDensity_smooth a).smooth.continuousOn.comp hi.continuousOn
      hs).aemeasurable hm).ennreal_ofReal⟩

/-- The measure of the face `{u_ω = v}` in the transported optical chart is the product `dt dy`
times the induced area density. -/
theorem face_measure (v : ℝ) : PhaseSlab.face B.phase v θ =
    (((volume.restrict (Icc 0 S)).prod volume).withDensity fun p : ℝ × R₂ =>
      ENNReal.ofReal (B.areaDensity a (p.1,(v,p.2)))).map (B.faceChart a v) := by
  obtain ⟨hF,hJ⟩ := h.face_aemeasurable a v
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [h.lintegral_face a v hf]
  exact ((lintegral_push hJ hF hf).trans
    (lintegral_prod _ (hJ.mul (hf.comp_aemeasurable hF)))).symm

end Charts
end BufferSlab
end Curvature.Optical.Buffer
