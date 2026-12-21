import Curvature.Registration.Family.Measures
import Curvature.Registration.Family.Phases
import Curvature.SpatialCap.Setting.Area

/-!
# Global plane coordinates on the original temporal section

For `jet:flux`, the section of a comparison face uses the spatial
coordinates of that very face. In the complete reference leaf, the
normal labelling map carries its induced metric to the given one.
The fixed-time area identity holds including the initial and final
leaves.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitPhase.JetMeasure
open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open Coarea NullSetting

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₂" => 𝓘(ℝ,Plane)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {p : SpatialCap.Parameters} {C : SpatialCap.Cylinder p} (H : SpatialCap.Face C)
    (hg : C.g = R.coordMetric)
    (hl : H.level = {z ∈ SpatialCap.slab | P.u θ (R.Y z) = v})
    (s : R.J)

local notation "N" => P.setting θ
local notation "j" => NullSetting.sectionInclusion N s v

def sectionChart (hl : H.level = {z ∈ SpatialCap.slab | P.u θ (R.Y z) = v}) :
    SliceChart (V := X) ℝ Plane ((N).sectionDomain s v) where
  chart := ((R.label s).symm.trans (H.y s.val)).toHomeomorph.toOpenPartialHomeomorph
  smooth := (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨((R.label s).symm.trans (H.y s.val)).contMDiff.contMDiffOn,
      ((R.label s).symm.trans (H.y s.val)).symm.contMDiff.contMDiffOn⟩
  split := Bel.Phase.split.symm
  level := H.v
  slice q _ := by
    let x := (R.label s).symm q
    have hm : (s.val,x) ∈ SpatialCap.slab := ⟨s.property,mem_univ _⟩
    have he : (H.y s.val x) 0 = H.v ↔ P.u θ q.val = v := by
      calc
        _ ↔ (s.val,x) ∈ H.level := (and_iff_right hm).symm
        _ ↔ P.u θ (R.Y (s.val,x)) = v := by rw [hl]; exact and_iff_right hm
        _ ↔ _ := by rw [← R.label_val s,show x = _ from rfl,Diffeomorph.apply_symm_apply]
    exact (and_iff_right (mem_univ q)).trans he.symm

local notation "Z" => sectionChart P θ v H s hl

theorem section_param (y : Plane) :
    ((Z).inverseParam (Face.point P θ v s) y).val = R.label s (H.parameter s.val y) := by
  rw [(Z).inverseParam_apply _ (show y ∈ (Z).target from mem_univ _)]
  rfl

theorem section_inclusion (y : Plane) :
    j ((Z).inverseParam (Face.point P θ v s) y) = R.Y (s.val,H.parameter s.val y) := by
  rw [NullSetting.sectionInclusion,Function.comp_apply,section_param]
  rfl

include hg in
theorem label_metric (x u w : X) :
    R.γ s (R.label s x) (mfderiv S S (R.label s) x u)
      (mfderiv S S (R.label s) x w) = C.slice (s.val,x) u w := by
  change _ = C.g (s.val,x) (0,u) (0,w)
  rw [hg,R.coordMetric_apply,R.frame_spatial,R.frame_spatial]
  rfl

theorem parameter_smooth : ContDiff ℝ ∞ (H.parameter s.val) :=
  (contMDiff_iff_contDiff.mp (H.y s.val).symm.contMDiff).comp
    (Bel.Phase.split.contDiff.comp (contDiff_const.prodMk contDiff_id))

section Area

variable {U : Type*} [TopologicalSpace U] [ChartedSpace Plane U]
    (Y : MetricCoordinates D₂ U) (i : U → R.Slice s) (hi : ContMDiff D₂ S ∞ i)
    (he : i ∘ Y.toFun = R.label s ∘ H.parameter s.val) (hu : Y.source = univ)

include hg hi he hu in
theorem form (y u w : Plane) :
    Y.form (inducedField D₂ S i (R.γ s)) y u w =
      C.slice (s.val,H.parameter s.val y)
        (fderiv ℝ (H.parameter s.val) y u) (fderiv ℝ (H.parameter s.val) y w) := by
  have hn : Y.source ∈ 𝓝 y := by rw [hu]; exact univ_mem
  have hd := mfderiv_comp y (hi.mdifferentiable (by simp) _)
    ((Y.parametrization.contMDiffAt hn).mdifferentiableAt one_ne_zero)
  rw [he,mfderiv_comp y ((R.label s).contMDiff.mdifferentiable (by simp) _)
    ((parameter_smooth H s).differentiable (by simp) y).mdifferentiableAt,
    mfderiv_eq_fderiv] at hd
  rw [MetricCoordinates.form_apply,inducedField_apply]
  change R.γ s (i (Y.toFun y))
    ((mfderiv D₂ S i (Y.toFun y)).comp (Y.paramD y) u)
    ((mfderiv D₂ S i (Y.toFun y)).comp (Y.paramD y) w) = _
  erw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds hn,← hd,
    show i (Y.toFun y) = R.label s (H.parameter s.val y) from congrFun he y]
  exact label_metric hg s _ _ _

end Area

attribute [local instance] UnitPhase.leafCountable

include hl hg in
theorem section_integral {f : Model → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (R.normalReadout p) ∂(N).sectionMeasure s.val v) =
      ∫⁻ x, f (s.val,x) ∂H.area s.val := by
  letI := ((N).embedded s v).charted
  letI := ((N).embedded s v).manifold
  let q := Face.point P θ v s
  let e := (Z).coordinates q
  have he : e ∈ maximalAtlas D₂ ∞ ((N).sectionDomain s v) :=
    subset_maximalAtlas (show e ∈ atlas Plane ((N).sectionDomain s v) from ⟨Z,q,rfl⟩)
  let Y := MetricCoordinates.ofOpen e.symm
    ((contMDiffOn_symm_of_mem_maximalAtlas he).of_le (by simp))
    ((contMDiffOn_of_mem_maximalAtlas he).of_le (by simp))
  let G := inducedField D₂ A j R.g
  let g := (N).section_metric s v
  have hm := hf.comp R.normalReadout_embedding.measurable
  have hi := g.toSmoothMetric.lintegral_volumeMeasure (b₂) Y
    (hm.comp ((N).section_embedding s v).continuous.measurable) (fun _ _ => mem_univ _)
  have hy : Y.source = univ := eq_univ_of_forall (fun _ => mem_univ _)
  have hd (y : Plane) : Y.density (b₂) G y = H.weight (s.val,y) := by
    rw [g.chart_density (b₂) Y (show y ∈ Y.source by rw [hy]; exact mem_univ _),
      SpatialCap.Face.weight,SpatialCap.Face.gram]
    congr 2
    ext a b
    simp only [Chart.gram_apply,Matrix.of_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rw [(N).section_metric_eq s v]
    exact form H hg s Y Subtype.val ((N).embedded s v).inclusion_smooth
      (funext fun z => section_param P θ v H hl s z) hy _ (Sobolev.axis a) (Sobolev.axis b)
  erw [(N).lintegral_section s v hm]
  erw [H.area_integral s.property (hf.comp measurable_prodMk_left)]
  refine hi.trans ?_
  rw [hy,Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  have hx : j (Y.toFun y) = R.Y (s.val,H.parameter s.val y) :=
    section_inclusion P θ v H hl s y
  change f (R.normalReadout (j (Y.toFun y))) * ENNReal.ofReal (Y.density (b₂) G y) = _
  rw [hd,hx,R.normalReadout_Y (show (s.val,H.parameter s.val y) ∈ SpatialCap.slab from
    ⟨s.property,mem_univ _⟩),mul_comm]
  rfl

end Curvature.Registration.UnitPhase.JetMeasure
