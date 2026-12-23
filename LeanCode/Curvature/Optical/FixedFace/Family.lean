import Curvature.Optical.FixedFace.Bridge
import Curvature.Optical.Lapse.Bounds.Sheet
import Curvature.Optical.ShortNull.Leaf
import Curvature.Optical.ShortNull.Surface.Area

/-!
# The slice maps as leaf charts and as a chart family

For `st:fm109-2:fixed-face-data`. Each slice map is a leaf chart for U in the sense of the trace
lemma, and the jointly smooth family over `[0,s]` is a chart family of the lapse estimates. The
areas of both are the section areas of the face, and the sheet measure is `dt dA_t`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Bel.Phase (split)
open Cylinder (Base domain)
open Heat.Plane (X)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s t : ℝ} {z : Base}

/-- The slice map as a leaf chart for the scalar U. -/
def leafChart (ht : t ∈ Icc 0 S) :
    ShortNull.LeafChart 𝓘(ℝ,ChartSpace) (B.leafMetric t) (fun x => C.U (t,x)) K where
  riemannian := B.leaf_riemannian ht
  one_le := C.one_le
  map := C.Φ t
  level := C.level t ht
  bounds w u := by
    rw [mfderiv_eq_fderiv]
    exact C.comparable t ht w u

variable (hs : s ∈ Ioc 0 S)

theorem section_deriv (ht : t ∈ Icc 0 S) (y w : X) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ChartSpace) ((C.leafChart ht).chart v).map y w =
      fderiv ℝ (C.Φ t) (v,y) (0,w) := by
  refine ((C.leafChart ht).level_deriv v y w).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

theorem leaf_plane (ht : t ∈ Icc 0 s) (y : X) :
    ((C.leafChart ⟨ht.1,ht.2.trans hs.2⟩).chart v).plane.g y = ((C.plane v hs).P t).g y := by
  refine Eq.trans ?_ (C.sections_eq v hs ht y).symm
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun w' => ?_
  rw [ShortNull.SurfaceChart.plane_apply,C.section_deriv,C.section_deriv,gamma_apply]
  rfl

theorem comparable_measure {P Q : Heat.Plane.Comparable K} (h : ∀ y, P.g y = Q.g y) :
    P.μ = Q.μ := by
  change Measure.withDensity _ _ = Measure.withDensity _ _
  congr 1
  funext y
  rw [Heat.Plane.Comparable.ρ,Heat.Plane.Comparable.ρ,
    show P.matrix y = Q.matrix y by simp only [Heat.Plane.Comparable.matrix,h]]

/-- Norms over the section, in the trace lemma and on the face. -/
theorem leaf_norm {F : Type*} [NormedAddCommGroup F] (ht : t ∈ Icc 0 s) (f : ChartSpace → F)
    (p : ℝ≥0∞) : eLpNorm f p ((C.leafChart ⟨ht.1,ht.2.trans hs.2⟩).chart v).area =
      eLpNorm (fun y => f (C.Φ t (v,y))) p ((C.plane v hs).area t) := by
  rw [ShortNull.SurfaceChart.eLpNorm_area,comparable_measure (C.leaf_plane v hs ht)]
  rfl

/-- The slice maps over `[0,s]` as a chart family of the lapse estimates. -/
def chartFamily : B.ChartFamily K 0 s where
  lower := le_rfl
  order := hs.1.le
  upper := hs.2
  map t := split.symm.toDiffeomorph.trans (C.Φ t)
  smooth := by
    have hj : ContDiff ℝ ∞ (fun z : ℝ × ChartSpace => ((z.1,split.symm z.2) : ℝ × (ℝ × X))) :=
      contDiff_fst.prodMk (split.symm.contDiff.comp contDiff_snd)
    exact C.joint.smooth.comp hj.contDiffOn fun z hz =>
      ⟨⟨hz.1.1,hz.1.2.trans hs.2⟩,mem_univ _⟩
  comparable t ht x w := by
    have hd : mfderiv 𝓘(ℝ,ChartSpace) 𝓘(ℝ,ChartSpace)
        (split.symm.toDiffeomorph.trans (C.Φ t)) x w =
        fderiv ℝ (C.Φ t) (split.symm x) (split.symm w) := by
      rw [mfderiv_eq_fderiv]
      have h := ((C.Φ t).contMDiff.contDiff.differentiable (by simp) (split.symm x)).hasFDerivAt
      exact DFunLike.congr_fun (h.comp x split.symm.hasFDerivAt).fderiv w
    have h := C.comparable t ⟨ht.1,ht.2.trans hs.2⟩ (split.symm x) (split.symm w)
    have hn := Lapse.Data.norm_split_sq (split.symm w)
    rw [split.apply_symm_apply] at hn
    rw [← hn] at h
    change K⁻¹ * ‖w‖^2 ≤ B.g (t,C.Φ t (split.symm x)) (mfderiv _ _ _ x w) (mfderiv _ _ _ x w) ∧
      B.g (t,C.Φ t (split.symm x)) (mfderiv _ _ _ x w) (mfderiv _ _ _ x w) ≤ K * ‖w‖^2
    rw [hd]
    exact h

theorem family_plane (t : ℝ) (y : X) :
    Lapse.ChartData.plane ((C.chartFamily hs).map t) v y = C.Φ t (v,y) := by
  change C.Φ t (split.symm (split (v,y))) = _
  rw [split.symm_apply_apply]

theorem family_point (z : Base) : (C.chartFamily hs).point v z = C.faceIn v z :=
  Prod.ext rfl (C.family_plane v hs z.1 z.2)

theorem family_density (hz : z ∈ domain s) :
    (C.chartFamily hs).density v z = ((C.plane v hs).P z.1).ρ z.2 := by
  have hz' := times_mem hs hz
  have he : Lapse.ChartData.plane ((C.chartFamily hs).map z.1) v = fun y => C.Φ z.1 (v,y) :=
    funext (C.family_plane v hs z.1)
  rw [Lapse.Data.ChartFamily.density,he,CoordinateDensity.density,Heat.Plane.Comparable.ρ]
  congr 2
  ext i j
  rw [Heat.Plane.Comparable.matrix,Matrix.of_apply,C.plane_metric v hs hz,C.cylinder_γ v hs hz,
    gamma_apply]
  have h (w : X) : mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ChartSpace) (fun y => C.Φ z.1 (v,y)) z.2 w =
      fderiv ℝ (C.Φ z.1) (v,z.2) (0,w) := C.section_deriv v hz' z.2 w
  rw [CoordinateDensity.matrix_apply,inducedField_apply,h,h]
  simp only [Sobolev.axis]
  rfl

theorem section_embedding (ht : t ∈ Icc 0 S) :
    MeasurableEmbedding fun y : X => C.Φ t (v,y) :=
  ((C.leafChart ht).chart v).measurableEmbedding

/-- The section area of the chart family is the section area of the face. -/
theorem family_area (ht : t ∈ Icc 0 s) : (C.chartFamily hs).area v t =
    ((C.plane v hs).area t).map fun y => C.Φ t (v,y) := by
  have he : Lapse.ChartData.plane ((C.chartFamily hs).map t) v = fun y => C.Φ t (v,y) :=
    funext (C.family_plane v hs t)
  rw [Lapse.Data.ChartFamily.area,he]
  congr 1
  change Measure.withDensity _ _ = Measure.withDensity _ _
  congr 1
  funext y
  rw [C.family_density v hs (z := (t,y)) ⟨ht,mem_univ _⟩]

theorem family_norm {F : Type*} [NormedAddCommGroup F] (ht : t ∈ Icc 0 s) (f : ChartSpace → F)
    (p : ℝ≥0∞) : eLpNorm f p ((C.chartFamily hs).area v t) =
      eLpNorm (fun y => f (C.Φ t (v,y))) p ((C.plane v hs).area t) := by
  rw [C.family_area v hs ht]
  exact (C.section_embedding v ⟨ht.1,ht.2.trans hs.2⟩).eLpNorm_map_measure

theorem family_sheet : (C.chartFamily hs).sheet v = (C.plane v hs).μ.map (C.faceIn v) := by
  have hp : (C.chartFamily hs).point v = C.faceIn v := funext (C.family_point v hs)
  rw [Lapse.Data.ChartFamily.sheet,hp]
  congr 1
  have h : (volume.restrict (Icc 0 s)).prod (volume : Measure X) = volume.restrict (domain s) := by
    change _ = (volume.prod volume).restrict (Icc 0 s ×ˢ univ)
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  change _ = ((volume.restrict (Icc 0 s)).prod (volume : Measure X)).withDensity _
  rw [h]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (domain_measurable s)] with z hz
  rw [C.family_density v hs hz]

theorem domain_ae : ∀ᵐ z ∂(C.plane v hs).μ, z ∈ domain s := by
  rw [C.plane_μ v hs]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (domain_measurable s))

theorem faceIn_measurable : AEMeasurable (C.faceIn v) (C.plane v hs).μ := by
  have h : AEMeasurable (C.faceIn v) (volume.restrict (domain s)) :=
    (C.faceIn_on v hs).continuousOn.aemeasurable (domain_measurable s)
  rw [C.plane_μ v hs]
  exact h.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Norms over the sheet of the chart family are the `dt dA_t` norms of the face. -/
theorem sheet_norm {f : ChartPoint → ℝ} (hf : ContinuousOn f (Lapse.slab S)) (p : ℝ≥0∞) :
    eLpNorm f p ((C.chartFamily hs).sheet v) =
      eLpNorm (fun z => f (C.faceIn v z)) p (C.plane v hs).μ := by
  have hm := C.faceIn_measurable v hs
  have hs' : MeasurableSet (Lapse.slab S) := measurableSet_Icc.prod MeasurableSet.univ
  have ha : ∀ᵐ z ∂(C.plane v hs).μ.map (C.faceIn v), z ∈ Lapse.slab S := by
    refine (ae_map_iff hm hs').mpr ?_
    filter_upwards [C.domain_ae v hs] with z hz
    exact C.faceIn_maps v hs hz
  rw [C.family_sheet v hs]
  refine eLpNorm_map_measure ?_ hm
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hf.aestronglyMeasurable hs'

/-- The weighted face measure is at most the measure `dt dA_t`, since the lapse is at most one. -/
theorem ν_le : (C.plane v hs).ν ≤ (C.plane v hs).μ := by
  refine (withDensity_mono (g := fun _ => 1) ?_).trans (by rw [withDensity_const,one_smul])
  filter_upwards [C.domain_ae v hs] with z hz
  exact ENNReal.ofReal_le_one.mpr ((C.plane v hs).lapse z hz).2

end Curvature.Optical.FixedFace.Charts
