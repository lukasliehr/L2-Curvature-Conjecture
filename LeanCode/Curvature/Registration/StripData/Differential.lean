import Curvature.Registration.StripData.Reference
import Curvature.Registration.Scalar.Smooth
import Curvature.Registration.GraphMetric.Reference
import Curvature.Geometry.NormalLapse.Pullback

/-!
# Differentials and ambient metric extensions on the retained reference side

The same smooth product representatives yield the chart differential and
the local smooth extensions of the chart metric at every terminal point.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitSlab
open Harmonic (X)
open Temporal (Leaf Model)
open Scalar (Target)
open Einstein (spacetime point spacePart)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "D" => 𝓘(ℝ,Model)
variable (R : UnitSlab true)

theorem extensions : HasChartExtensions A D₄ R.coordinates.toFun := by
  intro p a b ha _
  obtain ⟨f,W,h⟩ := R.forward_germ p a ha
  refine ⟨f,W,h.isOpen,h.mem,h.smooth,?_,?_⟩
  · rw [extChartAt_model_space_eq_id]
    exact fun _ _ _ => mem_univ _
  · intro q hq hu
    rw [h.agrees q hq hu,extChartAt_model_space_eq_id,extChartAt_model_space_eq_id]

theorem coordinate_unique : UniqueDiffOn ℝ R.coordinates.target := by
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  have H : R.coordinates.target = {z | L z ≤ 0} ∩ {z | -1 < L z} := by
    ext z
    exact and_comm
  rw [H]
  apply UniqueDiffOn.inter _ (isOpen_lt continuous_const L.continuous)
  apply uniqueDiffOn_convex (convex_halfSpace_le L.toLinearMap.isLinear 0)
  refine ⟨point (-1) 0,interior_maximal (show {z | L z < 0} ⊆ {z | L z ≤ 0} from
    fun _ hz => (show L _ < 0 from hz).le) (isOpen_lt L.continuous continuous_const) ?_⟩
  change point (-1) 0 0 < 0
  rw [Einstein.point_time]
  norm_num

def frame (s : ℝ) (x : X) := Scalar.frame A R.g R.τ R.Y (chartAt X x) s x

theorem frame_invertible (s : R.J) (x : X) : (R.frame s.val x).IsInvertible :=
  Scalar.frame_invertible R.product (chart_mem_maximalAtlas x) s.property (mem_chart_source _ _)

theorem frame_read (s : R.J) (x : X) (v : Model) :
    mvfderiv A R.coordinates.toFun (R.Y (s.val,x)) (R.frame s.val x v) = spacetime v := by
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas _
  let f := fun z => (Scalar.components A R.g R.τ R.Y χ R.coordinates.toFun
    (fun p => mvfderiv A R.coordinates.toFun p) z).1
  have he : EqOn f spacetime (R.J.carrier ×ˢ χ.target) := by
    rintro ⟨u,y⟩ hu
    let r : R.J := ⟨u,hu.1⟩
    change point (R.τ (R.Y (u,y))) (R.P (R.Y (r.val,y))) = point u y
    rw [R.Y_time hu.1,R.product_left]
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hz : (s.val,χ x) ∈ R.J.carrier ×ˢ χ.target := ⟨s.property,χ.map_source hx⟩
  have h := Scalar.components_deriv (L := fun p => mvfderiv A R.coordinates.toFun p)
    R.product R.extensions hχ s.property hx v
  change fderivWithin ℝ f _ (s.val,χ x) v = _ at h
  rw [fderivWithin_congr he (he hz),
    spacetime.hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((R.J.uniqueDiff.prod χ.open_target.uniqueDiffOn) _ hz)] at h
  exact h.symm

theorem frame_spatial (s : R.J) (x v : X) :
    R.frame s.val x (0,v) =
      mfderiv S A (R.j s) (R.label s x) (mfderiv S S (R.label s) x v) := by
  rw [frame,Scalar.frame_space]
  have hi : mfderiv S S (chartAt X x).symm (chartAt X x x) v = v := by
    change mfderiv S S id x v = _
    rw [mfderiv_id]
    rfl
  rw [hi]
  exact mfderiv_comp_apply x ((R.slab.level s).smooth.mdifferentiable (by simp) _)
    ((R.label s).mdifferentiable (by simp) _) v

theorem cap_frame {z : Target} (hz : z ∈ R.coordinates.target) (v : Target) :
    capParamD A R.coordinates z v = R.frame (z 0) (spacePart z) (spacetime.symm v) := by
  let s : R.J := ⟨z 0,⟨hz.1.le,hz.2⟩⟩
  have h := mfderiv_comp_mfderivWithin z (R.coordinate_forward.mdifferentiable (by simp) _)
    ((R.coordinate_smooth _ hz).mdifferentiableWithinAt (by simp))
    (R.coordinate_unique _ hz).uniqueMDiffWithinAt
  have he : EqOn (R.coordinates.toFun ∘ R.coordinates.invFun) id R.coordinates.target :=
    fun _ h => R.coordinates.right_inv' h
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),
    fderivWithin_id (R.coordinate_unique _ hz)] at h
  obtain ⟨w,hw⟩ := (R.frame_invertible s (spacePart z)).surjective
    (capParamD A R.coordinates z v)
  have he' : v = mvfderiv A R.coordinates.toFun (R.Y (s.val,spacePart z))
      (capParamD A R.coordinates z v) := DFunLike.congr_fun h v
  rw [← hw,R.frame_read] at he'
  rw [← hw,he',spacetime.symm_apply_apply]

theorem cap_velocity {z : Target} (hz : z ∈ R.coordinates.target) :
    capParamD A R.coordinates z (Sobolev.axis 0) =
      R.n (R.coordinates.invFun z) • R.T (R.coordinates.invFun z) := by
  rw [R.cap_frame hz,← Einstein.spacetime_time,spacetime.symm_apply_apply,frame,
    Scalar.frame_time]
  rfl

theorem cap_spatial {z : Target} (hz : z ∈ R.coordinates.target) (v : X) :
    let s : R.J := ⟨z 0,⟨hz.1.le,hz.2⟩⟩
    capMetric A R.g R.coordinates z (point 0 v) (point 0 v) =
      inducedField S S (R.label s) (R.γ s) (spacePart z) v v := by
  intro s
  change R.g (R.coordinates.invFun z) (capParamD A R.coordinates z (spacetime (0,v)))
    (capParamD A R.coordinates z (spacetime (0,v))) = _
  rw [R.cap_frame hz,spacetime.symm_apply_apply]
  change R.g _ (R.frame s.val _ _) (R.frame s.val _ _) = _
  rw [R.frame_spatial]
  rfl

theorem cap_germ {z : Target} (hz : z ∈ R.coordinates.target) :
    Coarea.ExtendsAt ∞ R.coordinates.target z (capMetric A R.g R.coordinates) := by
  let a := R.coordinates.invFun z
  let χ := chartAt X (spacePart z)
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas _
  have ha := mem_extChartAt_source (I := A) a
  obtain ⟨C,hC⟩ := R.product.chart χ hχ (z 0) ⟨hz.1.le,hz.2⟩ (spacePart z)
    (mem_chart_source _ _) a ha
  obtain ⟨B,V,hB⟩ := R.slab.metric.toSmoothMetric.local_extension a a ha
  let U := spacetime.symm ⁻¹' (C.D ∩ C.f ⁻¹' V)
  have ho : IsOpen U := (C.smooth.continuousOn.isOpen_inter_preimage
    C.isOpen hB.metric.isOpen).preimage spacetime.symm.continuous
  have hm : z ∈ U := by
    refine ⟨hC,?_⟩
    have he : C.f (spacetime.symm z) = extChartAt A a a :=
      C.agrees (z 0) ⟨hz.1.le,hz.2⟩ (spacePart z) (mem_chart_source _ _) hC
    rw [mem_preimage,he]
    exact hB.mem
  let G := fun w => pullForm spacetime.symm.toContinuousLinearMap (C.raw B (spacetime.symm w))
  refine ⟨G,U,ho,hm,?_,?_⟩
  · apply (Atlas.smooth_entries_iff (finBasis ℝ Target)).mp
    intro i j
    have H := (C.raw_smooth hB.metric).comp spacetime.symm.contDiff.contDiffOn
      (mapsTo_preimage _ _)
    exact (H.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  · intro w hw
    have ht : w 0 ∈ R.J.carrier := ⟨hw.1.1.le,hw.1.2⟩
    have hx : spacePart w ∈ χ.source := mem_univ _
    have hi : R.coordinates.invFun w ∈ (extChartAt A a).source :=
      C.maps (w 0) ht (spacePart w) hx hw.2.1
    have he : C.f (spacetime.symm w) = extChartAt A a (R.coordinates.invFun w) :=
      C.agrees (w 0) ht (spacePart w) hx hw.2.1
    have hV : extChartAt A a (R.coordinates.invFun w) ∈ V := he ▸ hw.2.2
    have hd (v : Target) :
        fderiv ℝ C.f (spacetime.symm w) (spacetime.symm v) =
          chartD A a (R.coordinates.invFun w) (capParamD A R.coordinates w v) := by
      rw [R.cap_frame hw.1]
      exact (DFunLike.congr_fun (Scalar.frame_chart R.product hχ ht hx C hw.2.1)
        (spacetime.symm v)).symm
    ext u v
    change B (C.f (spacetime.symm w)) (fderiv ℝ C.f (spacetime.symm w) (spacetime.symm u))
      (fderiv ℝ C.f (spacetime.symm w) (spacetime.symm v)) = _
    rw [he,hd,hd,hB.eval hi hV]
    rfl

end Curvature.Registration.UnitSlab
