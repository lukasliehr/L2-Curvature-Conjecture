import Curvature.Einstein.BottomConstraints.Block
import Curvature.Exterior.Comparison
import Curvature.Exterior.GraphInverse
import Curvature.Registration.SmallGraph.Bounds.Basic

/-!
# The spatial projection of a comparison chart

In Lemma 70.9 (`st:fd094-1:graph-domain`), even at a cap the
spatial derivative comes from restricting the full differential of
the isometry. Its kernel is zero since any image in the time axis
has nonpositive squared length, whereas the slices are spacelike.
-/

open Metric Set
open scoped ContDiff Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector point spacePart spacetime metric)
open Einstein.BottomConstraints (mem_domain ambient_spatial)
open Einstein.CanonicalData (sliceIn spatialOut)
open Sobolev (axis)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C) {t : ℝ} {y : SpatialVector} {z : X}

def projection (q : ℝ × SpatialVector) : SpatialVector := spacePart (d.F (point q.1 q.2))

theorem projection_germ (q) (hq : q ∈ Icc 0 (width f j) ×ˢ ball (0 : SpatialVector) (1/2)) :
    Coarea.ExtendsAt ∞ (Icc 0 (width f j) ×ˢ ball (0 : SpatialVector) (1/2)) q d.projection := by
  have hm : MapsTo spacetime (Icc 0 (width f j) ×ˢ ball (0 : SpatialVector) (1/2)) (source f j) :=
    fun _ h => mem_domain.mpr h
  obtain ⟨F,V,ho,hv,hF,he⟩ := d.map.extendsAt _ (hm hq)
  refine ⟨spatialOut ∘ F ∘ spacetime,_,ho.preimage spacetime.continuous,hv,
    spatialOut.contDiff.comp_contDiffOn (hF.comp spacetime.contDiff.contDiffOn
      (mapsTo_preimage _ _)),?_⟩
  exact fun _ h => congrArg spacePart (he ⟨hm h.1,h.2⟩)

/-- The derivative of the full placement on a fixed time slice. -/
theorem slice_hasFDerivAt (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    HasFDerivAt (fun x => d.F (point t x))
      ((fderivWithin ℝ d.F (source f j) (point t y)).comp sliceIn) y := by
  have hm : MapsTo (point t) (ball (0 : SpatialVector) (1/2)) (source f j) :=
    fun _ hx => mem_domain.mpr ⟨ht,hx⟩
  have hf := Registration.Scalar.smooth_of_germs d.map.extendsAt
  have hd := (hf.differentiableOn (by simp) _ (hm hy)).hasFDerivWithinAt
  have hp : HasFDerivAt (point t) sliceIn y :=
    spacetime.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
  exact (hd.comp y hp.hasFDerivWithinAt hm).hasFDerivAt (isOpen_ball.mem_nhds hy)

theorem projection_hasFDerivAt (ht : t ∈ Icc 0 (width f j))
    (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    HasFDerivAt (fun x => d.projection (t,x))
      (spatialOut.comp ((fderivWithin ℝ d.F (source f j) (point t y)).comp sliceIn)) y :=
  spatialOut.hasFDerivAt.comp y (d.slice_hasFDerivAt ht hy)

theorem projection_deriv (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2))
    (v : SpatialVector) :
    fderiv ℝ (fun x => d.projection (t,x)) y v =
      spacePart (fderivWithin ℝ d.F (source f j) (point t y) (point 0 v)) :=
  DFunLike.congr_fun (d.projection_hasFDerivAt ht hy).fderiv v

include d in
theorem slice_positive (hz : z ∈ source f j) {v : SpatialVector} (hv : v ≠ 0) :
    0 < scaledMetric f j c z (point 0 v) (point 0 v) := by
  have hp := d.input.geometry.definite _ (physical (c := c) hz)
  rw [scaledMetric,ambient_spatial,Parabolic.Graph.form_dot]
  simpa only [star_trivial,Function.comp_apply] using
    hp.dotProduct_mulVec_pos (show v.ofLp ≠ 0 from fun e => hv (WithLp.ofLp_injective 2 e))

theorem time_axis_negative (hz : z ∈ d.O) : metric d.G z (axis 0) (axis 0) < 0 := by
  change RicciCoordinates.form (d.G z).val (axis 0) (axis 0) < 0
  rw [Parabolic.Graph.form_dot]
  exact (d.signature z hz).2.2.1

theorem projection_injective (ht : t ∈ Icc 0 (width f j))
    (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    Function.Injective (fderiv ℝ (fun x => d.projection (t,x)) y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hz : point t y ∈ source f j := mem_domain.mpr ⟨ht,hy⟩
  have hp := d.slice_positive hz hn
  have hneg := d.time_axis_negative (d.contains (d.map.maps hz))
  rw [d.projection_deriv ht hy] at hv
  rw [← d.isometry _ hz,Registration.projection_zero _ hv,
    map_smul (metric d.G _),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)

theorem projection_invertible (ht : t ∈ Icc 0 (width f j))
    (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    (fderiv ℝ (fun x => d.projection (t,x)) y).IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (fun x => d.projection (t,x)) y).toLinearMap
    (d.projection_injective ht hy)).toContinuousLinearEquiv,rfl⟩

theorem projection_motion (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    ‖d.projection (t,y) - y‖ ≤ M*t := by
  have h := (Registration.SmallGraph.Bounds.space_le _).trans
    (d.motion (point t y) (mem_domain.mpr ⟨ht,hy⟩))
  simpa only [projection,Registration.SmallGraph.Bounds.spatial_part_sub,
    Einstein.spacePart_point,Einstein.point_time] using h

/-- The single inverse works on all slices of the same comparison chart. -/
theorem graph_inverse (hshort : M * width f j < 1/32) :
    ∃ Y, GraphInverse (width f j) d.projection Y :=
  Exterior.graph_inverse d.positive hshort d.projection_germ
    (fun _ ht _ hy => d.projection_injective ht hy) (fun _ ht _ hy => d.projection_motion ht hy)

end Curvature.Exterior.Comparison
