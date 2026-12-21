import Curvature.Registration.StripData
import Curvature.SpatialCap.Setting.Basic

/-!
# Full normal coordinates on the terminal reference

For st:fm188-1:family the coordinate frame is the differential of
the supplied normal product at every point of the closed unit slab.
It is independent of the strip width and the comparison constants.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace UnitSlab
variable (R : UnitSlab true) {z : Model}

def coordMetric (z : Model) : Chart.Form Model :=
  pullForm (R.frame z.1 z.2) (R.g (R.Y z))

def coordT (z : Model) : Model :=
  (R.frame z.1 z.2).inverse (R.T (R.Y z))

theorem coordMetric_apply (z u v : Model) :
    R.coordMetric z u v =
      R.g (R.Y z) (R.frame z.1 z.2 u) (R.frame z.1 z.2 v) := rfl

theorem coordMetric_symm (z u v : Model) : R.coordMetric z u v = R.coordMetric z v u :=
  R.slab.metric.symm _ _ _

theorem coord_invertible (hz : z ∈ SpatialCap.slab) : (R.frame z.1 z.2).IsInvertible :=
  R.frame_invertible ⟨z.1,hz.1⟩ z.2

theorem coordT_push (hz : z ∈ SpatialCap.slab) :
    R.frame z.1 z.2 (R.coordT z) = R.T (R.Y z) :=
  (R.coord_invertible hz).self_apply_inverse _

theorem coordT_unit (hz : z ∈ SpatialCap.slab) : R.coordMetric z (R.coordT z) (R.coordT z) = -1 := by
  rw [R.coordMetric_apply,R.coordT_push hz]
  exact normal_unit (R.slab.timelike _)

theorem coordT_pair (hz : z ∈ SpatialCap.slab) (u : Model) :
    R.coordMetric z (R.coordT z) u = -R.n (R.Y z) * u.1 := by
  rw [R.coordMetric_apply,R.coordT_push hz]
  have ht : mvfderiv A R.τ (R.Y z) (R.frame z.1 z.2 u) = u.1 :=
    R.frame_time_read ⟨_,hz.1⟩ z.2 u.2 u.1
  rw [← ht]
  change R.g (R.Y z) (normal A R.g R.τ (R.Y z)) _ = _
  rw [normal,map_smul,smul_apply,smul_eq_mul,R.slab.metric.gradient_pairing]

theorem frame_eq_mfderivWithin_Y (hz : z ∈ SpatialCap.slab) :
    R.frame z.1 z.2 = mfderivWithin D₄ A R.Y SpatialCap.slab z := by
  let L := mvfderiv A R.coordinates.toFun (R.Y z)
  have he : EqOn (R.coordinates.toFun ∘ R.Y) Einstein.spacetime SpatialCap.slab := by
    rintro ⟨a,x⟩ ha
    let s : R.J := ⟨a,ha.1⟩
    change Einstein.point (R.τ (R.Y (a,x))) (R.P (R.Y (s.val,x))) = _
    rw [R.Y_time s.property,R.product_left]
    rfl
  have hd : MDifferentiableWithinAt D₄ A R.Y SpatialCap.slab z :=
    (R.Y_smooth z hz).mdifferentiableWithinAt (by simp)
  have hu := SpatialCap.slab_unique z hz
  have H := mfderiv_comp_mfderivWithin z (R.coordinate_forward.mdifferentiable (by simp) _)
    hd hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),
    Einstein.spacetime.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu] at H
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨w,hw⟩ := (R.coord_invertible hz).surjective
    (mfderivWithin D₄ A R.Y SpatialCap.slab z u)
  have hh : Einstein.spacetime u = L (mfderivWithin D₄ A R.Y SpatialCap.slab z u) :=
    DFunLike.congr_fun H u
  rw [← hw] at hh
  have he' : L (R.frame z.1 z.2 w) = Einstein.spacetime w :=
    R.frame_read ⟨_,hz.1⟩ z.2 w
  exact (congrArg (R.frame z.1 z.2) (Einstein.spacetime.injective (hh.trans he'))).trans hw

theorem frame_eq_on {D : Set Model} (hu : UniqueDiffOn ℝ D)
    (hs : D ⊆ SpatialCap.slab) (hz : z ∈ D) :
    R.frame z.1 z.2 = mfderivWithin D₄ A R.Y D z := by
  rw [R.frame_eq_mfderivWithin_Y (hs hz)]
  have he : MDifferentiableWithinAt D₄ A R.Y SpatialCap.slab z :=
    (R.Y_smooth z (hs hz)).mdifferentiableWithinAt (by simp)
  exact (mfderivWithin_subset hs (hu _ hz).uniqueMDiffWithinAt he).symm

theorem frame_inverse_read (hz : z ∈ SpatialCap.slab) (v : TangentSpace A (R.Y z)) :
    (R.frame z.1 z.2).inverse v =
      Einstein.spacetime.symm (mvfderiv A R.coordinates.toFun (R.Y z) v) := by
  obtain ⟨w,rfl⟩ := (R.coord_invertible hz).surjective v
  have he : mvfderiv A R.coordinates.toFun (R.Y z) (R.frame z.1 z.2 w) =
      Einstein.spacetime w := R.frame_read ⟨_,hz.1⟩ z.2 w
  rw [(R.coord_invertible hz).inverse_apply_self,he,Einstein.spacetime.symm_apply_apply]

end UnitSlab
end Curvature.Registration
