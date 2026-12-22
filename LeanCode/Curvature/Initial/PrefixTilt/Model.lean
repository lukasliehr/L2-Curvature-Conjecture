import Curvature.Initial.PrefixTilt.Decay
import Curvature.Initial.PrefixLevels
import Curvature.Initial.Structure.NormalDerivatives.Estimate

/-!
# The level frame in Cartesian coordinates

For `st:PI-regx:forced-strip:tilt`, use the actual orthonormal
frame of the metric to evaluate the intrinsic lengths. Work
on the entire open inverse chart before taking any derivative.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PrefixTilt.Model
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame invRoot length)
open SpatialBounds (thetaSize)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}
    (h : GraphExtension.Chart g k b c (plus f))

include h in
theorem level : LocalLevels.Data (Local.ambient g) (U c (plus f)) (time c (plus f)) :=
  PrefixLevels.data h.rising (Local.of_radius h.prepared.toData)

private def equiv (x : Ambient) : Ambient ≃ₗ[ℝ] Ambient :=
  let A := invRoot (g x)
  let hA := (isUnit_iff_ne_zero.mpr (Continuity.invRoot_pos (h.prepared.positive x)).det_pos.ne')
  LinearEquiv.ofLinear (euclideanOperator A).toLinearMap (euclideanOperator A⁻¹).toLinearMap
    (by ext1 v; change euclideanOperator A (euclideanOperator A⁻¹ v) = v
        rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ hA,euclideanOperator_one])
    (by ext1 v; change euclideanOperator A⁻¹ (euclideanOperator A v) = v
        rw [← euclideanOperator_mul,Matrix.nonsing_inv_mul _ hA,euclideanOperator_one])

def fr (x : Ambient) : Basis (Fin 3) ℝ (TangentSpace I x) :=
  (RicciCoordinates.basis 3).map (equiv h x)

theorem fr_apply (x : Ambient) (i : Fin 3) :
    (fr h x i : Ambient) = frame (g x) i := by
  rw [fr,Basis.map_apply,RicciCoordinates.basis_apply]
  rfl

theorem ortho (x : Ambient) :
    Observer.OrthoFrame (ι := Fin 3) (Local.ambient g x).toBilinForm (fr h x) := by
  intro i j
  change form (g x) (fr h x i) (fr h x j) = _
  rw [fr_apply,fr_apply,frame,frame,Continuity.frame_pairing (h.prepared.positive x)]
  simp [axis,EuclideanSpace.inner_single_right,eq_comm]

include h

theorem length_sq (x v : Ambient) : length (g x) v ^ 2 = form (g x) v v := by
  rw [length,Real.sq_sqrt]
  by_cases hv : v = 0
  · simp [hv]
  exact (Parabolic.Graph.form_positive (h.prepared.positive _) hv).le

theorem parseval (x v : Ambient) :
    length (g x) v ^ 2 = ∑ j, form (g x) v (frame (g x) j)^2 := by
  rw [length_sq h]
  have he := LocalLevels.Data.NormalDerivatives.g_sq (ortho h x) v
  change form (g x) v v = ∑ j, form (g x) v (fr h x j)^2 at he
  simpa only [fr_apply] using he

theorem normal_eq (hx : x ∈ U c (plus f)) :
    LocalLevels.normal (Local.ambient g) (time c (plus f)) x =
      GraphExtension.normal c g (plus f) x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact (PrefixLevels.normal_eq h.rising (Local.of_radius h.prepared.toData) hz).trans
    (h.normal_value hz).symm

theorem lapse_eq (hx : x ∈ U c (plus f)) :
    LocalLevels.lapse (Local.ambient g) (time c (plus f)) x =
      GraphExtension.lapse c g (plus f) x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact (PrefixLevels.lapse_eq h.rising (Local.of_radius h.prepared.toData) hz).trans
    ((h.rising.lapse_value g hz).trans (h.lapse_value hz).symm)

theorem projection_eq (hx : x ∈ U c (plus f)) (v : Ambient) :
    LocalLevels.proj (Local.ambient g) (time c (plus f)) x v =
      GraphExtension.projection c g (plus f) x v := by
  rw [LocalLevels.proj_apply,normal_eq h hx]
  rfl

end Curvature.Initial.PrefixTilt.Model
