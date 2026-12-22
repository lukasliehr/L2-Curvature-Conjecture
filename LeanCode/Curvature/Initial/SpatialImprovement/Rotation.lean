import Curvature.Initial.FluxDerivative.Constraints
import Curvature.Initial.Continuity.GeometricRotation
import Curvature.Initial.Continuity.Rotation.Prepared

/-!
# Rotation of the Cartesian defects

For `st:PI-regx:forced-strip:improve`, the momentum defect
transforms as a covector. Contract the first two slots of the
covariant derivative by polarization in the orthonormal frame.
No orientation condition is required of the orthogonal matrix.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialImprovement
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box frame Prepared)
open RicciCoordinates (Mat form field)
open Local (rotate)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Continuity.GeometricRotation (sum_frame tensor_length covariant bilinear)
open Annulus (E J jLength covJ covJLength dELength defectLength)

variable {Q G : Mat 3} (hQ : Qᵀ * Q = 1) {g k : Field} {R : ℝ} (h : Parabolic.Graph.Data R g k)
local notation "L" => euclideanOperator Q

include hQ

theorem frame_product (hG : G.PosDef) (A B : Ambient →L[ℝ] ℝ) :
    ∑ i, A (L (frame (Qᵀ * G * Q) i)) * B (L (frame (Qᵀ * G * Q) i)) =
    ∑ i, A (frame G i) * B (frame G i) := by
  have he := sum_frame hQ hG (A + B)
  simp only [_root_.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc (2:ℝ),← Finset.mul_sum] at he
  linarith only [he,sum_frame hQ hG A,sum_frame hQ hG B]

theorem trace_three (hG : G.PosDef) (T : Ambient [×3]→L[ℝ] ℝ) (v : Ambient) :
    ∑ i, T ![L (frame (Qᵀ * G * Q) i),L (frame (Qᵀ * G * Q) i),v] =
    ∑ i, T ![frame G i,frame G i,v] := by
  let B (j : Fin 3) := (ContinuousMultilinearMap.apply ℝ _ ℝ ![v]).comp
    (T.curryLeft (axis j)).curryLeft
  have he (u : Ambient) : T ![u,u,v] = ∑ j, u j * B j u := by
    let A := (ContinuousMultilinearMap.apply ℝ _ ℝ ![u,v]).comp T.curryLeft
    change A u = ∑ j, u j * A (axis j)
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg A (Sobolev.sum_coord_axis u)).symm
  simp_rw [he]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    frame_product hQ hG (EuclideanSpace.proj j) (B j)

include h

theorem scalar_rotate (x : Ambient) : E (rotate Q g) (rotate Q k) x = E g k (L x) := by
  rw [FluxDerivative.scalar (Local.of_radius (Continuity.Rotation.data hQ h)),
    FluxDerivative.scalar (Local.of_radius h),tensor_length hQ h.positive,
    (Continuity.Rotation.pullback hQ h.metric h.positive).scalarCurvature_map (mem_univ x)]

theorem momentum_rotate (x v : Ambient) :
    ⟪J (rotate Q g) (rotate Q k) x,v⟫ = ⟪J g k (L x),L v⟫ := by
  rw [FluxDerivative.momentum (Local.of_radius (Continuity.Rotation.data hQ h)),
    FluxDerivative.momentum (Local.of_radius h)]
  simp only [covariant hQ h.metric h.positive h.tensor]
  exact trace_three hQ (h.positive (L x)) (Chart.covDeriv (Chart.christoffel (field g))
    ((Chart.covTwo (E := Ambient)) ∘ field k) (L x)) (L v)

theorem momentum_derivative (x u v : Ambient) :
    ⟪fderiv ℝ (J (rotate Q g) (rotate Q k)) x u,v⟫ =
      ⟪fderiv ℝ (J g k) (L x) (L u),L v⟫ := by
  have hd := FluxDerivative.smooth_momentum (Local.of_radius h)
  have he := FluxDerivative.smooth_momentum
    (Local.of_radius (Continuity.Rotation.data hQ h))
  have ha := (innerSL ℝ v).hasFDerivAt.comp x ((he.differentiable (by simp) x).hasFDerivAt)
  have hb := (innerSL ℝ (L v)).hasFDerivAt.comp x
    (((hd.differentiable (by simp) (L x)).hasFDerivAt).comp x (euclideanOperator Q).hasFDerivAt)
  have hs : (innerSL ℝ v) ∘ J (rotate Q g) (rotate Q k) =
      (innerSL ℝ (L v)) ∘ (J g k ∘ euclideanOperator Q) := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,innerSL_apply_apply,
      innerSL_apply_apply,real_inner_comm,real_inner_comm (J g k (L y))]
    exact momentum_rotate hQ h y v
  rw [hs] at ha
  rw [real_inner_comm,real_inner_comm (L v)]
  exact DFunLike.congr_fun (ha.unique hb) u

theorem covJ_rotate (x u v : Ambient) :
    covJ (rotate Q g) (rotate Q k) x u v = covJ g k (L x) (L u) (L v) := by
  rw [covJ,covJ,momentum_derivative hQ h,momentum_rotate hQ h,
    Continuity.Rotation.christoffel hQ h.metric h.positive]

end Curvature.Initial.SpatialImprovement
