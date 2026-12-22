import Curvature.Initial.SpatialImprovement.Rotation
import Curvature.Initial.Annulus.Auxiliary
import Curvature.Initial.NormalLapseEstimate.Basic

/-!
# The forcing hypothesis in the rotated axes

For `st:PI-regx:forced-strip:improve`, retain the same pointwise
constant supplied for the auxiliary metric and second form. The
absolute scalar defect is dropped only after its differentiated
length has been transported.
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

open Continuity.GeometricRotation (sum_frame bilinear)
open Annulus (E J jLength covJ covJLength dELength defectLength Parameters CutoffInput)
open Extension.Classical (Choices Setup)

def momentumForm (g k : Field) (x : Ambient) : Chart.Form Ambient :=
  (innerSL ℝ).comp (fderiv ℝ (J g k) x) -
    (ContinuousLinearMap.compL ℝ Ambient Ambient ℝ (innerSL ℝ (J g k x))).comp
      (Chart.christoffel (field g) x)

theorem momentumForm_apply (g k : Field) (x v w : Ambient) :
    momentumForm g k x v w = covJ g k x v w := rfl

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {g k : Field} {R : ℝ} (h : Parabolic.Graph.Data R g k)
local notation "L" => euclideanOperator Q

include hQ h

theorem jLength_rotate (x : Ambient) :
    jLength (rotate Q g) (rotate Q k) x = jLength g k (L x) := by
  simp only [jLength,momentum_rotate hQ h]
  exact congrArg Real.sqrt (sum_frame hQ (h.positive (L x)) (innerSL ℝ (J g k (L x))))

theorem covJLength_rotate (x : Ambient) :
    covJLength (rotate Q g) (rotate Q k) x = covJLength g k (L x) := by
  have he : covJ (rotate Q g) (rotate Q k) x = fun u v => covJ g k (L x) (L u) (L v) :=
    funext fun u => funext fun v => covJ_rotate hQ h x u v
  rw [covJLength,covJLength,he]
  exact bilinear hQ (h.positive (L x)) (momentumForm g k (L x))

theorem dELength_rotate (hE : ContDiff ℝ ∞ (E g k)) (x : Ambient) :
    dELength (rotate Q g) (rotate Q k) x = dELength g k (L x) := by
  have he : E (rotate Q g) (rotate Q k) = E g k ∘ (euclideanOperator Q) :=
    funext (scalar_rotate hQ h)
  rw [dELength,dELength,he,fderiv_comp x (hE.differentiable (by simp) _)
    (euclideanOperator Q).differentiableAt,ContinuousLinearMap.fderiv]
  exact congrArg Real.sqrt (sum_frame hQ (h.positive (L x)) (fderiv ℝ (E g k) (L x)))

theorem defectLength_rotate (hE : ContDiff ℝ ∞ (E g k)) (x : Ambient) :
    defectLength (rotate Q g) (rotate Q k) x = defectLength g k (L x) := by
  rw [defectLength,defectLength,scalar_rotate hQ h,dELength_rotate hQ h hE,
    jLength_rotate hQ h,covJLength_rotate hQ h]

omit h
variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem defect {CD : ℝ} (hd : ∀ x, defectLength D.g D.k x ≤ CD * D.d.η.toReal)
    (b : ℝ) (f : Label → ℝ) :
    NormalLapseEstimate.Defect b D.d.η.toReal (rotate Q D.g) (rotate Q D.k) f CD := by
  intro w _
  let x := Φ f w
  have hh := (defectLength_rotate hQ D.graph_data (Annulus.Auxiliary.smooth_defects D).1 x).trans_le
    (hd (L x))
  refine le_trans ?_ hh
  unfold defectLength
  linarith only [abs_nonneg (E (rotate Q D.g) (rotate Q D.k) x)]

end Curvature.Initial.SpatialImprovement
