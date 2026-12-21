import Curvature.Initial.Continuity.Data
import Curvature.Initial.Local.Rotation.Basic

/-!
# Rotation of the positive inverse square root

Item (A2) in `st:initial-cont:setting` allows either orientation.
The canonical frame of a rotated metric, expressed back in the
original axes, has its columns mixed by the given orthogonal matrix.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.GeometricRotation
open Parabolic.Graph (Ambient)
open RicciCoordinates (Mat)
open Sobolev (axis)

variable {Q G : Mat 3} (hQ : Qᵀ * Q = 1)
include hQ

theorem positive (hG : G.PosDef) : (Qᵀ * G * Q).PosDef :=
  Local.rotate_positive hQ (g := fun _ => G) (fun _ => hG) 0

theorem root_eq (hG : G.PosDef) :
    invRoot (Qᵀ * G * Q) = Qᵀ * invRoot G * Q := by
  refine (MatrixBounds.square_root (positive hQ hG).inv).unique
    ⟨invRoot_pos (positive hQ hG),invRoot_sq (positive hQ hG)⟩
    ⟨positive hQ (invRoot_pos hG),?_⟩
  have ht : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hQ,
    Matrix.inv_eq_right_inv hQ,pow_two]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Qᵀ,ht,Matrix.one_mul,
    ← Matrix.mul_assoc (invRoot G) (invRoot G),← sq,invRoot_sq hG]

theorem frame_eq (hG : G.PosDef) (i : Fin 3) :
    euclideanOperator Q (frame (Qᵀ * G * Q) i) =
      euclideanOperator (invRoot G) (euclideanOperator Q (axis i)) := by
  rw [frame,root_eq hQ hG,euclideanOperator_mul,euclideanOperator_mul,
    ← euclideanOperator_mul,mul_eq_one_comm.mp hQ,euclideanOperator_one]

end Curvature.Initial.Continuity.GeometricRotation
