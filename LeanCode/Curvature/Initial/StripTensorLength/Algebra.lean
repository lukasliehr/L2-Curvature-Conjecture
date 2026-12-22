import Curvature.Initial.FirstOrder.Tensor.Pair
import Curvature.Initial.ForcedStrip.Geometry.Tensor
import Curvature.Initial.Continuity.GeometricRotation.Slots

/-!
# Mixed tensor lengths under an orthogonal change of axes

Match the matrix trace pairing for graph tensors with the ordered-word
Euclidean norm used on the strip. The computation also applies to scalar
tensors, and to orthogonal transformations of either orientation.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTensorLength
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open RicciCoordinates (Mat)
open Local (rotate)
open Continuity (times box region frame)
open ForcedStrip
open Curvature.Tensor (Entries act_apply act_comp)
open FirstOrder.Tensor (pair pair_square power_transpose)
open Continuity.GeometricRotation (positive sum_frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {r t : ℕ} {G Q : Mat 3}

theorem pair_length (hG : G.PosDef) (T : AmbientTensor r t) :
    pair G (entries T) (entries T) = Norms.length G T ^ 2 := by
  have hs : (G⁻¹)ᵀ = G⁻¹ := (isHermitian_iff_isSymm.mp hG.inv.isHermitian).eq
  rw [Norms.length_sq hG,pair,Matrix.trace,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Matrix.transpose_apply,act_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  have hev (i j : Fin 3) : G⁻¹ i j = G⁻¹ j i :=
    congrArg (fun A : Mat 3 => A j i) hs
  simp only [Norms.matrix_apply,entries,Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
  rw [show (∏ j, G⁻¹ (L j) (J j)) = ∏ j, G⁻¹ (J j) (L j) from
    Finset.prod_congr rfl fun _ _ => hev _ _]

private theorem adjoint (B A : Mat 3) (W Y : Entries (Fin 3) r t) :
    Matrix.trace ((Tensor.act B A W)ᵀ * Y) = Matrix.trace (Wᵀ * Tensor.act Bᵀ Aᵀ Y) := by
  simp only [Tensor.act,Matrix.transpose_mul,power_transpose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem pair_orthogonal (hQ : Qᵀ * Q = 1) (G : Mat 3) (W : Entries (Fin 3) r t) :
    pair (Qᵀ * G * Q) (Tensor.act Qᵀ Q W) (Tensor.act Qᵀ Q W) = pair G W W := by
  have ht : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [pair,adjoint,transpose_transpose,act_comp,act_comp,pair,
    Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hQ,Matrix.inv_eq_right_inv hQ]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Q Qᵀ,ht,Matrix.one_mul,Matrix.mul_one]

theorem length (hQ : Qᵀ * Q = 1) (hG : G.PosDef)
    (V : FirstOrder.Tensor.Array 1 r t) (T : AmbientTensor r t)
    (he : V 0 = Tensor.act Qᵀ Q (entries T)) :
    FirstOrder.Tensor.length (Qᵀ * G * Q) V = Norms.length G T := by
  apply (sq_eq_sq₀ (FirstOrder.Tensor.length_nonneg ..) (Norms.length_nonneg ..)).mp
  rw [← pair_square (positive hQ hG),Fintype.sum_subsingleton _ 0,
    he,pair_orthogonal hQ,pair_length hG]

end Curvature.Initial.StripTensorLength
