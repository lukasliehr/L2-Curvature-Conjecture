import Curvature.Initial.FirstOrder.Tensor.Basic

/-!
# Mixed tensor pairings and the orthonormal frame

For `st:fd067-1:graph-first-order`, the trace form uses a metric
matrix in every upper slot and its inverse in every lower slot.
The same pairing is the ordinary sum of products in the metric
frame, for any number of real copies.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field)
open Continuity (region box invRoot invRoot_sq invRoot_pos frame)
open Curvature.Tensor (Entries powerMatrix powerMatrix_mul act_comp)
local notation "action" => Curvature.Tensor.act

variable {m r s : ℕ} {G : Mat 3}

def pair (G : Mat 3) (W V : Entries (Fin 3) r s) : ℝ :=
  Matrix.trace (Wᵀ * action G G⁻¹ V)

theorem power_transpose (n : ℕ) (A : Mat 3) :
    (powerMatrix n A)ᵀ = powerMatrix n Aᵀ := rfl

theorem root_symm (hG : G.PosDef) : (invRoot G)ᵀ = invRoot G :=
  (Matrix.isHermitian_iff_isSymm.mp (invRoot_pos hG).isHermitian).eq

theorem root_inv_symm (hG : G.PosDef) : ((invRoot G)⁻¹)ᵀ = (invRoot G)⁻¹ :=
  (Matrix.isHermitian_iff_isSymm.mp (invRoot_pos hG).inv.isHermitian).eq

theorem root_inv_sq (hG : G.PosDef) : (invRoot G)⁻¹ ^ 2 = G := by
  rw [Matrix.inv_pow',invRoot_sq hG,
    Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'))]

private theorem adjoint (B A : Mat 3) (W Y : Entries (Fin 3) r s) :
    Matrix.trace ((action B A W)ᵀ * Y) = Matrix.trace (Wᵀ * action Bᵀ Aᵀ Y) := by
  simp only [Curvature.Tensor.act,Matrix.transpose_mul,power_transpose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem pair_frame (hG : G.PosDef) (W V : Entries (Fin 3) r s) :
    pair G W V = Matrix.trace ((action (invRoot G)⁻¹ (invRoot G) W)ᵀ *
      action (invRoot G)⁻¹ (invRoot G) V) := by
  rw [adjoint,root_inv_symm hG,root_symm hG,act_comp,
    ← sq,← sq,root_inv_sq hG,invRoot_sq hG]
  rfl

theorem sum_pair (hG : G.PosDef) (W V : Array m r s) :
    ∑ i, pair G (W i) (V i) = ∑ j : Slot m r s,
      component (ortho G W) j * component (ortho G V) j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_frame hG,Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rfl

theorem pair_square (hG : G.PosDef) (W : Array m r s) :
    ∑ i, pair G (W i) (W i) = length G W ^ 2 := by
  rw [sum_pair hG,length_sq]
  simp only [sq]

theorem pair_bound (hG : G.PosDef) (W V : Array m r s) :
    |∑ i, pair G (W i) (V i)| ≤ length G W * length G V := by
  apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg ..) (length_nonneg ..))
  rw [sq_abs,mul_pow,sum_pair hG,length_sq,length_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Curvature.Initial.FirstOrder.Tensor
