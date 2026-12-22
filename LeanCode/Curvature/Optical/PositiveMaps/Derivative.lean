import Curvature.Optical.PositiveMaps.Basic

/-!
# Momentum derivative of the first component

The matrix is symmetric, even when it is indefinite. The
identity uses only positivity of the particular quadratic value.
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PositiveMaps
open Angular (Space)
open Einstein (Mat Sym symm)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


private theorem first (G : Sym 3) (x v : Space) :
    fderiv ℝ (fun y => ⟪y,euclideanOperator G.val y⟫) x v =
      2 * ⟪euclideanOperator G.val x,v⟫ := by
  change fderiv ℝ (fun y => ⟪id y,euclideanOperator G.val y⟫) x v = _
  rw [fderiv_inner_apply ℝ (f := id) (g := euclideanOperator G.val) differentiableAt_id
    (euclideanOperator G.val).differentiableAt,fderiv_id,ContinuousLinearMap.fderiv]
  simp only [id_eq,ContinuousLinearMap.id_apply]
  have he : ⟪x,euclideanOperator G.val v⟫ = ⟪v,euclideanOperator G.val x⟫ := by
    rw [← Parabolic.Graph.form_inner,← Parabolic.Graph.form_inner,
      RicciCoordinates.form_symm (symm G)]
  rw [he,real_inner_comm v]
  ring

theorem derivative {z : Input} (hz : z ∈ domain) (v : Space) :
    fderiv ℝ (fun y => (Φ (pack (A z) (l z) y)).fst.fst) (P z) v =
      l z * ⟪AP z,v⟫ / √(Q z) := by
  let L := euclideanOperator (A z).val
  let q := fun y : Space => ⟪y,L y⟫
  have hh : DifferentiableAt ℝ q (P z) := differentiableAt_id.inner ℝ L.differentiableAt
  have hp : 0 < q (P z) := hz
  have hd := (hh.hasFDerivAt.sqrt hp.ne').const_mul (l z)
  change fderiv ℝ (fun y => l z * √(q y)) (P z) v =
    l z * ⟪L (P z),v⟫ / √(q (P z))
  rw [hd.fderiv,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    show fderiv ℝ q (P z) v = 2 * ⟪L (P z),v⟫ from first (A z) (P z) v]
  ring

theorem gradient {z : Input} (hz : z ∈ domain) :
    fderiv ℝ (fun y => (Φ (pack (A z) (l z) y)).fst.fst) (P z) =
      innerSL ℝ ((l z / √(Q z)) • AP z) := by
  ext v
  rw [derivative hz,innerSL_apply_apply,real_inner_smul_left]
  ring

end Curvature.Optical.PositiveMaps
