import Curvature.Initial.SeparatedNormals
import Curvature.Initial.SelectedErrors
import Curvature.Initial.CapTests

/-!
# Separated normals on the fine caps of the scalar packet

Use the Euclidean square sum in the packet hypotheses to control the
round operator norm. The bound is uniform before choosing the centres.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FarGeometry
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input)
open CapArea (frame)
open DiagonalCaps (Caps)
open RoundCaps (differential)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε η : ℝ} (D : Input P ε)

theorem normal (x : Space) (w : Sphere) :
    ‖D.geometry.N w x - w.val‖ ≤ P.C * ε := by
  have he : ‖D.normalError w x‖ₑ ≤ ENNReal.ofReal (P.C * ε) := by
    refine (le_iSup (fun y => ‖D.normalError w y‖ₑ) x).trans ?_
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (D.estimates w))))
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_pos P.pos D.size.1).le] at he
  exact he

theorem derivative (x : Space) (w : Sphere) :
    ‖differential (fun v => D.geometry.N v x - v.val) w‖ ≤ P.C * ε := by
  let L := differential (fun v => D.geometry.N v x - v.val) w
  have hh : Current.mapLength (frame w) L.toLinearMap = ‖D.angularError w x‖ := by
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),D.angularError_sq]
    rfl
  have he : ‖D.angularError w x‖ₑ ≤ ENNReal.ofReal (P.C * ε) :=
    (le_iSup (fun y => ‖D.angularError w y‖ₑ) x).trans
      (le_add_self.trans (le_self_add.trans (le_self_add.trans (D.estimates w))))
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_pos P.pos D.size.1).le] at he
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_pos P.pos D.size.1).le fun v => ?_
  exact (Current.norm_apply_le (frame w) L.toLinearMap v).trans
    (mul_le_mul_of_nonneg_right (hh.trans_le he) (norm_nonneg _))

theorem hessian : CapTests.NormalHessian D.geometry P.C := by
  intro x w j
  have ht : Coercivity.size (fun z => D.geometry.N z x j) 2 w ≤ D.hessianLength w x := by
    unfold Coercivity.size PacketInput.Base.hessianLength Bounds.length
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun i =>
      Coercivity.square (frame w) (Bounds.jets (fun z => D.graph.N z x) 2 w i))
        (fun _ _ => Coercivity.square_nonneg ..) (Finset.mem_univ j)
  exact ht.trans ((D.hessian w x).trans (le_mul_of_one_le_left P.pos.le one_le_two))

theorem p3 {A : Caps} (T : DiagonalCaps.Pair A) (hη : η ∈ Ioc (0:ℝ) 1)
    (hs : P.C * ε ≤ η/64)
    (hd : η ≤ ‖T.left.center.val + T.right.center.val‖)
    (hsep : A.c * A.scale ≤ η * T.distance / 8) :
    T.P3 D.geometry (η^2/64) (η^2/2048) 8 := by
  have ht : T.distance ≤ 2 := by
    rw [DiagonalCaps.Pair.distance,Subtype.dist_eq,dist_eq_norm]
    exact (norm_sub_le ..).trans_eq (by rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]; norm_num)
  refine SeparatedNormals.pair T D.geometry
    (fun x => (SelectedCartesian.angular_normal D.graph.toRegular x).of_le (by simp))
    (show 1 ≤ 2 * P.C by linarith only [P.one]) D.size.1 ?_ ?_ ?_ hη.1 hd ?_ ?_
  · intro x w
    exact (normal D x w).trans (by linarith only [mul_pos P.pos D.size.1])
  · intro x w
    refine (derivative D x w).trans ((le_div_iff₀ Real.pi_pos).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left Real.pi_lt_four.le (mul_pos P.pos D.size.1).le]
  · linarith only [hs,hη.2]
  · linarith only [hsep,mul_le_mul_of_nonneg_left ht hη.1.le]
  · linarith only [hs,hη.1]

end Curvature.Initial.FarGeometry
