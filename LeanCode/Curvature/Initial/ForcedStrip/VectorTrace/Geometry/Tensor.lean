import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Basic

/-!
# Cartesian slot formulas for the graph tensor derivatives

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Expanding
the slot action recovers the action of the same Christoffel operator
on each argument. The output slot of an endomorphism has positive sign.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field)
open Sobolev (axis sum_coord_axis)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

private theorem update_one (i a : Fin 3) : Function.update ![i] 0 a = ![a] := by
  funext r
  fin_cases r
  simp

private theorem update_first (i j a : Fin 3) : Function.update ![i,j] 0 a = ![a,j] := by
  funext r
  fin_cases r <;> simp

private theorem update_last (i j a : Fin 3) : Function.update ![i,j] 1 a = ![i,a] := by
  funext r
  fin_cases r <;> simp

private theorem matrix_axis (A : Ambient →L[ℝ] Ambient) (i j : Fin 3) :
    Tensor.frameMatrix (RicciCoordinates.basis 3) A i j = A (axis j) i := by
  rw [Tensor.frameMatrix_apply,Module.Basis.dualBasis_apply,RicciCoordinates.basis_repr,
    RicciCoordinates.basis_apply]
  rfl

private theorem left_slot (A : AmbientTensor 0 2) (v : Ambient) (j : Fin 3) :
    covTwo A v (axis j) = ∑ i, v i * A (Fin.elim0,![i,j]) := by
  conv_lhs => rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,covTwo_axis]

private theorem right_slot (A : AmbientTensor 0 2) (i : Fin 3) (v : Ambient) :
    covTwo A (axis i) v = ∑ j, v j * A (Fin.elim0,![i,j]) := by
  conv_lhs => rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,covTwo_axis]

private theorem sole_slot (A : AmbientTensor 0 1) (v : Ambient) :
    covOne A v = ∑ i, v i * A (Fin.elim0,![i]) := by
  conv_lhs => rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,covOne_axis]

private theorem coord_apply (A : Ambient →L[ℝ] Ambient) (v : Ambient) (i : Fin 3) :
    A v i = ∑ j, A (axis j) i * v j := by
  have he := congrArg (fun u => (EuclideanSpace.proj i : Ambient →L[ℝ] ℝ) (A u))
    (sum_coord_axis v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable (F : Phase) (g : Field) (w : Sphere)

theorem covOne_tensorD (m : Ambient → AmbientTensor 0 1) (x u v : Ambient) :
    covOne (F.tensorD g w m x u) v =
      covOne (fderivWithin ℝ m (F.S w) x u) v -
        covOne (m x) (Chart.christoffel (field g) x u v) := by
  have he (i : Fin 3) : covOne (F.tensorD g w m x u) (axis i) =
      covOne (fderivWithin ℝ m (F.S w) x u) (axis i) -
        covOne (m x) (Chart.christoffel (field g) x u (axis i)) := by
    rw [covOne_axis,covOne_axis,sole_slot]
    simp only [Phase.tensorD,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_one,update_one,
      Matrix.cons_val_zero,matrix_axis]
  rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,he,mul_sub,Finset.sum_sub_distrib]

theorem covTwo_tensorD (T : Ambient → AmbientTensor 0 2) (x u v z : Ambient) :
    covTwo (F.tensorD g w T x u) v z =
      covTwo (fderivWithin ℝ T (F.S w) x u) v z -
        covTwo (T x) (Chart.christoffel (field g) x u v) z -
        covTwo (T x) v (Chart.christoffel (field g) x u z) := by
  have he (i j : Fin 3) : covTwo (F.tensorD g w T x u) (axis i) (axis j) =
      covTwo (fderivWithin ℝ T (F.S w) x u) (axis i) (axis j) -
        covTwo (T x) (Chart.christoffel (field g) x u (axis i)) (axis j) -
        covTwo (T x) (axis i) (Chart.christoffel (field g) x u (axis j)) := by
    rw [covTwo_axis,covTwo_axis,left_slot,right_slot]
    simp only [Phase.tensorD,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_two,update_first,update_last,
      Matrix.cons_val_zero,Matrix.cons_val_one,matrix_axis,sub_add_eq_sub_sub]
  rw [← sum_coord_axis v,← sum_coord_axis z]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,mul_sub,
    Finset.sum_sub_distrib]

theorem endo_tensorD (B : Ambient → AmbientTensor 1 1) (x u v : Ambient) :
    endo (F.tensorD g w B x u) v =
      endo (fderivWithin ℝ B (F.S w) x u) v +
        Chart.christoffel (field g) x u (endo (B x) v) -
        endo (B x) (Chart.christoffel (field g) x u v) := by
  have he (j : Fin 3) : endo (F.tensorD g w B x u) (axis j) =
      endo (fderivWithin ℝ B (F.S w) x u) (axis j) +
        Chart.christoffel (field g) x u (endo (B x) (axis j)) -
        endo (B x) (Chart.christoffel (field g) x u (axis j)) := by
    apply PiLp.ext
    intro i
    rw [PiLp.sub_apply,PiLp.add_apply,endo_axis,endo_axis,coord_apply (Chart.christoffel _ _ _),
      coord_apply (endo _)]
    simp only [Phase.tensorD,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply,
      Fin.sum_univ_one,update_one,Matrix.cons_val_zero,matrix_axis,endo_axis]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,he,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

end Curvature.Initial.ForcedStrip.VectorTrace
