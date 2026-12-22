import Curvature.Initial.Incoming.Basic
import Curvature.Initial.FirstOrder

/-!
# Cartesian and orthonormal slots for incoming tensors

Convert covectors and bilinear forms to the finite arrays of
the first-order estimate. Their metric lengths are exactly the
orthonormal sums in the graph conventions.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

namespace Slots
open FirstOrder.Tensor (Word Slot Array TField component ortho change entry values cov gamma ordinary
  length length_sq derivSize derivSize_sq)
open Continuity (frame invRoot norm₂ norm₃)
open Curvature.Tensor (act_apply covar_apply)
open Sobolev (sum_coord_axis)

theorem sum_one (f : Word 1 → ℝ) : ∑ i, f i = ∑ i, f ![i] := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun i => ?_
  exact congrArg f (by funext j; fin_cases j; rfl)

theorem sum_two (f : Word 2 → ℝ) : ∑ i, f i = ∑ i, ∑ j, f ![i,j] := by
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg f ?_
  apply (finTwoArrowEquiv (Fin 3)).injective
  rw [Equiv.apply_symm_apply]
  rfl

abbrev Form := Chart.Form Ambient
abbrev Covector := Ambient →L[ℝ] ℝ

def one (A : Covector) : Array 1 0 1 :=
  fun _ => Matrix.of fun _ J => A (axis (J 0))

def two (T : Form) : Array 1 0 2 :=
  fun _ => Matrix.of fun _ J => T (axis (J 0)) (axis (J 1))

def oneField (A : Ambient → Covector) : TField 1 0 1 := fun l x => one (A x) l

def twoField (T : Ambient → Form) : TField 1 0 2 := fun l x => two (T x) l

def single (i : Fin 3) : Slot 1 0 1 := (0,Fin.elim0,![i])
def double (i j : Fin 3) : Slot 1 0 2 := (0,Fin.elim0,![i,j])

theorem frame_apply (G : Mat 3) (i j : Fin 3) : frame G i j = invRoot G j i := by
  simp [frame,euclideanOperator_apply,axis]

theorem one_eval (A : Covector) (x : Ambient) :
    A x = ∑ i, x i * A (axis i) := by
  conv_lhs => rw [← sum_coord_axis x,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem two_eval (T : Form) (x y : Ambient) :
    T x y = ∑ i, ∑ j, x i * y j * T (axis i) (axis j) := by
  conv_lhs => rw [← sum_coord_axis x,← sum_coord_axis y]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem one_ortho (G : Mat 3) (A : Covector) (i : Fin 3) :
    component (ortho G (one A)) (single i) = A (frame G i) := by
  rw [component,ortho,change,act_apply,Fintype.sum_subsingleton _ Fin.elim0,sum_one,
    one_eval A (frame G i)]
  simp only [Fin.prod_univ_zero,Fin.prod_univ_one,one_mul,frame_apply]
  rfl

theorem two_ortho (G : Mat 3) (T : Form) (i j : Fin 3) :
    component (ortho G (two T)) (double i j) = T (frame G i) (frame G j) := by
  rw [component,ortho,change,act_apply,Fintype.sum_subsingleton _ Fin.elim0,sum_two,
    two_eval T (frame G i) (frame G j)]
  simp only [Fin.prod_univ_zero,Fin.prod_univ_two,one_mul,frame_apply]
  rfl

def covectorLength (G : Mat 3) (A : Covector) := √(∑ i, A (frame G i)^2)

theorem length_one (G : Mat 3) (A : Covector) :
    length G (one A) = covectorLength G A := by
  rw [length,covectorLength,Fintype.sum_prod_type,Fin.sum_univ_one,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0,sum_one]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (one_ortho G A i))

theorem length_two (G : Mat 3) (T : Form) :
    length G (two T) = norm₂ G (fun u w => T u w) := by
  rw [length,norm₂,Fintype.sum_prod_type,Fin.sum_univ_one,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0,sum_two]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (two_ortho G T i j))

theorem lower_length {G : Mat 3} (hG : G.PosDef) (u : Ambient) :
    covectorLength G (RicciCoordinates.form G u) = Continuity.length G u := by
  rw [covectorLength,Continuity.length,← FirstOrder.Tensor.form_sq hG]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
    (RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian) ..))

end Slots
end Curvature.Initial.Incoming
