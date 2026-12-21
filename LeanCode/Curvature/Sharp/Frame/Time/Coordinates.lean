import Curvature.Sharp.Frame.Time.Insert

/-!
# Testing in fixed coordinates

The scalar product rule applied to the coordinate dual pair
recovers the dual connection matrix with its minus sign.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}
namespace SlabField

def upper (Y : SlabField 1 0) (z : ℝ × X) (i : Fin 2) :=
  Tensor.components basis 1 0 (Y z) (single i,Fin.elim0)

def lower (η : SlabField 0 1) (z : ℝ × X) (i : Fin 2) :=
  Tensor.components basis 0 1 (η z) (Fin.elim0,single i)

theorem upper_vector (Y : ℝ × X → X) (z : ℝ × X) (i : Fin 2) :
    upper (vector Y) z i = basis.dualBasis i (Y z) := by
  rw [upper,vector,Tensor.vector_components]
  rfl

theorem lower_form (η : SlabField 0 1) (z : ℝ × X) (i : Fin 2) :
    lower η z i = Tensor.oneFormEquiv X (η z) (basis i) := by
  rw [lower,Tensor.oneForm_component]
  rfl

theorem upper_coordinate (i : Fin 2) (z : ℝ × X) (a : Fin 2) :
    upper (coordinate i) z a = if i = a then 1 else 0 := by
  rw [coordinate,upper_vector]
  simp [eq_comm]

theorem lower_covector (i : Fin 2) (z : ℝ × X) (a : Fin 2) :
    lower (covector i) z a = if a = i then 1 else 0 := by
  rw [lower_form,covector,LinearEquiv.apply_symm_apply]
  simp [eq_comm]

theorem pairing (Y : SlabField 1 0) (η : SlabField 0 1) (z : ℝ × X) :
    Tensor.scalarEquiv X (up Y η z) = ∑ a, upper Y z a * lower η z a := by
  rw [← Tensor.scalar_component basis _ Fin.elim0 Fin.elim0,up_components]
  rfl

theorem pairing_right (Y : SlabField 1 0) (i : Fin 2) (z : ℝ × X) :
    Tensor.scalarEquiv X (up Y (covector i) z) = upper Y z i := by
  simp [pairing,lower_covector]

theorem pairing_left (η : SlabField 0 1) (i : Fin 2) (z : ℝ × X) :
    Tensor.scalarEquiv X (up (coordinate i) η z) = lower η z i := by
  simp [pairing,upper_coordinate]

theorem pairing_down (η : SlabField 0 1) (Y : SlabField 1 0) (z : ℝ × X) :
    Tensor.scalarEquiv X (down η Y z) = ∑ a, lower η z a * upper Y z a := by
  rw [← Tensor.scalar_component basis _ Fin.elim0 Fin.elim0,down_components]
  rfl

theorem pairing_down_coordinate (η : SlabField 0 1) (i : Fin 2) (z : ℝ × X) :
    Tensor.scalarEquiv X (down η (coordinate i) z) = lower η z i := by
  simp [pairing_down,upper_coordinate]

theorem smooth_coordinate (i : Fin 2) : Smooth T (coordinate i) := Smooth.const _

theorem smooth_covector (i : Fin 2) : Smooth T (covector i) := Smooth.const _

end SlabField
open SlabField

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A)

def matrix (t : ℝ) (x : X) (a b : Fin 2) := upper (D.D (coordinate b)) (t,x) a

theorem coordinate_expansion (t : ℝ) (x : X) (b : Fin 2) :
    Tensor.vectorEquiv X (D.D (coordinate b) (t,x)) =
      ∑ a, D.matrix t x a b • basis a := by
  let v := Tensor.vectorEquiv X (D.D (coordinate b) (t,x))
  refine (basis.sum_repr v).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => congrArg (· • basis a) ?_
  rw [← Basis.dualBasis_apply]
  have he := Tensor.vector_components basis v (single a) Fin.elim0
  unfold v at he
  rw [LinearEquiv.symm_apply_apply] at he
  exact he.symm

theorem dual_coordinate (ht : t ∈ Icc 0 T) (x : X) (a b : Fin 2) :
    Tensor.oneFormEquiv X (D.D (covector a) (t,x)) (basis b) = - D.matrix t x a b := by
  have hh := D.scalar ((smooth_coordinate b).up (smooth_covector a)) t ht x
  rw [D.up_rule (smooth_coordinate b) (smooth_covector a) ht,map_add,
    pairing_right,pairing_left,lower_form] at hh
  simp only [pairing_right,upper_coordinate] at hh
  have he := (hh.derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)).symm.trans
    ((hasDerivWithinAt_const t (Icc 0 T) (if b = a then (1:ℝ) else 0)).derivWithin
      (uniqueDiffOn_Icc A.time.1 _ ht))
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)

theorem vector_derivative {Y : SlabField 1 0} (hy : Smooth T Y)
    (ht : t ∈ Icc 0 T) (x : X) (a : Fin 2) :
    HasDerivWithinAt (fun r => upper Y (r,x) a)
      (upper (D.D Y) (t,x) a - ∑ b, D.matrix t x a b * upper Y (t,x) b) (Icc 0 T) t := by
  have hh := D.scalar (hy.up (smooth_covector a)) t ht x
  rw [D.up_rule hy (smooth_covector a) ht,map_add,pairing_right,pairing] at hh
  simp only [pairing_right,lower_form,D.dual_coordinate ht,mul_neg,Finset.sum_neg_distrib] at hh
  simpa only [sub_eq_add_neg,mul_comm] using hh

theorem vector_formula {Y : SlabField 1 0} (hy : Smooth T Y)
    (ht : t ∈ Icc 0 T) (x : X) (a : Fin 2) :
    upper (D.D Y) (t,x) a = derivWithin (fun r => upper Y (r,x) a) (Icc 0 T) t +
      ∑ b, D.matrix t x a b * upper Y (t,x) b := by
  rw [(D.vector_derivative hy ht x a).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht),sub_add_cancel]

end TimeConnection
end Curvature.Sharp.Frame
