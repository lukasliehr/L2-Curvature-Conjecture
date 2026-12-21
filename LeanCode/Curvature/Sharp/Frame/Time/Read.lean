import Curvature.Sharp.Frame.Time.Insert

/-!
# Reading parallel slots

The vector and covector tests are built by tensor operations
on the given parallel frame and the metric. In particular the
covector test is parallel before any linearity of D is known.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}
open SlabField

namespace Slab

variable (A : Slab K T)

def dualFrame (i : Fin 2) : SlabField 0 1 := down A.timeMetric (A.frame i)

theorem smooth_dualFrame (i : Fin 2) : Smooth T (A.dualFrame i) :=
  A.smooth_timeMetric.down (A.smooth_frame i)

theorem frame_value (t : ℝ) (x : X) (i a : Fin 2) :
    Tensor.components (A.e t x) 1 0 (A.frame i (t,x)) (single a,Fin.elim0) =
      if i = a then 1 else 0 := by
  rw [frame,vector,Tensor.vector_components]
  simp [single,Finsupp.single_apply]

theorem dual_value (ht : t ∈ Icc 0 T) (x : X) (i a : Fin 2) :
    Tensor.components (A.e t x) 0 1 (A.dualFrame i (t,x)) (Fin.elim0,single a) =
      if i = a then 1 else 0 := by
  rw [dualFrame,down_components]
  simp only [A.frame_value,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,timeMetric,Tensor.components_eq_evaluate]
  erw [Tensor.ofBilinear_apply]
  exact A.ortho _ ht x i a

theorem down_frame (U : SlabField p (q+1)) (t : ℝ) (x : X)
    (I : Word p) (J : Word q) (i : Fin 2) :
    Tensor.components (A.e t x) p q (down U (A.frame i) (t,x)) (I,J) =
      Tensor.components (A.e t x) p (q+1) (U (t,x)) (I,Fin.cons i J) := by
  rw [down_components]
  simp only [A.frame_value,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

theorem up_frame (U : SlabField (p+1) q) (ht : t ∈ Icc 0 T) (x : X)
    (I : Word p) (J : Word q) (i : Fin 2) :
    Tensor.components (A.e t x) p q (up U (A.dualFrame i) (t,x)) (I,J) =
      Tensor.components (A.e t x) (p+1) q (U (t,x)) (Fin.cons i I,J) := by
  rw [up_components]
  simp only [A.dual_value ht,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

end Slab

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A)

theorem parallel_dual (i : Fin 2) (ht : t ∈ Icc 0 T) (x : X) : D.D (A.dualFrame i) (t,x) = 0 := by
  rw [Slab.dualFrame,D.down_parallel A.smooth_timeMetric (A.smooth_frame i) ht x
    (D.parallel i t ht x)]
  simp [down,SlabField.contract,SlabField.product,D.metric _ ht,Tensor.product]

theorem read_down (U : SlabField p (q+1)) (hu : Smooth T U) (ht : t ∈ Icc 0 T)
    (x : X) (I : Word p) (J : Word q) (i : Fin 2) :
    Tensor.components (A.e t x) p q (D.D (down U (A.frame i)) (t,x)) (I,J) =
      Tensor.components (A.e t x) p (q+1) (D.D U (t,x)) (I,Fin.cons i J) := by
  rw [D.down_parallel hu (A.smooth_frame i) ht x (D.parallel i t ht x),A.down_frame]

theorem read_up (U : SlabField (p+1) q) (hu : Smooth T U) (ht : t ∈ Icc 0 T)
    (x : X) (I : Word p) (J : Word q) (i : Fin 2) :
    Tensor.components (A.e t x) p q (D.D (up U (A.dualFrame i)) (t,x)) (I,J) =
      Tensor.components (A.e t x) (p+1) q (D.D U (t,x)) (Fin.cons i I,J) := by
  rw [D.up_parallel hu (A.smooth_dualFrame i) ht x (D.parallel_dual i ht x),A.up_frame _ ht]

end TimeConnection
end Curvature.Sharp.Frame
