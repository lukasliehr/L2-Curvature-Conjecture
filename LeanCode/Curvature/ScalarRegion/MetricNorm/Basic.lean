import Curvature.SpatialCap.Setting.Density
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate differential length and H¹ sum norms

Lemma 124.3 (`st:fd187-1:metric-norm`). Use the underlying real
inner product for complex targets. The differential is real linear.
An orthonormal triple for the metric gives the same square sum as
the inverse-matrix contraction in the fixed coordinates.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.MetricNorm
open Harmonic (X)
open Sobolev (axis)
open SpatialCap (matrix Comparable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def density (G : Chart.Form X) : ℝ := √(matrix G).det

def measure (G : X → Chart.Form X) : Measure X :=
  volume.withDensity fun x => ENNReal.ofReal (density (G x))

def lengthSq (G : Chart.Form X) (F : X →L[ℝ] E) :=
  ∑ i, ∑ j, (matrix G)⁻¹ i j * ⟪F (axis i),F (axis j)⟫

def length (G : Chart.Form X) (F : X →L[ℝ] E) := √(lengthSq G F)

def euclideanSq (F : X →L[ℝ] E) := ∑ i, ‖F (axis i)‖^2

def euclideanLength (F : X →L[ℝ] E) := √(euclideanSq F)

def size (G : X → Chart.Form X) (A : Set X) (f : X → E) (F : X → (X →L[ℝ] E)) :=
  eLpNorm f 2 ((measure G).restrict A) +
    eLpNorm (fun x => length (G x) (F x)) 2 ((measure G).restrict A)

def euclideanSize (A : Set X) (f : X → E) (F : X → (X →L[ℝ] E)) :=
  eLpNorm f 2 (volume.restrict A) +
    eLpNorm (fun x => euclideanLength (F x)) 2 (volume.restrict A)

theorem bilinear (G : Chart.Form X) (v w : X) :
    v.ofLp ⬝ᵥ matrix G *ᵥ w.ofLp = G v w := by
  conv_rhs => rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis w]
  simp only [dotProduct,mulVec,SpatialCap.matrix,Matrix.of_apply,map_sum,_root_.sum_apply,
    map_smul,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem inverse_frame {G : Chart.Form X} {e : Fin 3 → X}
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) (i j : Fin 3) :
    (matrix G)⁻¹ i j = ∑ k, e k i * e k j := by
  let U := Matrix.of (fun i j => e j i)
  have hU : Uᵀ * (matrix G * U) = 1 := by
    ext a b
    rw [Matrix.one_apply,← he,← bilinear]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,U,Matrix.of_apply,dotProduct,mulVec]
  have hh : matrix G * (U * Uᵀ) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hU
  rw [Matrix.inv_eq_right_inv hh,Matrix.mul_apply]
  rfl

theorem quadratic (F : X →L[ℝ] E) (v : X) :
    ‖F v‖^2 = ∑ i, ∑ j, v i * v j * ⟪F (axis i), F (axis j)⟫ := by
  conv_lhs => rw [← real_inner_self_eq_norm_sq,← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

theorem lengthSq_frame {G : Chart.Form X} {e : Fin 3 → X}
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) (F : X →L[ℝ] E) :
    lengthSq G F = ∑ i, ‖F (e i)‖^2 := by
  simp only [lengthSq,inverse_frame he,Finset.sum_mul,quadratic]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Curvature.ScalarRegion.MetricNorm
