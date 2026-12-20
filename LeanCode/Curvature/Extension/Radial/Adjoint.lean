import Curvature.Extension.Radial.Homogeneous
import Curvature.Weighted.Ordered

/-!
# Adjoint operators for the two constraints

Part 5, `st:ce-radial-b:cutoff`. Weak derivatives use ordered coordinate
words, interpreted by their multiplicities. Test fields use their ordinary
derivatives. The matrix pairing sums all ordered entries.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Radial

def basisVector (i : Spatial) : X := EuclideanSpace.single i 1

def partial₁ (i : Spatial) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x (basisVector i)

def partial₂ (i j : Spatial) (f : X → ℝ) (x : X) : ℝ := partial₁ i (partial₁ j f) x

def matrixPair (M N : Matrix3) : ℝ := ∑ i, ∑ j, M i j * N i j

def L (Ω : Weighted.Region) (V : X → Matrix3) (x : X) : ℝ :=
  ∑ i, ∑ j, (Weighted.derivative Ω (Weighted.multiplicity ![i,j]) (fun y => V y i j) x -
    Weighted.derivative Ω (Weighted.multiplicity ![i,i]) (fun y => V y j j) x)

def D (Ω : Weighted.Region) (U : X → Matrix3) (x : X) : X :=
  WithLp.toLp 2 (fun j => ∑ i, Weighted.derivative Ω (Weighted.multiplicity ![i])
    (fun y => U y i j) x)

theorem D_apply (Ω : Weighted.Region) (U : X → Matrix3) (x : X) (j : Spatial) :
    D Ω U x j = ∑ i, Weighted.derivative Ω (Weighted.multiplicity ![i]) (fun y => U y i j) x := rfl

def laplace (h : X → ℝ) (x : X) : ℝ := ∑ i, partial₂ i i h x

def LStar (h : X → ℝ) (x : X) : Matrix3 :=
  Matrix.of fun i j => partial₂ i j h x - if i = j then laplace h x else 0

def jac (v : X → X) (x : X) : Matrix3 :=
  Matrix.of fun i j => partial₁ i (fun y => v y j) x

def project (M : Matrix3) : Matrix3 :=
  Matrix.of fun i j => (M i j + M j i) / 2 - if i = j then M.trace / 3 else 0

def strain (v : X → X) (x : X) : Matrix3 := project (jac v x)

def DStar (v : X → X) (x : X) : Matrix3 := -strain v x

theorem project_symm (M : Matrix3) : (project M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, project, Matrix.of_apply, eq_comm (a := j) (b := i)]
  rw [add_comm]

theorem project_trace (M : Matrix3) : (project M).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, project, Matrix.of_apply, if_true,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Spatial, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  norm_num
  ring

theorem matrixPair_comm (M N : Matrix3) : matrixPair M N = matrixPair N M := by
  unfold matrixPair
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Symmetry discards the skew part and vanishing trace discards the scalar part. -/
theorem matrixPair_project {M : Matrix3} (hs : M.IsSymm) (ht : M.trace = 0) (N : Matrix3) :
    matrixPair M (project N) = matrixPair M N := by
  have he : ∑ i, ∑ j, M i j * N j i = matrixPair M N := by
    rw [Finset.sum_comm]
    unfold matrixPair
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· * N i j) (hs.apply i j)
  have hc : ∑ i, M i i * N.trace = 0 := by
    rw [← Finset.sum_mul, show ∑ i, M i i = M.trace from rfl, ht, zero_mul]
  simp only [matrixPair, project, Matrix.of_apply, mul_sub, mul_div_assoc', mul_add,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, mul_ite, mul_zero,
    Fintype.sum_ite_eq]
  rw [he, hc, matrixPair]
  ring

theorem matrixPair_DStar {M : Matrix3} (hs : M.IsSymm) (ht : M.trace = 0) (v : X → X) (x : X) :
    matrixPair M (DStar v x) = -∑ i, ∑ j, M i j * partial₁ i (fun y => v y j) x := by
  have h (A : Matrix3) : matrixPair M (-A) = -matrixPair M A := by
    simp [matrixPair, Finset.sum_neg_distrib]
  rw [DStar, strain, h, matrixPair_project hs ht]
  rfl

end Curvature.Extension.Radial
