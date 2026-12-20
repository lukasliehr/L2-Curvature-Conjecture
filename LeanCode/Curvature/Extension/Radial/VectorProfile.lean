import Curvature.Extension.Radial.ScalarProfile
import Curvature.Extension.Radial.Strain

/-!
# Vector profile in the trace-free subspace

Differentiate the product of the compact density and each homogeneous cubic.
The derivative operation respects symmetry and zero trace because the fixed
Cartesian partials commute with finite sums.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev

def cubicTest (d : Dir) (k μ ν i j : Spatial) (z : X) : ℝ :=
  density d z * T z k μ ν i j

theorem cubicTest_smooth (d : Dir) (k μ ν i j : Spatial) :
    ContDiff ℝ ∞ (cubicTest d k μ ν i j) :=
  (density_smooth d).mul (T_smooth k μ ν i j)

theorem cubicTest_support (d : Dir) (k μ ν i j : Spatial) :
    tsupport (cubicTest d k μ ν i j) ⊆ closedBall (axis d) (1 / 8) :=
  (tsupport_mul_subset_left (f := density d) (g := fun z => T z k μ ν i j)).trans (density_support d)

def vectorTerm (d : Dir) (k μ ν : Spatial) (z : X) : Matrix3 :=
  Matrix.of fun i j => partial₂ μ ν (cubicTest d k μ ν i j) z

theorem vectorTerm_compact (d : Dir) (k μ ν : Spatial) : CompactProfile d (vectorTerm d k μ ν) where
  smooth i j := partial₂_smooth (cubicTest_smooth d k μ ν i j) μ ν
  support i j :=
    (directional_support (f := cubicTest d k μ ν i j) [basisVector μ, basisVector ν]).trans
      (cubicTest_support d k μ ν i j)

theorem vectorTerm_symm (d : Dir) (k μ ν : Spatial) (z : X) :
    (vectorTerm d k μ ν z).IsSymm := by
  ext i j
  have he : cubicTest d k μ ν j i = cubicTest d k μ ν i j := by
    funext y
    exact congrArg (density d y * ·) ((T_symm y k μ ν).apply i j)
  simp only [Matrix.transpose_apply, vectorTerm, Matrix.of_apply, he]

theorem partial₁_sum {ι : Type*} [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (μ : Spatial) :
    partial₁ μ (fun x => ∑ i, f i x) = fun x => ∑ i, partial₁ μ (f i) x := by
  funext x
  rw [partial₁, fderiv_fun_sum (fun i _ => (hf i).differentiable (by simp) x), sum_apply]
  rfl

theorem partial₂_sum {ι : Type*} [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (μ ν : Spatial) :
    partial₂ μ ν (fun x => ∑ i, f i x) = fun x => ∑ i, partial₂ μ ν (f i) x := by
  unfold partial₂
  rw [partial₁_sum hf, partial₁_sum (fun i => partial₁_smooth (hf i) ν)]

theorem vectorTerm_trace (d : Dir) (k μ ν : Spatial) (z : X) :
    (vectorTerm d k μ ν z).trace = 0 := by
  let f (i : Spatial) := cubicTest d k μ ν i i
  have h (i) : ContDiff ℝ ∞ (f i) := cubicTest_smooth _ _ _ _ _ _
  have he : (fun x => ∑ i, f i x) = fun _ => 0 := by
    funext x
    simp only [f, cubicTest, ← Finset.mul_sum]
    change density d x * (T x k μ ν).trace = 0
    rw [T_trace, mul_zero]
  change ∑ i, partial₂ μ ν (f i) z = 0
  have H := congrFun (partial₂_sum h μ ν) z
  rw [he] at H
  have he' : partial₁ ν (fun _ => 0) = fun _ => 0 := by funext x; simp [partial₁]
  rw [← H, partial₂, he', partial₁]
  simp

def vectorProfile (d : Dir) (k : Spatial) (z : X) : Matrix3 :=
  Matrix.of fun i j => (1 / 2 : ℝ) * ∑ μ, ∑ ν, vectorTerm d k μ ν z i j

theorem vectorProfile_compact (d : Dir) (k : Spatial) : CompactProfile d (vectorProfile d k) where
  smooth i j := contDiff_const.mul (ContDiff.sum fun μ _ => ContDiff.sum fun ν _ =>
    (vectorTerm_compact d k μ ν).smooth i j)
  support i j := by
    refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
    intro z hz
    have H (μ ν : Spatial) : vectorTerm d k μ ν z i j = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => vectorTerm d k μ ν z i j)
        (fun h => hz ((vectorTerm_compact d k μ ν).support i j h))
    simp [vectorProfile, H]

theorem vectorProfile_symm (d : Dir) (k : Spatial) (z : X) :
    (vectorProfile d k z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vectorProfile, Matrix.of_apply]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => (vectorTerm_symm d k μ ν z).apply i j)

theorem vectorProfile_trace (d : Dir) (k : Spatial) (z : X) :
    (vectorProfile d k z).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, vectorProfile, Matrix.of_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have H (μ : Spatial) : ∑ i, ∑ ν, vectorTerm d k μ ν z i i = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun ν _ => vectorTerm_trace d k μ ν z
  simp [H]

def kernelColumn (d : Dir) (k : Spatial) (x : X) : Matrix3 :=
  matrixRay (-3) (vectorProfile d k) x

theorem kernelColumn_symm (d : Dir) (k : Spatial) (x : X) : (kernelColumn d k x).IsSymm :=
  matrixRay_symm (vectorProfile_symm d k) _ _

theorem kernelColumn_trace (d : Dir) (k : Spatial) (x : X) : (kernelColumn d k x).trace = 0 :=
  matrixRay_trace (vectorProfile_compact d k) (vectorProfile_trace d k) _ _

/-- Vector-to-trace-free-symmetric kernel of order one. -/
def K₁ (d : Dir) (x : X) : X →ₗ[ℝ] Matrix3 :=
  ∑ k, (EuclideanSpace.projₗ k).smulRight (kernelColumn d k x)

theorem K₁_apply (d : Dir) (x w : X) : K₁ d x w = ∑ k, w k • kernelColumn d k x := by
  simp only [K₁, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

theorem K₁_symm (d : Dir) (x w : X) : (K₁ d x w).IsSymm := by
  rw [K₁_apply]
  ext i j
  rw [Matrix.transpose_apply, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact ((kernelColumn_symm d k x).smul (w k)).apply i j

theorem K₁_trace (d : Dir) (x w : X) : (K₁ d x w).trace = 0 := by
  rw [K₁_apply, Matrix.trace_sum]
  simp [Matrix.trace_smul, kernelColumn_trace]

end Curvature.Extension.Radial
