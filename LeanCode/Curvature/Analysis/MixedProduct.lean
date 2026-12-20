import Curvature.Analysis.MixedProduct.Within
import Mathlib.Analysis.Matrix.Normed

/-!
# Mixed derivatives of matrix products

Lemma 18.3 (`st:fm020-1:mixed-product`) for real or complex matrices
and Euclidean vectors. Smoothness is always over the reals. The number
of coordinates, inner dimension, and output dimensions are independent.
On space-time slabs the first multi-index entry counts time derivatives.
-/

open Set Curvature.Sobolev
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

namespace Curvature.Mixed

variable {d : ℕ} {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {𝕜 : Type*} [RCLike 𝕜]

private def continuousBilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

/-- Matrix-vector multiplication in Euclidean coordinates. -/
def action (P : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (P.mulVec u.ofLp)

def actionBilinear : Matrix m n 𝕜 →L[ℝ] EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 m :=
  continuousBilinear (LinearMap.mk₂ ℝ action
    (by intro A B x; simp only [action, Matrix.add_mulVec, WithLp.toLp_add])
    (by intro c A x; simp only [action, Matrix.smul_mulVec, WithLp.toLp_smul])
    (by intro A x y; simp only [action, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add])
    (by intro c A x; simp only [action, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]))

def matrixBilinear : Matrix m n 𝕜 →L[ℝ] Matrix n r 𝕜 →L[ℝ] Matrix m r 𝕜 :=
  continuousBilinear (LinearMap.mk₂ ℝ (fun A B => A * B)
    Matrix.add_mul Matrix.smul_mul Matrix.mul_add (fun c A B => Matrix.mul_smul A c B))

/-- Time first, then the ordered Euclidean coordinate axes. -/
def slabAxis : Fin (d + 1) → ℝ × Domain d :=
  Fin.cases (1, 0) fun j => (0, axis j)

@[simp] theorem slabAxis_zero : slabAxis (0 : Fin (d + 1)) = (1, 0) := rfl
@[simp] theorem slabAxis_succ (j : Fin d) : slabAxis j.succ = (0, axis j) := rfl

section Open

variable {U : Set (Domain d)} {P : Domain d → Matrix m n 𝕜}

/-- **Lemma 18.3** (`st:fm020-1:mixed-product`), matrix-vector case on an open set. -/
theorem matrix_vector_open {u : Domain d → EuclideanSpace 𝕜 n}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hu : ContDiffOn ℝ ∞ u U)
    (α : MultiIndex d) :
    EqOn (directional (coordinateDirections α) (fun y => action (P y) (u y)))
      (fun x => ∑ β ∈ subindices α, binomial α β • action
        (directional (coordinateDirections β) P x)
        (directional (coordinateDirections (α - β)) u x)) U := by
  simpa only [derivs_axis] using! product_open actionBilinear axis hU hP hu α

/-- Matrix-matrix case with arbitrary compatible rectangular sizes. -/
theorem matrix_matrix_open {u : Domain d → Matrix n r 𝕜}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hu : ContDiffOn ℝ ∞ u U)
    (α : MultiIndex d) :
    EqOn (directional (coordinateDirections α) (fun y => P y * u y))
      (fun x => ∑ β ∈ subindices α, binomial α β •
        (directional (coordinateDirections β) P x *
          directional (coordinateDirections (α - β)) u x)) U := by
  simpa only [derivs_axis] using! product_open matrixBilinear axis hU hP hu α

end Open

section Slab

variable {a b : ℝ} {Ω : Set (Domain d)} {W : Set (ℝ × Domain d)}
    {P : ℝ × Domain d → Matrix m n 𝕜}

/-- **Lemma 18.3** (`st:fm020-1:mixed-product`), matrix-vector case on a
relatively open part of the slab. The formula includes both caps. -/
theorem matrix_vector_slab {u : ℝ × Domain d → EuclideanSpace 𝕜 n}
    (hab : a < b) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hP : ContDiffOn ℝ ∞ P (slab a b Ω W)) (hu : ContDiffOn ℝ ∞ u (slab a b Ω W))
    (α : MultiIndex (d + 1)) :
    EqOn (derivsWithin slabAxis α (fun y => action (P y) (u y)) (slab a b Ω W))
      (fun x => ∑ β ∈ subindices α, binomial α β • action
        (derivsWithin slabAxis β P (slab a b Ω W) x)
        (derivsWithin slabAxis (α - β) u (slab a b Ω W) x)) (slab a b Ω W) :=
  product_slab actionBilinear slabAxis hab hΩ hW hP hu α

theorem matrix_matrix_slab {u : ℝ × Domain d → Matrix n r 𝕜}
    (hab : a < b) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hP : ContDiffOn ℝ ∞ P (slab a b Ω W)) (hu : ContDiffOn ℝ ∞ u (slab a b Ω W))
    (α : MultiIndex (d + 1)) :
    EqOn (derivsWithin slabAxis α (fun y => P y * u y) (slab a b Ω W))
      (fun x => ∑ β ∈ subindices α, binomial α β •
        (derivsWithin slabAxis β P (slab a b Ω W) x *
          derivsWithin slabAxis (α - β) u (slab a b Ω W) x)) (slab a b Ω W) :=
  product_slab matrixBilinear slabAxis hab hΩ hW hP hu α

end Slab

end Curvature.Mixed
