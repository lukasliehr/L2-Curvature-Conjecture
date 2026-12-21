import Curvature.Optical.Slab.Product
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Smooth maps on a time slab

Definition 29.18 (`st:optical-b:setting`). Ordinary spatial
differentiation is differentiation of a slice, even at an included
time face. Scalar partials are a row, and vector partials form the
matrix taking input columns to output columns.
-/

open Filter Set Matrix
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Slab

open Sobolev (Domain axis sum_coord_axis)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
    {m n : ℕ} {t : ℝ}

def spatial (f : ℝ × E → F) (z : ℝ × E) := fderiv ℝ (fun x => f (z.1,x)) z.2

theorem spatial_apply {f : ℝ × E → F} (h : Smooth I f) (ht : t ∈ I) (x v : E) :
    spatial f (t,x) v = fderivWithin ℝ f (I ×ˢ univ) (t,x) (0,v) := by
  have hm (y : E) : (t,y) ∈ I ×ˢ (univ : Set E) := ⟨ht,mem_univ _⟩
  have hd := (h.smooth.differentiableOn (by simp) _ (hm x)).hasFDerivWithinAt
  have hh := hd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x) (.of_forall hm)
  exact DFunLike.congr_fun hh.fderiv v

def row (u : ℝ × Domain m → ℝ) (z : ℝ × Domain m) (i : Fin m) :=
  spatial u z (axis i)

def matrix (f : ℝ × Domain m → Domain n) (z : ℝ × Domain m) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => spatial f z (axis j) i

theorem row_column (u : ℝ × Domain m → ℝ) (z : ℝ × Domain m) (v : Domain m) :
    spatial u z v = row u z ⬝ᵥ v.ofLp := by
  have hh := congrArg (spatial u z) (sum_coord_axis v)
  simpa only [map_sum,map_smul,smul_eq_mul,row,dotProduct,mul_comm] using hh.symm

theorem matrix_column (f : ℝ × Domain m → Domain n) (z : ℝ × Domain m) (v : Domain m) :
    (spatial f z v).ofLp = matrix f z *ᵥ v.ofLp := by
  funext i
  have hh := congrArg ((EuclideanSpace.proj i : Domain n →L[ℝ] ℝ).comp
    (spatial f z)) (sum_coord_axis v)
  simpa only [map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply,matrix,
    Matrix.mulVec,Matrix.of_apply,dotProduct,mul_comm] using! hh.symm

end Curvature.Optical.Slab
