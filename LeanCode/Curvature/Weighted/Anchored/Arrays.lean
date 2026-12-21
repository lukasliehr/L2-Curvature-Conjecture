import Curvature.Weighted.Anchored.Basic
import Curvature.Harmonic.InteriorHessian.Matrix
import Curvature.Weighted.Products
import Curvature.Weighted.Sums

/-!
# Scalar entries of the weighted fields

For `st:fd204-1:anchored-correction`, the Frobenius norm is the
square sum of all the scalar entries. The same identity holds for
the central multi-index norm and its Euclidean vector version.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis)
open RicciCoordinates (Mat)

abbrev Scalar := Hs ℝ ℝ ⊤ 2 (-1/2)
abbrev Column := Hs ℝ X ⊤ 2 (-1/2)
abbrev Source := L2 ℝ ℝ ⊤ (-5/2)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X → E}

theorem size_nonneg (u : X → E) : 0 ≤ size u := ENNReal.toReal_nonneg

theorem size_sq (u : X → E) : size u ^ 2 = (normSq ⊤ 2 (-1/2) u).toReal := by
  rw [size,← ENNReal.toReal_pow,weightedNorm_sq]

theorem size_congr [CompleteSpace E] (hu : MemA u) (he : u =ᵐ[volume] v) :
    size u = size v := by
  rw [size,size,hu.1.norm_congr (show u =ᵐ[vol ⊤] v by rwa [vol_top])]

theorem size_coord {F ι : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (b : OrthonormalBasis ι ℝ F) {f : X → F} (hf : MemA f) :
    size f ^ 2 = ∑ i, size (fun x => coordinate b i (f x)) ^ 2 := by
  simp only [size_sq]
  rw [normSq_coordinates b hf.1,ENNReal.toReal_sum]
  intro i _
  rw [← weightedNorm_sq]
  exact ENNReal.pow_ne_top (hf.coordinate_bound b i).1.2.ne

end General

theorem vec_mem {u : X → X} : MemA u ↔ ∀ i, MemA (fun x => u x i) := by
  simpa only [coordinate_apply,EuclideanSpace.basisFun_repr] using!
    (memWeighted_iff_coordinates (f := u) (Ω := ⊤) (s := 2) (δ := -1/2)
      (EuclideanSpace.basisFun (Fin 3) ℝ))

theorem vec_sq {u : X → X} (hu : MemA u) :
    size u ^ 2 = ∑ i, size (fun x => u x i) ^ 2 := by
  simpa only [coordinate_apply,EuclideanSpace.basisFun_repr] using!
    size_coord (EuclideanSpace.basisFun (Fin 3) ℝ) hu

local instance : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3

def matrixBasis : OrthonormalBasis (Fin 3 × Fin 3) ℝ (Mat 3) :=
  OrthonormalBasis.ofRepr {
    toFun := fun P => WithLp.toLp 2 fun ij => P ij.1 ij.2
    invFun := fun v => Matrix.of fun i j => v (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    norm_map' := by
      intro P
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,frobenius_norm_sq]
      rfl }

theorem matrix_entry (ij : Fin 3 × Fin 3) (P : Mat 3) :
    coordinate matrixBasis ij P = P ij.1 ij.2 := rfl

variable {p : X → Mat 3}

theorem mat_mem : MemA p ↔ ∀ i j, MemA (fun x => p x i j) := by
  simpa only [matrix_entry,Prod.forall] using!
    (memWeighted_iff_coordinates (f := p) (Ω := ⊤) (s := 2) (δ := -1/2) matrixBasis)

theorem mat_sq (hp : MemA p) :
    size p ^ 2 = ∑ i, ∑ j, size (fun x => p x i j) ^ 2 := by
  simpa only [matrix_entry,Fintype.sum_prod_type] using! size_coord matrixBasis hp

theorem column_entry (p : X → Mat 3) (i : Fin 3) (x : X) (j : Fin 3) :
    euclideanOperator (p x) (axis i) j = p x j i := by
  simp [euclideanOperator_apply,axis]

theorem column_mem (hp : MemA p) (i : Fin 3) :
    MemA (fun x => euclideanOperator (p x) (axis i)) := by
  rw [vec_mem]
  simp only [column_entry]
  exact fun j => mat_mem.mp hp j i

theorem column_size (hp : MemA p) (i : Fin 3) :
    size (fun x => euclideanOperator (p x) (axis i)) ≤ size p := by
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [vec_sq (column_mem hp i),mat_sq hp]
  simp only [column_entry]
  exact Finset.sum_le_sum fun j _ =>
    Finset.single_le_sum (f := fun k => size (fun x => p x j k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

end Curvature.Weighted.Anchored
