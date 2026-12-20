import Curvature.DivCurl.Components.Norm
import Curvature.Geometry.SpatialNorms
import Curvature.Tensor.Bilinear

/-!
# Spatial component conventions for the div–curl bound

Definition 135.1 (`st:weighted-divcurl:notation`). Every displayed sum
is over the three spatial directions, and a covariant derivative has
its new index in the first position.
-/

open Module
open scoped Real

noncomputable section

namespace Curvature.DivCurl

def square (k : Block) : Block := k * k

def pair (k h : Block) : ℝ := ∑ i, ∑ j, k i j * h i j

def divergence (Dk : ThreeArray Spatial) (l : Spatial) : ℝ := ∑ j, Dk j j l

def codazzi (Dk : ThreeArray Spatial) (i j l : Spatial) : ℝ := Dk i j l - Dk j i l

theorem square_apply (k : Block) (i j : Spatial) : square k i j = ∑ p, k i p * k p j :=
  Matrix.mul_apply ..

theorem trace_apply (k : Block) : k.trace = ∑ i, k i i := rfl

theorem pair_self (k : Block) : pair k k = blockNorm k ^ 2 := by
  rw [blockNorm_sq]
  simp only [pair, sq]

theorem codazzi_skew (Dk : ThreeArray Spatial) (i j l : Spatial) :
    codazzi Dk i j l = -codazzi Dk j i l := (neg_sub _ _).symm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b : Basis Spatial ℝ V} {L : V ≃ₗ[ℝ] Dual ℝ V} {r s : ℕ}

def tensorBlock (b : Basis Spatial ℝ V) (k : Tensor V 0 2) : Block :=
  Matrix.of fun i j => Tensor.components b 0 2 k (Fin.elim0, ![i, j])

def tensorThree (b : Basis Spatial ℝ V) (Dk : Tensor V 0 3) : ThreeArray Spatial :=
  fun i j l => Tensor.components b 0 3 Dk (Fin.elim0, ![i, j, l])

theorem tensorBlock_ofBilinear [FiniteDimensional ℝ V] (b : Basis Spatial ℝ V)
    (k : LinearMap.BilinForm ℝ V) (i j : Spatial) :
    tensorBlock b (Tensor.ofBilinear k) i j = k (b i) (b j) := by
  rw [tensorBlock, Matrix.of_apply, Tensor.components_eq_evaluate, Tensor.ofBilinear_apply]
  rfl

/-- All ordered slots, including any number of derivative slots, contribute. -/
theorem tensorNorm_eq_arrayNorm (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (U : Tensor V r s) : Tensor.metricNorm L U = arrayNorm (Tensor.components b r s U) := by
  rw [Tensor.metricNorm_ortho hb, arrayNorm_eq]

theorem sum_tuples_succ {ι : Type*} [Fintype ι] {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) :
    (∑ v, f v) = ∑ i, ∑ w : Fin n → ι, f (Fin.cons i w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem pair_tensorBlock (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (k h : Tensor V 0 2) :
    pair (tensorBlock b k) (tensorBlock b h) = Tensor.metricPair L 0 2 k h := by
  rw [Tensor.metricPair_ortho hb, Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0]
  simp only [sum_tuples_succ, Fintype.sum_subsingleton _ Fin.elim0]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    have he : (Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → Spatial)) : Fin 2 → Spatial) =
        ![i, j] := by funext l; fin_cases l <;> rfl
    rw [he]
    rfl

theorem tensorNorm_block (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (k : Tensor V 0 2) :
    Tensor.metricNorm L k = blockNorm (tensorBlock b k) := by
  rw [Tensor.metricNorm, ← pair_tensorBlock hb, pair_self, Real.sqrt_sq (blockNorm_nonneg _)]

theorem tensorNorm_three (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (Dk : Tensor V 0 3) :
    Tensor.metricNorm L Dk = threeNorm (tensorThree b Dk) := by
  rw [tensorNorm_eq_arrayNorm hb, arrayNorm, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0]
  simp only [sum_tuples_succ, Fintype.sum_subsingleton _ Fin.elim0]
  unfold threeNorm
  congr 1

end Curvature.DivCurl
