import Curvature.Extension.Classical.Products.Scalar

/-!
# Bilinear maps on array-valued spaces

Lift a scalar Sobolev product by finite orthonormal expansion. Each
summand consists of two coordinate projections, the scalar product,
and injection along a fixed vector. This retains the actual ordered
Hilbert norms and gives a continuous bilinear map on their classes.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {r s t : ℕ} {α β γ : ℝ}

theorem Space.repr_sum [CompleteSpace G] {ι J : Type} [Fintype ι] {L : Layout t ι}
    (S : Finset J) (u : J → Space L G γ) :
    (∑ i ∈ S, u i).repr =ᵐ[vol ⊤] fun x => ∑ i ∈ S, (u i).repr x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using! (Space.repr_zero (L := L) (E := G) (ν := γ))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine (Space.repr_add _ _).trans ?_
    filter_upwards [ih] with x hx
    rw [Pi.add_apply, hx, Finset.sum_insert hi]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]

private def postcomp {D H J : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (B : D →L[ℝ] H →L[ℝ] J) (L : J →L[ℝ] K) : D →L[ℝ] H →L[ℝ] K :=
  ((ContinuousLinearMap.compL ℝ H J K) L).comp B

namespace ScalarProduct

variable (h : ScalarProduct r s t α β γ)

/-- One coordinate of each input, with fixed output vector. -/
def component (φ : E →L[ℝ] ℝ) (ψ : F →L[ℝ] ℝ) (v : G) :
    Ordered E r α →L[ℝ] Ordered F s β →L[ℝ] Ordered G t γ :=
  postcomp (h.op.bilinearComp (mapField (orderedLayout r) α φ)
    (mapField (orderedLayout s) β ψ))
    (mapField (orderedLayout t) γ ((ContinuousLinearMap.id ℝ ℝ).smulRight v))

theorem component_repr (φ : E →L[ℝ] ℝ) (ψ : F →L[ℝ] ℝ) (v : G)
    (u : Ordered E r α) (w : Ordered F s β) :
    (h.component φ ψ v u w).repr =ᵐ[vol ⊤]
      fun x => (φ (u.repr x) * ψ (w.repr x)) • v := by
  let a := mapField (orderedLayout r) α φ u
  let b := mapField (orderedLayout s) β ψ w
  refine (mapField_repr ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (h.op a b)).trans ?_
  filter_upwards [h.op_repr a b, mapField_repr φ u, mapField_repr ψ w] with x he hf hg
  rw [he, Pi.mul_apply]
  dsimp only [a, b]
  rw [hf, hg]
  rfl

/-- The basis is used for construction only. The pointwise identity below
holds for the original bilinear map and makes no reference to a basis. -/
def lift (B : E →L[ℝ] F →L[ℝ] G) :
    Ordered E r α →L[ℝ] Ordered F s β →L[ℝ] Ordered G t γ :=
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  ∑ i, ∑ j, h.component (coordinate b i) (coordinate c j) (B (b i) (c j))

theorem lift_repr (B : E →L[ℝ] F →L[ℝ] G) (u : Ordered E r α) (v : Ordered F s β) :
    (h.lift B u v).repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x) := by
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  let A (i : Fin (finrank ℝ E)) (j : Fin (finrank ℝ F)) :=
    h.component (coordinate b i) (coordinate c j) (B (b i) (c j)) u v
  have he : h.lift B u v = ∑ i, ∑ j, A i j := by
    simp only [lift, sum_apply, A, b, c]
  rw [he, ← vol_top]
  refine (Space.repr_sum Finset.univ (fun i => ∑ j, A i j)).trans ?_
  have hi : ∀ᵐ x ∂vol ⊤, ∀ i, (∑ j, A i j).repr x = ∑ j, (A i j).repr x :=
    ae_all_iff.mpr fun i => Space.repr_sum Finset.univ (A i)
  have hj : ∀ᵐ x ∂vol ⊤, ∀ i j,
      (A i j).repr x = (coordinate b i (u.repr x) * coordinate c j (v.repr x)) • B (b i) (c j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h.component_repr _ _ _ u v
  filter_upwards [hi, hj] with x hx hy
  simp only [hx, hy, coordinate_apply, mul_smul]
  conv_rhs =>
    rw [← b.sum_repr (u.repr x), ← c.sum_repr (v.repr x)]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end ScalarProduct
end Curvature.Extension.Classical
