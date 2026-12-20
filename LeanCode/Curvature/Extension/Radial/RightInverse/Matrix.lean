import Curvature.Extension.Radial.RightInverse.Specialize
import Curvature.Extension.Classical.Pairs

/-!
# Lifting scalar convolutions to the symmetric matrix slots

For the two homogeneous operators in `sc:ce-radial:momentum-right-inverse`
we store just symmetric arrays. Integrating a finite linear combination
of columns gives the momentum operator, whose trace vanishes a.e.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical

theorem on_volume {P : X → Prop} (h : ∀ᵐ x ∂vol ⊤, P x) : ∀ᵐ x ∂volume, P x :=
  h.filter_mono (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [volume_top]))

theorem repr_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type*} (I : Finset ι) (u : ι → Ordered E s ν) :
    (∑ i ∈ I, u i).repr =ᵐ[volume] fun x => ∑ i ∈ I, (u i).repr x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using!
      on_volume (Space.repr_zero (L := orderedLayout s) (ν := ν) (E := E))
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [on_volume (Space.repr_add (u i) (∑ j ∈ I, u j)), ih] with x hx h
    rw [hx, Pi.add_apply, h, Finset.sum_insert hi]

/-- A symmetric basis matrix indexed by its sorted pair. Reversed pairs
give zero matrices, keeping the indexing a product. -/
def symAxis (ij : Spatial × Spatial) : Sym :=
  ⟨WithLp.toLp 2 fun k => if (min k.1 k.2, max k.1 k.2) = ij then 1 else 0, by
    intro i j
    change (if (min i j, max i j) = ij then (1 : ℝ) else 0) =
      if (min j i, max j i) = ij then 1 else 0
    rw [min_comm, max_comm]⟩

def insertAxis (ij : Spatial × Spatial) := ContinuousLinearMap.toSpanSingleton ℝ (symAxis ij)

theorem entries_insertAxis (ij : Spatial × Spatial) (a : ℝ) (i j : Spatial) :
    entries (insertAxis ij a).val i j = if (min i j, max i j) = ij then a else 0 := by
  change a * (if (min i j, max i j) = ij then (1 : ℝ) else 0) = _
  rw [mul_ite, mul_one, mul_zero]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {s : ℕ} {ν : ℝ}

def assemble (L : Spatial → Spatial → B →L[ℝ] Ordered ℝ s ν) :
    B →L[ℝ] Ordered Sym s ν :=
  ∑ ij : Spatial × Spatial, (mapField (orderedLayout s) ν (insertAxis ij)).comp (L ij.1 ij.2)

theorem assemble_repr (L : Spatial → Spatial → B →L[ℝ] Ordered ℝ s ν) (u : B)
    (i j : Spatial) :
    (fun x => matrixField (assemble L u).repr x i j) =ᵐ[volume]
      (L (min i j) (max i j) u).repr := by
  let V (ij : Spatial × Spatial) :=
    mapField (orderedLayout s) ν (insertAxis ij) (L ij.1 ij.2 u)
  have he : assemble L u = ∑ ij, V ij := by
    rw [assemble, sum_apply]
    rfl
  have hc (ij : Spatial × Spatial) :
      (V ij).repr =ᵐ[volume] fun x => insertAxis ij ((L ij.1 ij.2 u).repr x) :=
    on_volume (mapField_repr _ _)
  filter_upwards [repr_sum Finset.univ V, ae_all_iff.mpr hc] with x hx hc
  rw [he, matrixField, hx]
  simp only [hc, Submodule.coe_sum, map_sum, Matrix.sum_apply, entries_insertAxis,
    Fintype.sum_ite_eq]

def sourceComponent (k : Spatial) : Z X →L[ℝ] Z ℝ :=
  mapField (orderedLayout 0) (-5/2) (EuclideanSpace.proj k)

theorem sourceComponent_repr (k : Spatial) (u : Z X) :
    (sourceComponent k u).repr =ᵐ[volume] fun y => u.repr y k :=
  on_volume (mapField_repr (EuclideanSpace.proj k) u)

namespace ScalarBound

variable (H : ScalarBound)

def scalarMatrix (H : ScalarBound) (a : Dir) : Z ℝ →L[ℝ] A Sym :=
  assemble (H.scalar a)

theorem scalarMatrix_repr (H : ScalarBound) (a : Dir) (u : Z ℝ) (i j : Spatial) :
    (fun x => matrixField (H.scalarMatrix a u).repr x i j) =ᵐ[volume]
      fun x => ∫ y, K₂ a (x - y) (u.repr y) i j := by
  refine ((assemble_repr (H.scalar a) u i j).trans (H.scalar_repr a _ _ u)).trans
    (.of_forall fun x => ?_)
  apply integral_congr_ae
  filter_upwards with y
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hij, max_eq_left hij, (K₂_symm a _ _).apply i j]

def row (H : ScalarBound) (a : Dir) (i j : Spatial) : Z X →L[ℝ] Classical.T ℝ :=
  ∑ k, (H.column a k i j).comp (sourceComponent k)

def vectorMatrix (H : ScalarBound) (a : Dir) : Z X →L[ℝ] Classical.T Sym :=
  assemble (H.row a)

private theorem column_congr (a : Dir) (u : Z X) (k i j : Spatial) (x : X) :
    (fun y => kernelColumn a k (x - y) i j * (sourceComponent k u).repr y) =ᵐ[volume]
      fun y => u.repr y k * kernelColumn a k (x - y) i j := by
  filter_upwards [sourceComponent_repr k u] with y hy
  rw [hy, mul_comm]

include H in
theorem vector_integrable (a : Dir) (u : Z X) (i j : Spatial) :
    ∀ᵐ x ∂volume, Integrable (fun y => K₁ a (x - y) (u.repr y) i j) := by
  filter_upwards [ae_all_iff.mpr fun k =>
    H.column_integrable a k i j (sourceComponent k u)] with x hx
  simp only [K₁_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact integrable_finsetSum _ fun k _ => (hx k).congr (column_congr a u k i j x)

theorem row_repr (H : ScalarBound) (a : Dir) (u : Z X) (i j : Spatial) :
    (H.row a i j u).repr =ᵐ[volume] fun x => ∫ y, K₁ a (x - y) (u.repr y) i j := by
  let V := fun k => H.column a k i j (sourceComponent k u)
  have he : H.row a i j u = ∑ k, V k := by
    rw [row, sum_apply]
    rfl
  rw [he]
  refine (repr_sum Finset.univ V).trans ?_
  filter_upwards [ae_all_iff.mpr fun k => H.column_repr a k i j (sourceComponent k u),
    ae_all_iff.mpr fun k => H.column_integrable a k i j (sourceComponent k u)] with x hx hi
  simp only [K₁_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ (fun k _ => (hi k).congr (column_congr a u k i j x))]
  exact Finset.sum_congr rfl fun k _ => (hx k).trans (integral_congr_ae (column_congr a u k i j x))

theorem vectorMatrix_repr (H : ScalarBound) (a : Dir) (u : Z X) (i j : Spatial) :
    (fun x => matrixField (H.vectorMatrix a u).repr x i j) =ᵐ[volume]
      fun x => ∫ y, K₁ a (x - y) (u.repr y) i j := by
  refine ((assemble_repr (H.row a) u i j).trans (H.row_repr a u _ _)).trans
    (.of_forall fun x => ?_)
  apply integral_congr_ae
  filter_upwards with y
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hij, max_eq_left hij, (K₁_symm a _ _).apply i j]

theorem vectorMatrix_trace (H : ScalarBound) (a : Dir) (u : Z X) :
    ∀ᵐ x ∂volume, (matrixField (H.vectorMatrix a u).repr x).trace = 0 := by
  filter_upwards [ae_all_iff.mpr fun i => H.vectorMatrix_repr a u i i,
    ae_all_iff.mpr fun i => H.vector_integrable a u i i] with x hx hi
  change (∑ i, matrixField (H.vectorMatrix a u).repr x i i) = 0
  simp_rw [hx]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  change (∫ y, (K₁ a (x - y) (u.repr y)).trace) = 0
  simp only [K₁_trace, integral_zero]

end ScalarBound
end Curvature.Extension.Radial
