import Curvature.Optical.Massive.Rows.Structure

/-!
# The parallel family of contraction matrices

For `st:fd110-1:rows`, taking the symbol on the two orthonormal
basis covectors writes the contraction as a sum over two rows. The
column formed by applying those rows to a section intertwines the
original and differentiated connections.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Block

open Sharp (X)
open Sobolev (Gradient axis)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Block W)

def row (i : Fin 2) : W →L[ℂ] W := D.symbol (axis i)

theorem insert_axis (a i : Fin 2) (u : W) :
    insert (axis a) u i = if i = a then u else 0 := by
  by_cases h : i = a
  · subst i
    simp [insert_apply,axis]
  · simp [insert_apply,axis,h]

theorem expand (g : Gradient 2 W) : D.A g = ∑ i, D.row i (g i) := by
  have he : (∑ i, insert (axis i) (g i)) = g := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Fin.sum_univ_two,insert_axis]
  exact (congrArg D.A he.symm).trans (map_sum _ _ _)

def column : W →L[ℂ] Extra W :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => D.row i u
    map_add' u v := PiLp.ext fun i => map_add (D.row i) u v
    map_smul' c u := PiLp.ext fun i => map_smul (D.row i) c u }

theorem column_apply (u : W) (i : Fin 2) : D.column u i = D.row i u := rfl

namespace Clifford

variable {D} (h : D.Clifford)
include h

theorem row_S (i : Fin 2) (u : W) :
    D.S (D.row i u) = D.row i (D.S u) + ∑ j, turn j i • D.row j u := by
  change D.S (D.A (insert (axis i) u)) = _
  rw [h.parallel,D.expand]
  fin_cases i <;> simp [Fin.sum_univ_two,extra_S_zero,extra_S_one,insert_axis,turn]
  abel

theorem column_rotation (u : W) : D.extra.S (D.column u) = D.column (D.S u) := by
  apply PiLp.ext
  intro i
  simp only [extra_S,column_apply,h.row_S,add_sub_cancel_right]

theorem column_gradient (L : Coordinates) {u : X → W} {x : X} (hu : DifferentiableAt ℝ u x)
    (i : Fin 2) :
    D.extra.grad L (fun y => D.column (u y)) x i = D.column (D.grad L u x i) := by
  let T := D.column.restrictScalars ℝ
  rw [grad_apply,grad_apply,h.column_rotation,map_add,D.column.map_smul_of_tower]
  change fderiv ℝ (T ∘ u) x (L.e x i) + _ = _
  rw [fderiv_comp _ T.differentiableAt hu,T.fderiv,ContinuousLinearMap.comp_apply]
  rfl

theorem column_pair (u : W) (g : Gradient 2 W) : ⟪D.column u,g⟫_ℂ = -⟪u,D.A g⟫_ℂ := by
  rw [D.expand,PiLp.inner_apply,inner_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h.skew (axis i) u (g i)

end Clifford
end Curvature.Optical.Massive.Block
