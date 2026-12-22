import Curvature.Optical.Massive.Blocks.Extra
import Curvature.Optical.Massive.Blocks.First

/-!
# Metric compatibility of block rotations

For `st:fd110-1:blocks`, the covector rotation is skew and the
sum of the slot rotations remains skew. This will give the adjoint
identity used to close the gradient graph in the area spaces.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def Metric (D : Block W) : Prop := ∀ u v, ⟪D.S u,v⟫_ℂ = -⟪u,D.S v⟫_ℂ

theorem extra_S_zero [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    (D : Block W) (u : Extra W) : D.extra.S u 0 = D.S (u 0) - u 1 := by
  simp [extra_S,Fin.sum_univ_two,turn]

theorem extra_S_one [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    (D : Block W) (u : Extra W) : D.extra.S u 1 = D.S (u 1) + u 0 := by
  simp [extra_S,Fin.sum_univ_two,turn]

theorem Metric.extra [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {D : Block W} (h : D.Metric) : D.extra.Metric := by
  intro u v
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [Fin.sum_univ_two,extra_S_zero,extra_S_one,inner_sub_left,
    inner_sub_right,inner_add_left,inner_add_right,h _ _]
  abel

end Block

theorem turnCovector_skew (u v : Covector) : ⟪turnCovector u,v⟫_ℂ = -⟪u,turnCovector v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_two,
    (turnCovector_entries u).1,(turnCovector_entries u).2,(turnCovector_entries v).1,
    (turnCovector_entries v).2,inner_neg_left,inner_neg_right]
  abel

theorem turnTensor_skew (u v : stf ℂ) : ⟪turnTensor u,v⟫_ℂ = -⟪u,turnTensor v⟫_ℂ := by
  change ⟪(turnTensor u).val,v.val⟫_ℂ = -⟪u.val,(turnTensor v).val⟫_ℂ
  rw [turnTensor_apply,turnTensor_apply,inner_neg_left,inner_neg_right,
    Hodge.Components.action_skew turn turn_skew]

theorem metric₁ : block₁.Metric := by
  intro u v
  change ⟪rotation₁ u,v⟫_ℂ = -⟪u,rotation₁ v⟫_ℂ
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,rotation₁_apply,rotation₁_apply]
  simp only [inner_zero_left,inner_zero_right,zero_add,turnCovector_skew]

theorem metric₂ : block₂.Metric := by
  intro u v
  change ⟪rotation₂ u,v⟫_ℂ = -⟪u,rotation₂ v⟫_ℂ
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,rotation₂_apply,rotation₂_apply]
  simp only [turnTensor_skew,turnCovector_skew,neg_add]

end Curvature.Optical.Massive
