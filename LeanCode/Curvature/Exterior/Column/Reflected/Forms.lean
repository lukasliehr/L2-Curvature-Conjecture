import Curvature.Exterior.Column.Reflected.Basic

/-!
# Operator bounds around the flat form

For `st:fd094-1:comparison`, test the flat form on a vector and
its time reflection. The resulting lower bound controls the inverse
on the dual norm. On the spatial subspace the test vector is unchanged.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Column.Reflected

open Einstein (X eta)
open Registration.EndModel (asForm form_bound)
open Sobolev (axis)

def flat : Chart.Form X := asForm eta

theorem flat_apply (u v : X) : flat u v = ⟪u,D v⟫ :=
  Parabolic.Graph.form_inner eta.val u v

theorem flat_reflected : both flat = flat := by
  ext u v
  rw [both_apply,flat_apply,D_D,real_inner_comm]
  exact (flat_apply v u).symm.trans (RicciCoordinates.form_symm (Einstein.symm eta) v u)

theorem both_norm (B : Chart.Form X) : ‖both B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  simpa only [D_norm] using! B.le_opNorm₂ (D v) (D w)

theorem flat_isometry (v : X) : ‖flat v‖ = ‖v‖ := by
  have hn := (form_bound eta).trans_eq Einstein.eta_norm
  refine le_antisymm (((flat.le_of_opNorm_le hn) v).trans_eq (one_mul _)) ?_
  rcases (norm_nonneg v).eq_or_lt with h|h
  · rw [← h]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ h
  have hi := (Real.le_norm_self _).trans ((flat v).le_opNorm (D v))
  rw [flat_apply,D_D,real_inner_self_eq_norm_sq,D_norm,sq] at hi
  exact hi

variable {B : Chart.Form X} (hB : ‖B - flat‖ ≤ 1/400)
include hB

theorem norm_le : ‖B‖ ≤ 8 := by
  have hf : ‖flat‖ ≤ 1 := (form_bound eta).trans_eq Einstein.eta_norm
  exact (norm_le_norm_sub_add B flat).trans (by linarith)

theorem two_sided (v : X) :
    399/400 * ‖v‖ ≤ ‖B v‖ ∧ ‖B v‖ ≤ 401/400 * ‖v‖ := by
  have hh := abs_le.mp ((abs_norm_sub_norm_le (B v) (flat v)).trans
    ((B-flat).le_of_opNorm_le hB v))
  rw [flat_isometry] at hh
  constructor <;> linarith

theorem invertible : B.IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v he
  have hh := (two_sided hB (u-v)).1
  rw [map_sub,he,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem inverse_le : ‖B.inverse‖ ≤ 8 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  have hh := (two_sided hB (B.inverse q)).1
  rw [(invertible hB).self_apply_inverse] at hh
  linarith [norm_nonneg q]

theorem lower (v : X) (hv : v 0 = 0) : ‖v‖^2 / 4 ≤ B v v := by
  have hd : D v = v := by
    ext i
    cases i using Fin.cases <;> simp [D_apply,hv]
  have hh := (B-flat).le_opNorm₂ v v
  have h := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) (norm_nonneg _))
  rw [sub_apply,sub_apply,flat_apply,hd,real_inner_self_eq_norm_sq,Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).1,sq_nonneg ‖v‖]

theorem timelike : B (axis 0) (axis 0) < 0 := by
  have h := (B-flat).le_opNorm₂ (axis 0) (axis 0)
  rw [sub_apply,sub_apply,flat_apply,D_zero,inner_neg_right,real_inner_self_eq_norm_sq,
    Sobolev.norm_axis,Real.norm_eq_abs] at h
  linarith only [h,hB,le_abs_self (B (axis 0) (axis 0) - -(1:ℝ)^2)]

end Curvature.Exterior.Column.Reflected
