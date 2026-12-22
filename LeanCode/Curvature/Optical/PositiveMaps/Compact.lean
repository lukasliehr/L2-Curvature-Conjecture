import Curvature.Optical.PositiveMaps.Basic
import Curvature.Calculus.MatrixBounds

/-!
# Compact comparison set inside the positive domain
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PositiveMaps
open Angular (Space)
open Einstein (Mat Sym symm)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {Λ : ℝ} (hΛ : 1 ≤ Λ) {z : Input}

theorem closed (Λ : ℝ) : IsClosed (comparison Λ) := by
  refine IsClosed.inter ?_ ((isClosed_Icc.preimage l_smooth.continuous).inter
    (isClosed_Icc.preimage P_smooth.continuous.norm))
  change IsClosed {z : Input | ∀ v : Space,
    Λ⁻¹ * ‖v‖^2 ≤ ⟪v,euclideanOperator (A z).val v⟫ ∧
      ⟪v,euclideanOperator (A z).val v⟫ ≤ Λ * ‖v‖^2}
  rw [setOf_forall]
  refine isClosed_iInter fun v => ?_
  have hc : Continuous (fun z => ⟪v,euclideanOperator (A z).val v⟫) :=
    continuous_const.inner ((operator.continuous.comp matrix_smooth.continuous).clm_apply
      continuous_const)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

include hΛ

theorem quadratic (hz : z ∈ comparison Λ) :
    1 / (4*Λ) ≤ Q z ∧ Q z ≤ 4*Λ := by
  have hp := zero_lt_one.trans_le hΛ
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hz.2.2.1 2
  have hhi := pow_le_pow_left₀ (norm_nonneg _) hz.2.2.2 2
  refine ⟨le_trans ?_ (hz.1 (P z)).1,(hz.1 (P z)).2.trans ?_⟩
  · exact (le_of_eq (show 1 / (4*Λ) = Λ⁻¹ * (1/2)^2 by ring)).trans
      (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hp.le))
  exact (mul_le_mul_of_nonneg_left hhi hp.le).trans_eq (by ring)

theorem subset : comparison Λ ⊆ domain := by
  intro z hz
  have hp := zero_lt_one.trans_le hΛ
  exact lt_of_lt_of_le (by positivity : 0 < 1 / (4*Λ)) (quadratic hΛ hz).1

theorem matrix_bound (hz : z ∈ comparison Λ) :
    ‖A z‖ ≤ √(3:ℝ) * Λ := by
  have hp := zero_lt_one.trans_le hΛ
  have hi := (inv_le_one_of_one_le₀ hΛ).trans hΛ
  have hh := hz.1
  simp_rw [← Parabolic.Graph.form_inner,Parabolic.Graph.form_dot] at hh
  have he := (MatrixBounds.elliptic (symm (A z)) (inv_pos.mpr hp) hi hh).1
  norm_num at he
  exact he

theorem compact : IsCompact (comparison Λ) := by
  have hp := zero_lt_one.trans_le hΛ
  refine (isCompact_closedBall (0:Input) (√3 * Λ + 3)).of_isClosed_subset (closed Λ) ?_
  intro z hz
  rw [mem_closedBall_zero_iff]
  apply le_of_sq_le_sq _ (by positivity)
  have hl : ‖l z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by linarith only [hz.2.1.1] : 0 ≤ l z)]
    exact hz.2.1.2
  rw [input_sq]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (matrix_bound hΛ hz) 2,
    pow_le_pow_left₀ (norm_nonneg _) hl 2,pow_le_pow_left₀ (norm_nonneg _) hz.2.2.2 2,
    show 0 ≤ √3 * Λ by positivity]

end Curvature.Optical.PositiveMaps
