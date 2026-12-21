import Curvature.Weighted.ExteriorCutoff.Integral
import Curvature.Analysis.Partition

/-!
# An exterior cutoff with a plateau at the inner boundary

For `st:fd203-1:weighted-exterior` take a cutoff equal to one on a
neighbourhood of the inner closed ball, then use its complement.
This allows arbitrary total representatives of the exterior input.
-/

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Extension.Ball.Density (D₁ D₁_continuous D₁_smul_bound)
open Sobolev (S₃ S₃_pos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {b C : ℝ} {η : X → ℝ} {u : X → E}

def Plateau (b C : ℝ) (η : X → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ (∀ x, ‖η x‖ ≤ 1) ∧ (∀ x ∉ exterior b, η =ᶠ[𝓝 x] fun _ => 0) ∧
  (∀ x ∈ exterior (2*b), η x = 1) ∧ (∀ x, weight x * ‖D₁ η x‖ ≤ C)

theorem plateau (hb : 0 < b) : ∃ (C : ℝ) (η : X → ℝ), 0 ≤ C ∧ Plateau b C η := by
  obtain ⟨ψ,hψ,hp,_,hk,⟨U,hu,hk',he⟩,_⟩ := euclidean_cutoff
    (isCompact_closedBall (0:X) b) isOpen_ball (closedBall_subset_ball (by linarith : b < 2*b))
  let η := fun x => 1 - ψ x
  have hs : ContDiff ℝ ∞ η := contDiff_const.sub hψ
  have hc := weight_smooth.continuous.mul (D₁_continuous hs).norm
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:X) (2*b)).exists_bound_of_continuousOn hc.continuousOn
  have hh (x : X) (hx : x ∉ Metric.ball (0:X) (2*b)) : η =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hk h))] with y hy
    exact sub_eq_self.mpr hy
  refine ⟨max 0 D,η,le_max_left _ _,hs,?_,?_,?_,?_⟩
  · intro x
    rw [show η x = 1 - ψ x from rfl,Real.norm_of_nonneg (sub_nonneg.mpr (hp x).2)]
    exact sub_le_self _ (hp x).1
  · intro x hx
    filter_upwards [hu.eventually_mem (hk' (mem_closedBall_zero_iff.mpr (le_of_not_gt hx)))]
      with y hy
    exact sub_eq_zero.mpr (he y hy).symm
  · intro x hx
    exact (hh x (fun h => (show 2*b < ‖x‖ from hx).asymm (mem_ball_zero_iff.mp h))).eq_of_nhds
  · intro x
    by_cases h : x ∈ Metric.ball (0:X) (2*b)
    · exact (le_abs_self _).trans ((hD x (ball_subset_closedBall h)).trans (le_max_right _ _))
    have hz : D₁ η x = 0 := (constant_derivatives (hh x h)).1
    rw [hz,norm_zero,mul_zero]
    exact le_max_left _ _

omit [FiniteDimensional ℝ E] in
theorem plateau_smooth (hη : Plateau b C η) (hu : ContDiffOn ℝ ∞ u (exterior b)) :
    ContDiff ℝ ∞ (η • u) ∧ ∀ x ∉ exterior b, (η • u) x = 0 ∧ D₁ (η • u) x = 0 := by
  have he (x) (hx : x ∉ exterior b) : η • u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hη.2.2.1 x hx] with y hy
    rw [Pi.smul_apply',hy,zero_smul]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx =>
    ⟨(he x hx).eq_of_nhds,(constant_derivatives (he x hx)).1⟩⟩
  by_cases hx : x ∈ exterior b
  · exact hη.1.contDiffAt.smul (hu.contDiffAt ((exterior b).isOpen.mem_nhds hx))
  exact contDiffAt_const.congr_of_eventuallyEq (he x hx)

omit [FiniteDimensional ℝ E] in
theorem plateau_product (hη : Plateau b C η) (hu : ContDiffOn ℝ ∞ u (exterior b))
    (x : X) (hx : x ∈ exterior b) :
    length 1 (D₁ (η • u)) x ≤ length 1 (D₁ u) x + C * length 0 u x := by
  have hh := D₁_smul_bound hη.1.contDiffAt (hu.contDiffAt ((exterior b).isOpen.mem_nhds hx))
  simp only [length,powWeight_norm,Real.rpow_one,Real.rpow_zero,one_mul]
  apply (mul_le_mul_of_nonneg_left hh (weight_pos x).le).trans
  rw [mul_add,← mul_assoc (weight x) ‖D₁ η x‖]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (hη.2.1 x)) (weight_pos x).le)
    (mul_le_mul_of_nonneg_right (hη.2.2.2.2 x) (norm_nonneg _))

end Curvature.Weighted.ExteriorCutoff
