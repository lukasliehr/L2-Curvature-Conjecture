import Curvature.FIO.Branch.Basic

/-!
# Derivatives of the radial upper cutoff

Definition 26.2 and Lemma 26.3 (`st:fio-b:homogeneous-setting`,
`st:fio-b:regularization`). The first and second derivatives vanish
outside the transition annulus. Their weighted bounds are unchanged
by positive dilation, and the uncut branch has both derivatives zero.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (d : Data) (N : Scale)

def m₂ := sSup (range (fun ξ => ‖ξ‖^2 * ‖fderiv ℝ (fderiv ℝ d.ρ) ξ‖))

theorem cutoff_zero {ξ : X} (h : ‖ξ‖ < 1 ∨ 2 < ‖ξ‖) :
    fderiv ℝ d.ρ ξ = 0 ∧ fderiv ℝ (fderiv ℝ d.ρ) ξ = 0 := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, d.ρ =ᶠ[𝓝 ξ] fun _ => a := by
    rcases h with h|h
    · exact ⟨0,((isOpen_lt continuous_norm continuous_const).eventually_mem h).mono
        fun _ hy => d.low _ (le_of_lt hy)⟩
    exact ⟨1,((isOpen_lt continuous_const continuous_norm).eventually_mem h).mono
      fun _ hy => d.high _ (le_of_lt hy)⟩
  rw [ha.fderiv_eq (𝕜 := ℝ),(ha.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),fderiv_fun_const]
  simp

private theorem weighted_bounded {f : X → ℝ} (hf : Continuous f)
    (hz : ∀ ξ : X, 2 < ‖ξ‖ → f ξ = 0) : BddAbove (range f) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,?_⟩
  rintro _ ⟨ξ,rfl⟩
  by_cases h : 2 < ‖ξ‖
  · rw [hz ξ h]
    exact le_max_right ..
  exact (le_abs_self _).trans ((hC ξ (mem_closedBall_zero_iff.mpr (le_of_not_gt h))).trans
    (le_max_left ..))

theorem mρ_bounded : BddAbove (range (fun ξ => ‖ξ‖ * ‖fderiv ℝ d.ρ ξ‖)) := by
  refine weighted_bounded (continuous_norm.mul (d.smooth_ρ.continuous_fderiv (by simp)).norm)
    fun ξ h => ?_
  rw [(d.cutoff_zero (.inr h)).1,norm_zero,mul_zero]

theorem m₂_bounded : BddAbove (range (fun ξ => ‖ξ‖^2 * ‖fderiv ℝ (fderiv ℝ d.ρ) ξ‖)) := by
  have hc := (d.smooth_ρ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  refine weighted_bounded ((continuous_norm.pow 2).mul hc.norm) fun ξ h => ?_
  rw [(d.cutoff_zero (.inr h)).2,ContinuousLinearMap.opNorm_zero,mul_zero]

theorem mρ_le (ξ : X) : ‖ξ‖ * ‖fderiv ℝ d.ρ ξ‖ ≤ d.mρ :=
  le_csSup d.mρ_bounded (mem_range_self ξ)

theorem m₂_le (ξ : X) : ‖ξ‖^2 * ‖fderiv ℝ (fderiv ℝ d.ρ) ξ‖ ≤ d.m₂ :=
  le_csSup d.m₂_bounded (mem_range_self ξ)

theorem mρ_nonneg : 0 ≤ d.mρ := le_trans (by positivity) (d.mρ_le 0)
theorem m₂_nonneg : 0 ≤ d.m₂ := le_trans (by positivity) (d.m₂_le 0)

theorem τ_deriv (n : ℕ+) (ξ : X) :
    fderiv ℝ (d.τ n) ξ = -((n:ℝ)⁻¹ • fderiv ℝ d.ρ ((n:ℝ)⁻¹ • ξ)) := by
  rw [show d.τ n = _ from funext (d.τ_coe n),fderiv_const_sub,fderiv_comp_smul]

theorem τ_second (n : ℕ+) (ξ : X) :
    fderiv ℝ (fderiv ℝ (d.τ n)) ξ =
      -((n:ℝ)⁻¹ ^ 2 • fderiv ℝ (fderiv ℝ d.ρ) ((n:ℝ)⁻¹ • ξ)) := by
  let c := (n:ℝ)⁻¹
  have he : fderiv ℝ (d.τ n) = fun η => -((c • (fun ζ => fderiv ℝ d.ρ (c • ζ))) η) :=
    funext (d.τ_deriv n)
  have hl := congrFun (fderiv_const_smul_field (𝕜 := ℝ)
    (f := fun ζ => fderiv ℝ d.ρ (c • ζ)) c) ξ
  change _ = c • fderiv ℝ (fun ζ => fderiv ℝ d.ρ (c • ζ)) ξ at hl
  rw [fderiv_comp_smul,smul_smul] at hl
  rw [he,fderiv_fun_neg,hl,sq]

theorem τ_derivative_bound (ξ : X) : ‖ξ‖ * ‖fderiv ℝ (d.τ N) ξ‖ ≤ d.mρ := by
  induction N using WithTop.recTopCoe with
  | top =>
    rw [show d.τ ⊤ = fun _ => 1 from rfl,fderiv_const_apply,norm_zero,mul_zero]
    exact d.mρ_nonneg
  | coe n =>
    have hp := (inv_pos.mpr (scale_pos n)).le
    rw [d.τ_deriv,norm_neg,norm_smul_of_nonneg hp (fderiv ℝ d.ρ _),← mul_assoc,mul_comm ‖ξ‖,
      ← norm_smul_of_nonneg hp]
    exact d.mρ_le _

theorem τ_second_bound (ξ : X) : ‖ξ‖^2 * ‖fderiv ℝ (fderiv ℝ (d.τ N)) ξ‖ ≤ d.m₂ := by
  induction N using WithTop.recTopCoe with
  | top =>
    simp only [show d.τ ⊤ = fun _ => 1 from rfl,fderiv_fun_const,fderiv_zero,
      Pi.zero_apply]
    rw [ContinuousLinearMap.opNorm_zero,mul_zero]
    exact d.m₂_nonneg
  | coe n =>
    have hp := (inv_pos.mpr (scale_pos n)).le
    rw [d.τ_second,ContinuousLinearMap.opNorm_neg,norm_smul_of_nonneg (sq_nonneg (n:ℝ)⁻¹)
      (fderiv ℝ (fderiv ℝ d.ρ) _),← mul_assoc,
      ← mul_pow,mul_comm ‖ξ‖,← norm_smul_of_nonneg hp]
    exact d.m₂_le _

theorem τ_derivatives_zero (n : ℕ+) {ξ : X} (h : ‖ξ‖ < (n:ℝ) ∨ 2*(n:ℝ) < ‖ξ‖) :
    fderiv ℝ (d.τ n) ξ = 0 ∧ fderiv ℝ (fderiv ℝ (d.τ n)) ξ = 0 := by
  have hp := scale_pos n
  have hz : ‖(n:ℝ)⁻¹ • ξ‖ < 1 ∨ 2 < ‖(n:ℝ)⁻¹ • ξ‖ := by
    rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,inv_mul_lt_iff₀ hp,
      lt_inv_mul_iff₀ hp,mul_one,mul_comm (n:ℝ) 2]
    exact h
  simp only [d.τ_deriv,d.τ_second,(d.cutoff_zero hz).1,(d.cutoff_zero hz).2,smul_zero,
    neg_zero,and_self]

end Curvature.FIO.Branch.Data
