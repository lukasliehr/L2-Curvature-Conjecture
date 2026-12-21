import Curvature.Heat.Scale.Power
import Curvature.Heat.Scale.Operators.Pair

/-!
# Endpoint bounds on a resolvent couple

When the second endpoint constant vanishes, use density of
the square-root range and the first endpoint bound. This gives
the zero map on the whole Hilbert space.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale
open Interpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {s M₀ M₁ : ℝ} (T : H →ₗ[ℂ] H)
    (hT : ∀ x, ‖T x‖ ≤ M₀ * ‖x‖)
    (hD : ∀ y, ∃ z, power hR (1/2) z = T (power hR (1/2) y) ∧ ‖z‖ ≤ M₁ * ‖y‖)

include hT hD

theorem operator_transfers (x : H) :
    Pair.Transfers (pair hR hi) (pair hR hi) M₀ M₁ x (T x) := by
  intro u v he
  obtain ⟨z,hz,hz'⟩ := hD v
  refine ⟨T u,z,?_,hT u,hz'⟩
  change T u + power hR (1/2) z = T x
  rw [hz,← map_add]
  exact congrArg T he

include hi in
theorem operator_zero (h : M₀ = 0 ∨ M₁ = 0) : ∀ x, T x = 0 := by
  rcases h with rfl|rfl
  · intro x
    exact norm_le_zero_iff.mp (by simpa only [zero_mul] using hT x)
  have he : (T : H → H) = (fun _ => (0:H)) := by
    refine (dense hR hi (by norm_num : (1:ℝ)/2 ∈ Ioc (0:ℝ) 1)).equalizer
      (T.mkContinuous M₀ hT).continuous continuous_const ?_
    funext y
    obtain ⟨z,hz,hz'⟩ := hD y
    have hz0 : z = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using hz')
    exact hz.symm.trans ((congrArg (power hR (1/2)) hz0).trans (map_zero _))
  exact congrFun he

theorem operator_size (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ M₁) (s : ℝ) (x : H) :
    (pair hR hi).size s (T x) ≤ ENNReal.ofReal (M₀^(1-s)*M₁^s) * (pair hR hi).size s x := by
  by_cases h : M₀ = 0 ∨ M₁ = 0
  · rw [operator_zero hR hi T hT hD h x,Pair.size_zero]
    exact zero_le
  obtain ⟨ha,hb⟩ := not_or.mp h
  exact (operator_transfers hR hi T hT hD x).size_power (mem_total _ _ x)
    (lt_of_le_of_ne h₀ (Ne.symm ha)) (lt_of_le_of_ne h₁ (Ne.symm hb)) s

omit hT hD [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem operator_cancel {x y : H} {C M : ℝ} {a b : ℝ≥0∞}
    (hc : 0 < C) (hm : 0 ≤ M)
    (hx : a^2 = ENNReal.ofReal C * ‖x‖ₑ ^ 2)
    (hy : b^2 = ENNReal.ofReal C * ‖y‖ₑ ^ 2)
    (he : b ≤ ENNReal.ofReal M * a) : ‖y‖ ≤ M * ‖x‖ := by
  have hh := pow_le_pow_left₀ zero_le he 2
  rw [mul_pow,hy,hx] at hh
  have hr := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_pow,toReal_enorm,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hm,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_pow,toReal_enorm] at hr
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [mul_pow]
  exact (mul_le_mul_iff_right₀ hc).mp (hr.trans_eq (mul_left_comm _ _ _))

end Curvature.Heat.Scale
