import Curvature.Interpolation.Norm
import Curvature.Interpolation.Constant

/-!
# Separated interpolation for a contractive inclusion

Definition 23.26. The scalar lower bound has the exact constant
needed for the resolvent and Euclidean realizations.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation

variable {𝕜 Z E F : Type*} [RCLike 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u v : Z} {r t : ℝ}

def inclusion (j : F →ₗ[𝕜] E) (hj : Function.Injective j) : Pair 𝕜 E E F :=
  ⟨LinearMap.id,j,Function.injective_id,hj⟩

namespace Pair

variable {j : F →ₗ[𝕜] E} (hj : Function.Injective j)
    (hc : ∀ v, ‖j v‖ ≤ ‖v‖) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)

theorem mem_inclusion (u : E) : u ∈ (inclusion j hj).total :=
  (mem_total _).mpr ⟨u,0,by simp [inclusion]⟩

private theorem cost_lower (a b : ℝ) (r : ℝ) :
    r^2*(a+b)^2 ≤ (1+r^2)*(a^2+r^2*b^2) := by
  nlinarith only [sq_nonneg (a - r^2*b)]

include hc
theorem lower (hr : 0 < r) (u : E) :
    r^2*‖u‖^2/(1+r^2) ≤ (inclusion j hj).K r u ^ 2 := by
  refine (Real.sqrt_le_iff.mp ?_).2
  apply (inclusion j hj).le_K hr (mem_inclusion hj u)
  intro x y he
  change x + j y = u at he
  refine Real.sqrt_le_iff.mpr ⟨cost_nonneg ..,?_⟩
  rw [cost_sq,div_le_iff₀ (by positivity),mul_comm _ (1+r^2)]
  have hu : ‖u‖ ≤ ‖x‖+‖y‖ := he ▸ (norm_add_le x (j y)).trans (add_le_add le_rfl (hc _))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu 2)
    (sq_nonneg r)).trans (cost_lower _ _ _)

include hs
theorem lower_sq (u : E) :
    ENNReal.ofReal (c s) * ‖u‖ₑ ^ 2 ≤ (inclusion j hj).size s u ^ 2 := by
  let P := inclusion j hj
  rw [extended_c hs,← lintegral_mul_const' _ _ (by finiteness),size_sq _ _ (mem_inclusion hj u)]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have ht : 0 < r := hr
  have hx := Real.rpow_pos_of_pos ht (-s)
  have he : kernel s r * ‖u‖^2 =
      r⁻¹ * (r ^ (-s))^2 * (r^2*‖u‖^2/(1+r^2)) := by
    have hh : r ^ (1-2*s) = r * (r ^ (-s))^2 := by
      rw [show 1-2*s = 1+(-s+-s) by ring,Real.rpow_add ht,Real.rpow_one,Real.rpow_add ht,sq]
    rw [kernel,hh]
    field_simp
  have hn : 0 ≤ kernel s r := div_nonneg (Real.rpow_nonneg ht.le _) (by positivity)
  have hk := P.K_nonneg r (mem_inclusion hj u)
  rw [weighted,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul hn,
    he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hx.le,mul_assoc,mul_pow,← ENNReal.ofReal_pow hk]
  exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (lower hj hc ht u)) _) _

theorem lower_norm (u : E) :
    ENNReal.ofReal (√(c s)) * ‖u‖ₑ ≤ (inclusion j hj).size s u := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two]
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (c_pos hs).le]
  exact lower_sq hj hc hs u

theorem separated {u : E} (hu : (inclusion j hj).size s u = 0) : u = 0 := by
  have hh := (lower_norm hj hc hs u).trans_eq hu
  have hc' := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (c_pos hs))).ne'
  exact enorm_eq_zero.mp ((mul_eq_zero.mp (nonpos_iff_eq_zero.mp hh)).resolve_left hc')

end Pair
end Curvature.Interpolation
