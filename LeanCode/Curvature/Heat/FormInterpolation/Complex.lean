import Curvature.Heat.FormInterpolation.Pair
import Curvature.Heat.Scale.Range

/-!
# The complex half-order interpolation space

The fourth root is the resolvent power with exponent (1/2)/2.
Outside its range the cost is infinite.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.ClosedForm

open Interpolation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

theorem interpolation_mem (x : H) :
    x ∈ F.pair.finite (1/2) ↔ x ∈ F.quarter.range := by
  rw [F.interpolation_finite_eq,F.quarter_eq_power]
  exact Scale.mem_iff F.resolvent_positiveContraction F.resolvent_injective (by norm_num) x

theorem interpolation_size (x : H) :
    F.pair.size (1/2) (F.quarter x) ^ 2 = ENNReal.ofReal (c (1/2)) * ‖x‖ₑ ^ 2 := by
  rw [F.interpolation_size_eq,F.quarter_eq_power]
  exact Scale.on_range F.resolvent_positiveContraction F.resolvent_injective (by norm_num) x

theorem interpolation_infinite {x : H} (hx : x ∉ F.quarter.range) :
    F.pair.size (1/2) x = ⊤ := by
  by_contra h
  exact hx ((F.interpolation_mem x).mp ⟨F.mem_pair x,lt_top_iff_ne_top.mpr h⟩)

theorem interpolation_norm (x : H) (h : F.quarter x ∈ F.pair.finite (1/2)) :
    F.pair.seminorm (1/2) ⟨F.quarter x,h⟩ ^ 2 = c (1/2) * ‖x‖ ^ 2 := by
  have he := congrArg ENNReal.toReal (F.interpolation_size x)
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (c_pos (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)).le,ENNReal.toReal_pow,toReal_enorm] at he
  exact he

theorem interpolation_norm_eq (x : H) (h : F.quarter x ∈ F.pair.finite (1/2)) :
    F.pair.seminorm (1/2) ⟨F.quarter x,h⟩ = √(c (1/2)) * ‖x‖ := by
  rw [← Real.sqrt_sq (show 0 ≤ F.pair.seminorm (1/2) ⟨F.quarter x,h⟩ from ENNReal.toReal_nonneg),
    F.interpolation_norm,Real.sqrt_mul
      (c_pos (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)).le,Real.sqrt_sq (norm_nonneg _)]

theorem form_interpolation :
    F.pair.finite (1/2) = F.quarter.range ∧ Function.Injective F.quarter ∧
    ∀ x : H, F.pair.size (1/2) (F.quarter x) ^ 2 = ENNReal.ofReal (c (1/2)) * ‖x‖ₑ ^ 2 :=
  ⟨SetLike.ext F.interpolation_mem,F.quarter_injective,F.interpolation_size⟩

end Curvature.Heat.ClosedForm
