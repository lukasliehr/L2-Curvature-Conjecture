import Curvature.Optical.Massive.Sobolev.Levels
import Curvature.Optical.Massive.Sobolev.Pivot

/-!
# The two interpolated bounds with a real Fourier target

Use the same constant in both directions. The original order-one
norm, rather than a limiting interpolation constant, is used at
the endpoints.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sobolev (L2Class Hs)
open Sharp.Euclidean (realSize)
open Sums (factor)
variable {ι : Type*} [Fintype ι] {K s : ℝ} {p q : ι → ℕ}

def bound (K : ℝ) (p q : ι → ℕ) (s : ℝ) :=
  endpoint K p q * max (factor s) (factor s)⁻¹

theorem bound_ge : 1 ≤ bound K p q s :=
  one_le_mul_of_one_le_of_one_le endpoint_ge (Sums.adjustment_ge s)

theorem bound_zero : bound K p q 0 = endpoint K p q := by simp [bound,factor]
theorem bound_one : bound K p q 1 = endpoint K p q := by simp [bound,factor]

namespace Sums

variable {V Y E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (i : V →L[ℝ] Y) (hi : Function.Injective i) {B : ℝ}

theorem forward_estimate (U : Y →L[ℝ] L2Class 2 E) (hB : 0 < B)
    (h₀ : ∀ x, ‖U x‖ ≤ B * ‖x‖)
    (h₁ : ∀ v, ∃ w, Hs.realPhysical zero_le_one w = U (i v) ∧ ‖w‖ ≤ B * ‖v‖)
    (hs : s ∈ Icc (0:ℝ) 1) (x : Y) :
    realSize s (U x) ≤ ENNReal.ofReal (B * max (factor s) (factor s)⁻¹) * level i hi s x := by
  have hh := transfer_level i (Hs.realPhysical zero_le_one) hi
    (Hs.realPhysical_injective zero_le_one) U hB h₀ h₁ x s
  rw [real_level hs] at hh
  exact forward_factor hB.le hh

theorem back_estimate (U : L2Class 2 E →L[ℝ] Y) (hB : 0 < B)
    (h₀ : ∀ x, ‖U x‖ ≤ B * ‖x‖)
    (h₁ : ∀ v, ∃ w, i w = U (Hs.realPhysical zero_le_one v) ∧ ‖w‖ ≤ B * ‖v‖)
    (hs : s ∈ Icc (0:ℝ) 1) (x : L2Class 2 E) :
    level i hi s (U x) ≤ ENNReal.ofReal (B * max (factor s) (factor s)⁻¹) * realSize s x := by
  have hh := transfer_level (Hs.realPhysical zero_le_one) i
    (Hs.realPhysical_injective zero_le_one) hi U hB h₀ h₁ x s
  rw [real_level hs] at hh
  exact reverse_factor hB.le hh

end Sums
end Curvature.Optical.Massive
