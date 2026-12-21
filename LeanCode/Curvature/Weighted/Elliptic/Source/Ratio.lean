import Curvature.Weighted.Elliptic.Norms
import Curvature.Green.Comparison.Norm

/-!
# Comparing extended sizes

For `st:fm016-2:weighted-source` a finite constant can be used
on both sides of an extended estimate, including when both
sizes are infinite. The L² comparison here needs
no choice of a new representative of a chart field.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic

def Ratio (C x y : ℝ≥0∞) := x ≤ C*y ∧ y ≤ C*x

namespace Ratio

variable {C D x y z u v : ℝ≥0∞}

theorem symm (h : Ratio C x y) : Ratio C y x := ⟨h.2,h.1⟩

theorem mono (h : Ratio C x y) (hle : C ≤ D) : Ratio D x y :=
  ⟨h.1.trans (mul_le_mul_left hle _),h.2.trans (mul_le_mul_left hle _)⟩

theorem trans (h : Ratio C x y) (h' : Ratio D y z) : Ratio (C*D) x z := by
  constructor
  · rw [mul_assoc]
    exact h.1.trans (mul_le_mul_right h'.1 _)
  · rw [mul_comm C,mul_assoc]
    exact h'.2.trans (mul_le_mul_right h.2 _)

theorem mul (h : Ratio C x y) (h' : Ratio D u v) : Ratio (C*D) (x*u) (y*v) :=
  ⟨(mul_le_mul' h.1 h'.1).trans_eq (mul_mul_mul_comm ..),
    (mul_le_mul' h.2 h'.2).trans_eq (mul_mul_mul_comm ..)⟩

theorem mul_left (h : Ratio C x y) (z : ℝ≥0∞) : Ratio C (z*x) (z*y) := by
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_right h.1 _
  · rw [mul_left_comm]
    exact mul_le_mul_right h.2 _

theorem finite (h : Ratio C x y) (hc : C < ⊤) : x < ⊤ ↔ y < ⊤ :=
  ⟨fun hx => h.2.trans_lt (ENNReal.mul_lt_top hc hx),
    fun hy => h.1.trans_lt (ENNReal.mul_lt_top hc hy)⟩

theorem real {r x y : ℝ} (hr : 0 ≤ r) (h : x ≤ r*y) (h' : y ≤ r*x) :
    Ratio (ENNReal.ofReal r) (ENNReal.ofReal x) (ENNReal.ofReal y) :=
  ⟨(ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_mul hr),
   (ENNReal.ofReal_le_ofReal h').trans_eq (ENNReal.ofReal_mul hr)⟩

theorem square {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := by
  have he := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_two,← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.rpow_rpow_inv two_ne_zero] at he

theorem lp {Y E F : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Y} {f : Y → E} {g : Y → F}
    (hc : C < ⊤) (h : ∀ᵐ p ∂μ, Ratio C ‖f p‖ₑ ‖g p‖ₑ) :
    Ratio C (eLpNorm f 2 μ) (eLpNorm g 2 μ) := by
  rw [← ENNReal.coe_toNNReal hc.ne] at h ⊢
  exact ⟨eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (h.mono fun _ hx => hx.1) _,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (h.mono fun _ hx => hx.2) _⟩

end Ratio
end Curvature.Weighted.Elliptic
