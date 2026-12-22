import Curvature.Optical.Massive.EnergySpace.Transfer
import Curvature.Optical.Massive.EnergySpace.Leaf

/-!
# Arithmetic for the smooth scalarization bound

Compare the geometric gradient with the coordinate covector and
transfer the cap norm independently. All comparisons include infinity.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp.Frame (frameFactor)

def smoothCost (K : ℝ) (r : ℕ) :=
  2 + 2 * √K + (1+√K)*multiplier (scale K r * K) + |frameFactor K r (1/2)|

theorem smoothCost_pos (K : ℝ) (r : ℕ) : 0 < smoothCost K r := by
  unfold smoothCost multiplier
  positivity

namespace Smooth

variable {K : ℝ} {r : ℕ}

private theorem estimate {a l x y f g : ℝ≥0∞}
    (hxy : x ≤ 2*ENNReal.ofReal (√K)*y +
      (1+ENNReal.ofReal (√K)) * Shift.factor (scale K r * K) * a)
    (hfg : f ≤ ENNReal.ofReal (frameFactor K r (1/2)) * g) :
    l + x + a + f ≤ ENNReal.ofReal (smoothCost K r) * (l + y + a + g) := by
  let z := l + y + a + g
  let M := scale K r * K
  have hl : l ≤ z := le_self_add.trans (le_self_add.trans le_self_add)
  have hy : y ≤ z := le_add_self.trans (le_self_add.trans le_self_add)
  have ha : a ≤ z := le_add_self.trans le_self_add
  have hm : 0 ≤ multiplier M := by unfold multiplier; positivity
  have hb := add_le_add (mul_le_mul_right hy (2 * ENNReal.ofReal (√K)))
    (mul_le_mul' (mul_le_mul_right (factor_le M) (1 + ENNReal.ofReal (√K))) ha)
  have hf := hfg.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _))
    (show g ≤ z from le_add_self))
  refine (add_le_add (add_le_add (add_le_add hl (hxy.trans hb)) ha) hf).trans_eq ?_
  unfold smoothCost
  have hm' : 0 ≤ multiplier (scale K r * K) := hm
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by norm_num) (Real.sqrt_nonneg _),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  dsimp only [z,M]
  ring

theorem bounds {a l x y w f g : ℝ≥0∞}
    (h₁ : x ≤ 2*w + Shift.factor (scale K r * K) * a)
    (h₂ : w ≤ 2*x + Shift.factor (scale K r * K) * a)
    (h₃ : w ≤ ENNReal.ofReal (√K) * y) (h₄ : y ≤ ENNReal.ofReal (√K) * w)
    (hfg : f ≤ ENNReal.ofReal (frameFactor K r (1/2)) * g)
    (hgf : g ≤ ENNReal.ofReal (frameFactor K r (1/2)) * f) :
    l + x + a + f ≤ ENNReal.ofReal (smoothCost K r) * (l + y + a + g) ∧
    l + y + a + g ≤ ENNReal.ofReal (smoothCost K r) * (l + x + a + f) := by
  constructor
  · apply estimate _ hfg
    refine h₁.trans (add_le_add ?_ ?_)
    · exact (mul_le_mul_right h₃ 2).trans_eq (mul_assoc ..).symm
    exact mul_le_mul_left (le_mul_of_one_le_left zero_le le_self_add) _
  apply estimate _ hgf
  refine h₄.trans ((mul_le_mul_right h₂ _).trans ?_)
  rw [mul_add,mul_left_comm _ 2,← mul_assoc,← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_left le_add_self _) _)

end Smooth
end Curvature.Optical.Massive.EnergySpace
