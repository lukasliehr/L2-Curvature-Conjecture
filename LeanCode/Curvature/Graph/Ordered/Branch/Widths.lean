import Curvature.Graph.Rectangle

/-!
# Common time intervals for the ordered branch

The two restrictions of the implicit branch in Theorem 28.15
(`st:a15-graph:ordered`) use only the common constants.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.Ordered

def aG (a ρ C cJ : ℝ) : ℝ :=
  min (Rectangle.width a ρ C) (cJ / (2*C^3*(1+2*C^2)^2))

def aS (a ρ C cJ : ℝ) : ℝ := aG a ρ C cJ / 2

theorem aG_width (a ρ C cJ : ℝ) : aG a ρ C cJ ≤ Rectangle.width a ρ C :=
  min_le_left _ _

theorem aG_le (a ρ C cJ : ℝ) : aG a ρ C cJ ≤ a / 2 :=
  (aG_width ..).trans (Rectangle.width_le ..)

variable {a ρ C cJ t : ℝ}

theorem aG_pos (ha : 0 < a) (hρ : 0 < ρ) (hC : 1 ≤ C) (hc : 0 < cJ) :
    0 < aG a ρ C cJ := by
  have ht := Rectangle.width_pos ha hρ hC
  have hp := zero_lt_one.trans_le hC
  unfold aG
  positivity

theorem aS_pos (ha : 0 < a) (hρ : 0 < ρ) (hC : 1 ≤ C) (hc : 0 < cJ) :
    0 < aS a ρ C cJ := half_pos (aG_pos ha hρ hC hc)

theorem aS_le (ha : 0 < a) (hρ : 0 < ρ) (hC : 1 ≤ C) (hc : 0 < cJ) :
    aS a ρ C cJ ≤ aG a ρ C cJ := (half_lt_self (aG_pos ha hρ hC hc)).le

theorem order_error (hC : 1 ≤ C) (ht : |t| < aG a ρ C cJ) :
    C^3 * (1+2*C^2)^2 * |t| ≤ cJ / 2 := by
  have hp := zero_lt_one.trans_le hC
  have hh : |t| < cJ / (2*C^3*(1+2*C^2)^2) := ht.trans_le (min_le_right _ _)
  have he := (lt_div_iff₀ (by positivity)).mp hh
  linarith

end Curvature.Graph.Ordered
