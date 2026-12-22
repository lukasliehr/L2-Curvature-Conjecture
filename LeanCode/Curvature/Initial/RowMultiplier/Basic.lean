import Curvature.Initial.RowRadial.Basic
import Curvature.Initial.RowDecomposition.Basic
import Curvature.Initial.CapFactor.Coordinates
import Curvature.Initial.CapFactor.Restriction

/-!
# The two bulk insertions in a separated row

The radial factor from the right is conjugated before multiplication
by the polynomial. On the right spectral cap the symbol in the bulk
factor is already conjugated. The polynomial itself is unchanged.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open CapIncrements (evaluate)
open RowDecomposition (bulk)
open RowRadial (ray pulse b)
open Differentiate (unit normalization)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable (P : Pair) (Q : Rows.Value) (f : P.pair.left.inputs) (g : P.pair.right.inputs)

local notation "L" => P.pair.left
local notation "R" => P.pair.right

def left (j : ℕ) (z : Sphere) (x : Space) :=
  star (ray R g P.G.u x z) * (∫ ξ in (L).spectral,
    pulse L f P.G.u x ξ * (evaluate Q P x one_pos one_pos (unit ξ) z *
      bulk P .left j (unit ξ) x))

def right (j : ℕ) (w : Sphere) (x : Space) :=
  ray L f P.G.u x w * (∫ ξ in (R).spectral,
    star (pulse R g P.G.u x ξ) * (evaluate Q P x one_pos one_pos w (unit ξ) *
      bulk P .right j (unit ξ) x))

structure Estimate (B : ℝ) : Prop where
  left : ∀ {j : ℕ}, j ≤ 1 → ∀ {z : Sphere}, z ∈ (R).cap →
    eLpNorm (RowMultiplier.left P Q f g j z) 2 volume ≤ ENNReal.ofReal
      (B * √(P.caps.Λ * P.caps.scale / P.d) * P.D^j * P.caps.Λ⁻¹ * b R g z) * ‖f.val‖ₑ
  right : ∀ {j : ℕ}, j ≤ 1 → ∀ {w : Sphere}, w ∈ (L).cap →
    eLpNorm (RowMultiplier.right P Q f g j w) 2 volume ≤ ENNReal.ofReal
      (B * √(P.caps.Λ * P.caps.scale / P.d) * P.D^j * P.caps.Λ⁻¹ * b L f w) * ‖g.val‖ₑ

def rectangleCost (c U : ℝ) := 4 * (1+(1:ℝ)) * (1+c)^2 * U

def cost (C C₀ c U : ℝ) :=
  rectangleCost c U * normalization⁻¹ * C * C₀ * √(2 * π)

theorem positive : 0 < normalization := by unfold normalization; positivity

theorem cost_nonneg {C C₀ c U : ℝ} (hC : 0 ≤ C) (hC₀ : 0 < C₀)
    (_hc : 1 ≤ c) (hU : 1 ≤ U) : 0 ≤ cost C C₀ c U := by
  have hn := positive
  unfold cost rectangleCost
  positivity

end Curvature.Initial.RowMultiplier
