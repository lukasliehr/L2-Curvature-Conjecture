import Curvature.Initial.RowBulk.Pairing
import Curvature.Initial.RowMultiplier.Basic

/-!
# The angular insertion at a fixed opposite direction

The coefficient Q stays in the integrand in both orientations.
In the right-hand wave the symbol in the bulk term is already
conjugated, and the spectral pulse carries the other conjugation.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowBulk
open Angular (Sphere Space σ)
open StructuredSymbol (Pair)
open RowDecomposition (Term Bulk FieldFn coefficient bulk bulkSize ratio qBound)
open CapIncrements (evaluate)
open Differentiate (normalization unit)
open Parabolic.Graph (Ambient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Pair} {C M : ℝ} {Q : Rows.Value} {f g : FieldFn}

open RowRadial (ray pulse)
variable (P : Pair) (Q : Rows.Value) (u : P.pair.left.inputs) (v : P.pair.right.inputs)
local notation "L" => P.pair.left
local notation "R" => P.pair.right
local notation "μ" => P.G.volumeG

theorem left_identity (j : ℕ) (g : FieldFn) (z : Sphere) :
    RowRadial.left P u v (coefficient P Q (bulk P .left j) g) z =
      ∫ x, (P.d : ℂ)⁻¹ ^ 2 * (RowMultiplier.left P Q u v j z x * g z x) ∂μ := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have he : (fun ξ => pulse L u P.G.u x ξ * coefficient P Q (bulk P .left j) g x (unit ξ) z) =
      fun ξ => ((P.d : ℂ)⁻¹ ^ 2 * g z x) *
        (pulse L u P.G.u x ξ * (evaluate Q P x one_pos one_pos (unit ξ) z *
          bulk P .left j (unit ξ) x)) := by
    funext ξ
    unfold coefficient
    ring
  rw [he,integral_const_mul,RowMultiplier.left]
  ring

theorem right_identity (j : ℕ) (f : FieldFn) (w : Sphere) :
    RowRadial.right P u v (coefficient P Q f (bulk P .right j)) w =
      ∫ x, (P.d : ℂ)⁻¹ ^ 2 * (RowMultiplier.right P Q u v j w x * f w x) ∂μ := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have he : (fun ξ => star (pulse R v P.G.u x ξ) *
      coefficient P Q f (bulk P .right j) x w (unit ξ)) =
      fun ξ => ((P.d : ℂ)⁻¹ ^ 2 * f w x) *
        (star (pulse R v P.G.u x ξ) * (evaluate Q P x one_pos one_pos w (unit ξ) *
          bulk P .right j (unit ξ) x)) := by
    funext ξ
    unfold coefficient
    ring
  rw [he,integral_const_mul,RowMultiplier.right]
  ring

theorem root_ratio : √(P.caps.Λ * P.caps.scale / P.d) * P.caps.scale =
    √(ratio P) := by
  rw [mul_div_assoc,Real.sqrt_mul P.caps.Λ_pos.le,mul_right_comm,
    DiagonalCaps.Caps.scale,mul_inv_cancel₀ (Real.sqrt_pos.mpr P.caps.Λ_pos).ne',one_mul]
  rfl

theorem collect (M C x y : ℝ) :
    ‖(normalization : ℂ)‖^2 * (partialCost P M C * x * (√π * P.caps.c * P.caps.scale * y)) =
      cost M P.caps.c C * P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P)) * x * y := by
  unfold cost partialCost
  rw [abs_of_nonneg (zero_le_one.trans P.caps.radius),← root_ratio P]
  ring

end Curvature.Initial.RowBulk
