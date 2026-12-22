import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.Rows
import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration.Low
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Basic
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Low
import Curvature.Initial.ForcedStrip.First

/-!
# Products with the tangential derivative of Z

For `st:initial-angular:Z-bounds`, pair the mixed L²L⁴ estimate on
the derivative with a uniform L⁴ bound on the other factor. Use the
strip volume identity to return to the geometric second norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times length)
open Norms (timeMeasure timeSup leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize kArray)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace Derivatives

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

variable {u : Ambient → ℝ} {c : ℝ≥0∞}
local notation "Z" => F.Z w g d
local notation "α" => F.alpha g w
local notation "θ" => F.thetaArray g w
local notation "K" => kArray k
local notation "S" => F.S w
local notation "δ" => ENNReal.ofReal ε
local notation "L" => ENNReal.ofReal CL
local notation "M" => ENNReal.ofReal (multiplierCost CL)
local notation "Y" => (1 + F.Z₂ w g d)
local notation "R" => (δ * Y)

include H hε

theorem derivative_product (hu : ContinuousOn u S) (hc : c < ⊤)
    (ht : timeSup (fun s => leafLp F g w s 4 u) ≤ c * δ) :
    Estimate F g w 2 (fun x => u x * F.vectorPLength g w Z x) (2 * c * M * R) := by
  have hs := First.small H.ambient.constant hε
  have hz := LapseMultipliers.tangent_continuous H (H.inverse.regular_Z H.ambient d)
  have he : F.Z₂ w g d + δ ≤ Y := by
    rw [add_comm]
    exact add_le_add_left (ENNReal.ofReal_le_one.mpr H.ambient.unit) _
  have hm := (tangent_mixed H hs d).trans (mul_le_mul_right he _)
  have ha : ∀ᵐ s ∂timeMeasure, leafLp F g w s 4 u ≤ c * δ :=
    (show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc).mono
      fun s hs => (le_iSup₂_of_le s hs le_rfl).trans ht
  have hh := VectorTrace.Bulk.strip_product H hs hu hz (ENNReal.mul_lt_top hc
    ENNReal.ofReal_lt_top) ha
  exact ⟨hu.mul hz,hh.trans ((mul_le_mul_right hm _).trans_eq (by ring))⟩

theorem derivative_k :
    Estimate F g w 2 (fun x => magnitude g K x * F.vectorPLength g w Z x)
      (2 * L * M * R) :=
  derivative_product H hε d (FirstNormal.Bulk.k_four H w).continuous ENNReal.ofReal_lt_top
    ((SecondLapse.Factors.k_four H w).trans_eq
      (ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)))

theorem derivative_theta :
    Estimate F g w 2 (fun x => magnitude g θ x * F.vectorPLength g w Z x)
      (2 * L * M * R) :=
  derivative_product H hε d (theta_continuous H w) ENNReal.ofReal_lt_top
    ((SecondLapse.Factors.theta_four H w).trans_eq
      (ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)))

theorem derivative_alpha :
    Estimate F g w 2 (fun x => vectorSize g α x * F.vectorPLength g w Z x)
      (2 * (2 * L) * M * R) := by
  have hs := First.small H.ambient.constant hε
  refine derivative_product H hε d (Acceleration.alpha_continuous H w) (by finiteness) ?_
  rw [mul_assoc,← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  exact Acceleration.alpha_sup_four H hs w

theorem times_Z (hu : Estimate F g w 2 u (c*δ)) :
    Estimate F g w 2 (fun x => u x * vectorSize g Z x) (c * M * R) := by
  have he := hu.right (Bulk.Z_continuous H d)
  exact ⟨he.continuous,he.bound.trans ((mul_le_mul_right
    (value_bound H (First.small H.ambient.constant hε) d) _).trans_eq (by ring))⟩

end Derivatives
end Curvature.Initial.ForcedStrip.SecondNormal
