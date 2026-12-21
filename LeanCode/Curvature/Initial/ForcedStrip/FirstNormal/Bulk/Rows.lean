import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Transfer
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Contractions

/-!
# Trace and normal-row terms of the vector estimate

Lemma 49.22 (`st:initial-angular:W-bounds`). For the trace, the
undifferentiated k pairs with the fourth norm of the differentiated
normal factors. Only the differentiated k uses (S1). For the normal
row, the undifferentiated second form also uses its fourth norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame times dV derivativeLength)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH stripLp stripSup mixedComponents)
open Low (vectorSize kArray)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}

namespace Bulk
variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "m" => normalForm F g w T
local notation "v₁" => F.v w g d
local notation "p" => F.dP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "M₁" => F.M₁ w g d
local notation "X₁" => mixedH F w 2 2 v₁

include H

theorem unit_le : ‖d.e‖ₑ ≤ M₁ := by
  rw [← ofReal_norm,d.unit,ENNReal.ofReal_one]
  exact M₁_one H d

include hsmall

theorem normal_row :
    mixedLp F g w 2 4 (magnitude g m) ≤ 2 * M₁ := by
  have hc := magnitude_continuous H
    (VectorTrace.regular_normalForm H (H.inverse.regular_T₁ H.ambient d))
  refine (mixed_W H d hc (theta_continuous H w) (theta_top H w) (A := 1) ?_).trans ?_
  · intro x hx
    rw [one_mul,← enorm_mul,← ofReal_norm,← ofReal_norm,
      Real.norm_of_nonneg (show 0 ≤ magnitude g m x from Norms.length_nonneg _ _),
      Real.norm_of_nonneg (mul_nonneg (show 0 ≤ magnitude g θ x from Norms.length_nonneg _ _)
        (show 0 ≤ vectorSize g W x from Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (m_le H d hx)
  · have hh : Z ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    rw [one_mul,mul_comm _ (2:ℝ≥0∞)]
    exact mul_le_mul_right (mul_le_of_le_one_right zero_le hh) _

theorem normal_row_derivative {A : ℝ≥0∞}
    (hW : Estimate F g w 4 (F.vectorDLength g w (F.W w g d)) A) :
    stripLp F g w 2 (F.tensorPLength g w m) ≤ 2 * (Z * M₁ + 8 * Z * A) := by
  have hu := (theta_derivative H w).right (W_continuous H d)
  have hv := (theta_four H hsmall w).product hW
  have he := (hu.add hv (by norm_num)).scale 2
  simp only [Nat.cast_ofNat] at he
  exact he.compare (v := F.tensorPLength g w m) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx => dm_le H d hx)

theorem trace_derivative {A : ℝ≥0∞}
    (hW : Estimate F g w 4 (F.vectorDLength g w (F.W w g d)) A) :
    stripLp F g w 2 (vectorSize g (F.dP g w (VectorTrace.trace g T))) ≤
      2 * (ENNReal.ofReal (gradientCost CL) * X₁ +
        2 * (Z * M₁ + Z * (Z * M₁ + A))) := by
  have hu := (dk_estimate H w).right (W_continuous H d)
  have hv := ((dN_four H w).right (W_continuous H d)).add hW (by norm_num)
  have hk := (k_four H w).product hv
  have he := ((dv_two H hsmall d).add ((hu.add hk (by norm_num)).scale 2) (by norm_num)).scale 2
  simp only [Nat.cast_ofNat] at he
  exact he.compare (v := vectorSize g (F.dP g w (VectorTrace.trace g T)))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ hx => dh_le H d hx)

end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
